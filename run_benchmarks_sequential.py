#!/usr/bin/env python3
"""Three independent benchmark runs, in sequence, with no result reuse.

Intended to be launched in a local terminal and left running for the user.
Each formula gets its own solver process and a five-second default timeout.
"""
import argparse
import collections
import csv
from datetime import datetime, timezone
import json
from pathlib import Path
import signal
import subprocess
import time

from run_benchmarks import ROOT, build_solver, digest, inventory, run_one, write_csv

ARCHIVES = ['CLoDeM2010.tgz', 'CTLComparisonBenchmarks.tgz', 'CTLComparisonBenchmarksNew.tgz']


def now():
    return datetime.now(timezone.utc).isoformat()


def atomic_json(path, value):
    temporary = path.with_suffix(path.suffix+'.tmp')
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False)+'\n')
    temporary.replace(path)


def run_archive(archive, args, executable, output):
    directory=output/Path(archive).stem
    directory.mkdir()
    print(f'\n正在读取 {archive} ...',flush=True)
    records, groups, texts, hashes=inventory(args.archives, [archive])
    if not records:
        raise ValueError(f'No formulae found in {archive}')
    records.sort(key=lambda r:(r['family'],r['complexity'],r['variant'],r['sequence'],r['line']))
    totals=collections.Counter()
    group_counts={key:collections.Counter() for key in groups}
    started=now()
    start=time.monotonic()
    finished=False
    interrupted=False
    solver_wall=0.0
    solver_cpu=0.0
    current=None
    print(f'{archive}: {len(records)} 条，逐条执行，每条 {args.timeout:g} 秒；不复用任何结果。',flush=True)

    def snapshot():
        return dict(archive=archive,archive_sha256=hashes[archive],started=started,
            finished=now() if finished or interrupted else None,
            complete=finished,interrupted=interrupted,total_instances=len(records),
            attempted=totals['attempted'],successfully_solved=totals['SAT']+totals['UNSAT'],
            sat_count=totals['SAT'],unsat_count=totals['UNSAT'],unable_to_solve=totals['unable'],
            known_reference_match=totals['match'],known_reference_wrong=totals['wrong'],
            known_reference_unable=totals['known_unable'],
            unknown_reference_sat=totals['unknown_sat'],unknown_reference_unsat=totals['unknown_unsat'],
            unknown_reference_unable=totals['unknown_unable'],timeout_count=totals['TIMEOUT'],
            parse_error_count=totals['PARSE_ERROR'],memory_limit_count=totals['MEMORY_LIMIT'],
            stack_overflow_count=totals['STACK_OVERFLOW'],runtime_error_count=totals['RUNTIME_ERROR'],
            total_solving_wall_seconds=time.monotonic()-start,
            sum_case_wall_seconds=solver_wall,sum_case_cpu_seconds=solver_cpu,
            timeout_seconds=args.timeout,memory_mb=args.memory_mb,current_instance=current,
            note='successfully_solved means a SAT/UNSAT answer was returned; correctness is counted separately. Mixed reference groups are compared only by totals.')

    def save_summary():
        value=snapshot()
        atomic_json(directory/'summary.json',value)
        lines=[f'Benchmark: {archive}',f'Complete: {finished}; interrupted: {interrupted}',
            f"进度: {value['attempted']} / {len(records)}",
            f"总求解耗时（墙钟秒）: {value['total_solving_wall_seconds']:.3f}",
            f'各实例求解耗时总和（秒）: {solver_wall:.3f}',
            f'各实例 CPU 时间总和（秒）: {solver_cpu:.3f}',
            f"成功求解（返回 SAT/UNSAT）: {value['successfully_solved']}",
            f"SAT: {totals['SAT']}; UNSAT: {totals['UNSAT']}",
            f"明确答案：match={totals['match']}; wrong={totals['wrong']}; 未求解={totals['known_unable']}",
            f"无逐条答案：SAT={totals['unknown_sat']}; UNSAT={totals['unknown_unsat']}; 未求解={totals['unknown_unable']}",
            f"全部未能求解: {totals['unable']}; 其中超时: {totals['TIMEOUT']}",
            '只给总数的参考数据见 groups.csv；含未求解实例的分组不会误报 MATCH。']
        (directory/'summary.txt').write_text('\n'.join(lines)+'\n')
        return value

    columns=['archive','member','line','family','complexity','variant','sequence','group','uid',
        'characters','expected','execution_index','outcome','wall_seconds','cpu_seconds','returncode','stderr','comparison']
    with (directory/'cases.csv').open('w',newline='',buffering=1) as csvfile, \
         (directory/'progress.log').open('w',buffering=1) as log:
        writer=csv.DictWriter(csvfile,fieldnames=columns)
        writer.writeheader()
        try:
            for index,record in enumerate(records,1):
                current=f"{record['member']}:{record['line']}"
                atomic_json(directory/'progress.json',dict(archive=archive,index=index,total=len(records),
                    current=current,elapsed_seconds=time.monotonic()-start))
                print(f"[{index}/{len(records)}] {record['family']} n={record['complexity']} {record['variant']} ... ",end='',flush=True)
                # A fresh process for EVERY instance, including duplicates and
                # the corresponding instance in either of the other archives.
                result=run_one(str(executable),record['uid'],texts[record['uid']],args.timeout,args.memory_mb)
                outcome=result['outcome']
                totals['attempted']+=1
                totals[outcome]+=1
                solver_wall+=result['wall_seconds']
                solver_cpu+=result['cpu_seconds']
                group_counts[record['group']][outcome]+=1
                known=record['expected']!='UNKNOWN'
                if outcome in ('SAT','UNSAT'):
                    if known:
                        comparison='MATCH' if outcome==record['expected'] else 'WRONG'
                        totals['match' if comparison=='MATCH' else 'wrong']+=1
                    else:
                        comparison='GROUP_ONLY'
                        totals['unknown_sat' if outcome=='SAT' else 'unknown_unsat']+=1
                else:
                    comparison='UNSOLVED'
                    totals['unable']+=1
                    totals['known_unable' if known else 'unknown_unable']+=1
                row={**record,**result,'execution_index':index,'comparison':comparison}
                writer.writerow(row)
                csvfile.flush()
                line=(f"{outcome} {result['wall_seconds']:.3f}s | solved={totals['SAT']+totals['UNSAT']} "
                    f"match={totals['match']} wrong={totals['wrong']} unsolved={totals['unable']} "
                    f"elapsed={time.monotonic()-start:.1f}s")
                print(line,flush=True)
                log.write(f'{index}/{len(records)} {current} {line}\n')
                save_summary()
            finished=True
        except KeyboardInterrupt:
            interrupted=True
            print('\n用户中止；已完成实例的数据已保存。',flush=True)
        finally:
            rows=[]
            for key,group in sorted(groups.items()):
                counts=group_counts[key]
                sat,unsat=counts['SAT'],counts['UNSAT']
                unresolved=group['expected_total']-sat-unsat
                if sat>group['expected_sat']+group['expected_unknown'] or unsat>group['expected_unsat']+group['expected_unknown']:
                    comparison='MISMATCH'
                elif unresolved:comparison='INCOMPLETE'
                elif group['expected_unknown']:comparison='REFERENCE_INCOMPLETE'
                else:comparison='MATCH'
                rows.append({**group,'actual_sat':sat,'actual_unsat':unsat,
                    'unresolved':unresolved,'comparison':comparison})
            write_csv(directory/'groups.csv',rows)
            summary=save_summary()
    print(f"\n{archive} 完成={finished}；总耗时 {summary['total_solving_wall_seconds']:.3f}s；报告：{directory}\n",flush=True)
    if interrupted:
        raise KeyboardInterrupt
    return summary


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archives',type=Path,default=ROOT/'Benchmark')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--timeout',type=float,default=5.0)
    parser.add_argument('--memory-mb',type=int,default=1024)
    args=parser.parse_args()
    output=args.output.resolve()
    output.mkdir(parents=True,exist_ok=False)
    for name in ARCHIVES:
        if not (args.archives/name).is_file():
            raise FileNotFoundError(args.archives/name)
    print('CTL benchmark：三套独立、顺序运行；每条独立执行，不去重、不复用结果。',flush=True)
    print(f'每条时限 {args.timeout:g}s；内存上限 {args.memory_mb} MiB；报告目录：{output}',flush=True)
    print('共 20,517 条；如果全部超时，单进程求解约需 28.5 小时。Ctrl+C 可停止并保存已完成数据。',flush=True)
    print('正在准备已验证版本的 OCaml 可执行程序……',flush=True)
    executable,verified=build_solver(output)
    metadata=dict(started=now(),order=ARCHIVES,timeout_seconds=args.timeout,memory_mb=args.memory_mb,
        parallel_workers=1,result_reuse=False,output=str(output),verified_build=str(verified),
        executable_sha256=digest(executable.read_bytes()),
        git_head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip())
    atomic_json(output/'series.json',metadata)
    summaries=[]
    for number,name in enumerate(ARCHIVES,1):
        print(f'\n========== BENCHMARK {number}/3 : {name} ==========\n',flush=True)
        summaries.append(run_archive(name,args,executable,output))
        write_csv(output/'benchmarks_summary.csv',summaries)
    metadata['finished']=now()
    atomic_json(output/'series.json',metadata)
    print(f'三套 benchmark 均已结束。各套结果分别保存在 {output} 下。',flush=True)


if __name__=='__main__':
    def interrupt(signum, frame):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM,interrupt)
    signal.signal(signal.SIGHUP,interrupt)
    try:
        main()
    except KeyboardInterrupt:
        print('任务已停止；已写入的 CSV 和汇总保留。',flush=True)
        raise SystemExit(130)
