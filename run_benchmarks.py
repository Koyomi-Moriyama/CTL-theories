#!/usr/bin/env python3
"""Run the three supplied CTL archives using the unchanged extracted solver.

Reference labels come only from the archives' data_*.dat columns 1--5.
Mixed groups are compared by totals, never assigned invented per-case labels.
Archive members are read as data; bundled programs are never executed.
"""
import argparse
import collections
import concurrent.futures
import csv
from datetime import datetime, timezone
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import subprocess
import sys
import tarfile
import time

ROOT = Path(__file__).resolve().parent
OPAM_BIN = Path.home() / '.opam/rocq-9.1/bin'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory(directory, selected=None):
    records, groups, texts, archives = [], {}, {}, {}
    for archive in sorted(directory.glob('*.tgz')):
        if selected is not None and archive.name not in selected:
            continue
        archives[archive.name] = digest(archive.read_bytes())
        with tarfile.open(archive) as tar:
            members = []
            contents = {}
            for m in tar:
                if not m.isfile():
                    continue
                members.append(m)
                if m.name.endswith(('.ctl','.dat')) or Path(m.name).name.startswith('formulae_'):
                    contents[m.name] = tar.extractfile(m).read().decode('utf-8')
            data = {}
            for m in members:
                if Path(m.name).name.startswith('data_') and m.name.endswith('.dat'):
                    family = Path(m.name).stem[5:]
                    rows = []
                    for line in contents[m.name].splitlines():
                        if not line.strip():
                            continue
                        numbers = [Decimal(v) for v in line.split()[:5]]
                        if any(v != int(v) for v in numbers):
                            raise ValueError(f'Nonintegral reference counts: {m.name}: {line}')
                        values = [int(v) for v in numbers]
                        if len(values) != 5 or sum(values[2:]) != values[1]:
                            raise ValueError(f'Invalid reference totals: {m.name}: {line}')
                        rows.append(values)
                    data[family] = rows

            def add(member, line_number, text, family, variant, reference, sequence, source='data_file'):
                complexity, total, sat, unsat, unknown = reference
                key = '|'.join([archive.name, family, str(complexity), variant])
                groups.setdefault(key, dict(group=key, archive=archive.name, family=family,
                    complexity=complexity, variant=variant, expected_total=total,
                    expected_sat=sat, expected_unsat=unsat, expected_unknown=unknown, reference_source=source))
                raw = text.strip()
                uid = digest(raw.encode('utf-8'))
                texts.setdefault(uid, raw)
                expected = 'SAT' if sat == total else 'UNSAT' if unsat == total else 'UNKNOWN'
                records.append(dict(archive=archive.name, member=member, line=line_number,
                    family=family, complexity=complexity, variant=variant, sequence=sequence,
                    group=key, uid=uid, characters=len(raw), expected=expected))

            for m in sorted(members, key=lambda m: m.name):
                name = Path(m.name).name
                if name.startswith('formulae_') and name.endswith('.txt'):
                    family = Path(name).stem[9:]
                    lines = [(i, s) for i, s in enumerate(
                        contents[m.name].splitlines(), 1) if s.strip()]
                    references = data[family]
                    if len(lines) != sum(row[1] for row in references):
                        raise ValueError(f'Formula/reference count mismatch: {m.name}')
                    offset = 0
                    for row in references:
                        for index, (line_no, text) in enumerate(lines[offset:offset+row[1]], 1):
                            add(m.name, line_no, text, family, 'original', row, index)
                        offset += row[1]
                elif name.endswith('.ctl'):
                    family = Path(m.name).parent.name
                    match = re.fullmatch(re.escape(family) + r'\.(\d+)(?:\.(compact|3compact))?\.ctl', name)
                    if not match:
                        raise ValueError(f'Unknown instance naming: {m.name}')
                    complexity = int(match.group(1))
                    variant = match.group(2) or 'original'
                    refs = data['lan_abp' if family == 'abp' else family]
                    row = next((r for r in refs if r[0] == complexity), None)
                    add(m.name, 1, contents[m.name], family, variant,
                        row if row is not None else [complexity,1,0,0,1], 1,
                        'data_file' if row is not None else 'missing_reference_row')
    sizes = collections.Counter(r['group'] for r in records)
    for key, group in groups.items():
        if sizes[key] != group['expected_total']:
            raise ValueError(f'Group alignment failed: {key}: {sizes[key]} != {group["expected_total"]}')
    return records, groups, texts, archives


def verified_build():
    for path in sorted(Path('/tmp').glob('ctl-rocq-verify-*'), key=lambda p: p.stat().st_mtime, reverse=True):
        if not (path/'SUCCESS').exists() or not (path/'sources/tableau.vo').exists():
            continue
        hashes = (path/'source-sha256.txt').read_text().splitlines()
        if all(digest((ROOT/line.split('  ',1)[1]).read_bytes()) == line.split('  ',1)[0] for line in hashes):
            return path
    proc = subprocess.run([sys.executable, str(ROOT/'verify_rocq.py'), '--with-driver'],
                          cwd=ROOT, capture_output=True, text=True)
    print(proc.stdout, flush=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    return verified_build()


def build_solver(output):
    verified = verified_build()
    build = output/'build'
    build.mkdir(exist_ok=True)
    for p in (verified/'sources').iterdir():
        if p.suffix == '.vo':
            shutil.copy2(p, build/p.name)
    shutil.copy2(ROOT/'benchmark_cli.ml', build/'benchmark_cli.ml')
    (build/'Extract.v').write_text('From LTLTab Require Import tableau fml.\n'
        'From Stdlib Require Import Extraction.\nExtraction Language OCaml.\n'
        'Extraction "Tableau.ml" fml_tableau_open to_nnf.\n')
    commands = [[str(OPAM_BIN/'rocq'), 'compile','-R','.','LTLTab','Extract.v'],
        [str(OPAM_BIN/'ocamlopt'),'-c','Tableau.mli'],
        [str(OPAM_BIN/'ocamlopt'),'-O2','-c','Tableau.ml'],
        [str(OPAM_BIN/'ocamlopt'),'-O2','-o','ctl-benchmark','Tableau.cmx','benchmark_cli.ml']]
    for i, command in enumerate(commands):
        proc = subprocess.run(command, cwd=build, capture_output=True, text=True)
        (output/f'build-{i}.log').write_text(proc.stdout+proc.stderr)
        if proc.returncode:
            raise RuntimeError(proc.stdout+proc.stderr)
    if 'AXIOM TO BE REALIZED' in (build/'Tableau.ml').read_text():
        raise RuntimeError('Unexpected runtime axiom')
    return build/'ctl-benchmark', verified


def limits(memory_mb):
    resource.setrlimit(resource.RLIMIT_AS, (memory_mb*1024**2, memory_mb*1024**2))
    resource.setrlimit(resource.RLIMIT_STACK, (64*1024**2,64*1024**2))
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))


def run_one(executable, uid, text, timeout, memory_mb):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    process = subprocess.Popen([executable], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, text=True, preexec_fn=lambda: limits(memory_mb))
    try:
        out, err = process.communicate(text, timeout=timeout)
        value = out.strip()
        if process.returncode == 0 and value in ('SAT','UNSAT'):
            outcome = value
        elif 'PARSE_ERROR' in err:
            outcome = 'PARSE_ERROR'
        elif 'STACK_OVERFLOW' in err:
            outcome = 'STACK_OVERFLOW'
        elif 'memory' in err.lower() or 'OUT_OF_MEMORY' in err:
            outcome = 'MEMORY_LIMIT'
        else:
            outcome = 'RUNTIME_ERROR'
    except subprocess.TimeoutExpired:
        process.kill()
        out, err = process.communicate()
        outcome = 'TIMEOUT'
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return dict(uid=uid, outcome=outcome, wall_seconds=time.monotonic()-start,
        cpu_seconds=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
        returncode=process.returncode, stderr=err[:2000])


def write_csv(path, rows):
    if not rows:
        path.write_text('')
        return
    with path.open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def report(output, records, groups, results):
    cases=[]
    aggregate={key:collections.Counter() for key in groups}
    suites=collections.defaultdict(collections.Counter)
    for record in records:
        run=results.get(record['uid'],dict(outcome='NOT_RUN',wall_seconds=0,cpu_seconds=0,returncode='',stderr=''))
        outcome=run['outcome']
        comparison='NOT_DECIDED'
        if outcome in ('SAT','UNSAT'):
            comparison='GROUP_ONLY' if record['expected']=='UNKNOWN' else 'MATCH' if outcome==record['expected'] else 'MISMATCH'
        row={**record,**{k:v for k,v in run.items() if k!='uid'},'comparison':comparison}
        cases.append(row)
        aggregate[record['group']][outcome]+=1
        suites[record['archive']][outcome]+=1
        if comparison in ('MATCH','MISMATCH','GROUP_ONLY'):suites[record['archive']][comparison]+=1
    totals=[]
    for key,group in sorted(groups.items()):
        counts=aggregate[key]; sat=counts['SAT'];unsat=counts['UNSAT']
        unresolved=group['expected_total']-sat-unsat
        if sat>group['expected_sat']+group['expected_unknown'] or unsat>group['expected_unsat']+group['expected_unknown']:
            status='MISMATCH'
        elif unresolved:status='INCOMPLETE'
        elif group['expected_unknown']:status='REFERENCE_INCOMPLETE'
        else:status='MATCH' if (sat,unsat)==(group['expected_sat'],group['expected_unsat']) else 'MISMATCH'
        totals.append({**group,'actual_sat':sat,'actual_unsat':unsat,'unresolved':unresolved,'comparison':status})
        suites[group['archive']]['GROUP_'+status]+=1
    summary={'instances':len(records),'unique_inputs':len({r['uid'] for r in records}),
        'unique_executed':len(results),'unique_outcomes':dict(collections.Counter(r['outcome'] for r in results.values())),
        'suites':{a:dict(c) for a,c in sorted(suites.items())}}
    write_csv(output/'cases.csv',cases)
    write_csv(output/'groups.csv',totals)
    write_csv(output/'mismatches.csv',[r for r in cases if r['comparison']=='MISMATCH'])
    (output/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    return summary


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archives',type=Path,default=ROOT/'Benchmark')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--timeout',type=float,default=1.0)
    parser.add_argument('--memory-mb',type=int,default=256)
    parser.add_argument('--workers',type=int,default=16)
    parser.add_argument('--limit',type=int,default=0,help='pilot only; 0 runs every unique input')
    args=parser.parse_args()
    output=args.output.resolve();output.mkdir(parents=True,exist_ok=True)
    records,groups,texts,archives=inventory(args.archives)
    print(f'{len(records)} instances; {len(texts)} unique inputs; {len(groups)} reference groups',flush=True)
    executable,verified=build_solver(output)
    git_head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    metadata=dict(started=datetime.now(timezone.utc).isoformat(),git_head=git_head,
        timeout_seconds=args.timeout,memory_mb=args.memory_mb,workers=args.workers,
        platform=platform.platform(),cpu_count=os.cpu_count(),archives=archives,
        verified_build=str(verified),executable_sha256=digest(executable.read_bytes()),
        parser_sha256=digest((ROOT/'benchmark_cli.ml').read_bytes()),limit=args.limit,
        note='Exact duplicate UTF-8 formula texts run once; results reused across archives/variants. Timings include process startup and parsing. Parser is tested, not Rocq-verified. Historical timings are not directly comparable.')
    (output/'metadata.json').write_text(json.dumps(metadata,indent=2)+'\n')
    shutil.copy2(verified/'source-sha256.txt',output/'source-sha256.txt')
    jobs=sorted(texts.items(),key=lambda p:(len(p[1]),p[0]))
    if args.limit:jobs=jobs[:args.limit]
    results={};start=time.monotonic()
    with (output/'runs.jsonl').open('w',buffering=1) as log:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as pool:
            futures=[pool.submit(run_one,str(executable),uid,text,args.timeout,args.memory_mb) for uid,text in jobs]
            for i,future in enumerate(concurrent.futures.as_completed(futures),1):
                result=future.result();results[result['uid']]=result
                log.write(json.dumps(result)+'\n')
                if i%100==0 or i==len(jobs):
                    counts=dict(collections.Counter(r['outcome'] for r in results.values()))
                    print(f'{i}/{len(jobs)} elapsed={time.monotonic()-start:.1f}s {counts}',flush=True)
    summary=report(output,records,groups,results)
    metadata['finished']=datetime.now(timezone.utc).isoformat()
    metadata['execution_wall_seconds']=time.monotonic()-start
    (output/'metadata.json').write_text(json.dumps(metadata,indent=2)+'\n')
    print(json.dumps(summary,indent=2),flush=True)


if __name__=='__main__':
    main()
