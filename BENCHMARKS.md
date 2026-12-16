# Running the supplied CTL benchmarks

## Requested independent five-second runs

The current user-selected workflow is:

```
bash launch_benchmarks_terminal.sh
```

Run this in an Ubuntu terminal. It invokes `run_benchmarks_sequential.py` with
5 seconds per formula, 1024 MiB per solver process, and exactly one solver
process at a time. The three archives run in this order: CLoDeM2010,
CTLComparisonBenchmarks, CTLComparisonBenchmarksNew. Every instance is executed
independently, even if another instance has identical text. There is no result
reuse within or between suites. The previous one-second screening below is a
separate earlier experiment and is not mixed into these new results.

Each archive gets its own directory with `cases.csv`, `groups.csv`,
`summary.json`, `summary.txt`, `progress.json`, and `progress.log`. These contain
total elapsed solving time, the sum of per-case wall/CPU times, returned SAT and
UNSAT counts, known-reference matches and wrong answers, unsolved counts, and
SAT/UNSAT counts for instances with no individual reference answer. A successful
solve means a SAT/UNSAT answer was returned; correctness is counted separately.
Aggregate-only references are compared in `groups.csv`. Incomplete groups are
not reported as matching. `benchmarks_summary.csv` has one summary row for each
completed archive; it does not merge their individual results.

The terminal displays every instance and cumulative counters. Ctrl+C stops
the batch and preserves completed rows. The window remains open after completion
or an error. Up to 20,517 independent five-second timeouts take about 28.5 hours,
plus overhead. The script is intended to be monitored locally by the user,
without an agent polling the job after launch.

## Earlier one-second screening

The runner reads `Benchmark/CLoDeM2010.tgz`,
`Benchmark/CTLComparisonBenchmarks.tgz`, and
`Benchmark/CTLComparisonBenchmarksNew.tgz` as data. It does not execute any
scripts or programs contained in the archives.

```
python3 run_benchmarks.py --output benchmark_results/au-dc-20261216-1s \
  --timeout 1 --memory-mb 256 --workers 16
```

Use a different output directory for subsequent runs. This command is a full
resource-bounded sweep, not a claim that every formula can be decided within
one second. A timeout is never interpreted as SAT or UNSAT. The 1 second limit
is elapsed time and includes subprocess startup and parsing. The 256 MiB limit
is virtual address space, with a 64 MiB stack limit. Parallel execution and
different hardware/limits prevent direct comparison with the archives' old
timing results.

## Solver and input translation

The core is the unchanged Rocq-extracted `fml_tableau_open`. Source hashes must
match a successful fresh compilation/kernel-check run before its `.vo` files
are reused for extraction. If no matching verified build exists, the runner
invokes `verify_rocq.py --with-driver` first. OCaml 4.14.2's `ocamlopt -O2`
compiles the resulting program to a native executable. The DC experiment's
correctness depends explicitly on `ctl_dependent_choice` and `classic`; their
proofs are erased and neither requires a runtime choice implementation.

`benchmark_cli.ml` is a handwritten, **not formally verified**, text frontend.
It constructs the extracted `fml` type and uses the project's verified
`to_nnf` conversion. Supported syntax:

- `True`, `False`, atomic names, `~`, `&`, `|`, `=>`, parentheses;
- `AX`, `EX`, `AF`, `EF`, `AG`, `EG`;
- `A(phi U psi)`, `E(phi U psi)`, `A(phi B psi)`, `E(phi B psi)`.

Negation and unary temporal operators bind most tightly, then `&`, then `|`,
then right-associative implication. `B` is the project's strict-before operator.
`AF/EF` expand to until with True, and `AG/EG` to the corresponding negated
eventuality. No simplification, memoization, or tableau optimization is added.

The frontend was tested on 17 small satisfiability examples, 9 malformed inputs,
and 20 translation/precedence examples over 250 independently generated finite
serial Kripke models (5,000 comparisons). Reproduce with:

```
python3 test_benchmark_frontend.py PATH/TO/build/ctl-benchmark
python3 test_benchmark_reporting.py
```

For a standalone query, feed a formula on standard input to
`PATH/TO/build/ctl-benchmark`. It prints `SAT` or `UNSAT`.
`--parse-only` checks syntax; `--nnf` prints the extracted NNF translation.

## Reference totals and duplicate formulas

The archives contain 20,517 instances, with 10,609 distinct formula texts.
The two Comparison packages contain the same 8,838 formula instances, but
different historical solver data. Identical stripped UTF-8 formula texts are
executed once and reused across instances. The report preserves every original
instance, filename, source line, and variant. Per-instance timings for repeated
inputs refer to that shared execution and must not be summed as actual elapsed
runtime.

Expected totals come exclusively from columns 1--5 of `data_*.dat`:
complexity, total count, SAT count, UNSAT count, historical unknown count.
For CLoDeM2010, the consecutive nonempty lines of `formulae_*.txt` are partitioned
using each reference row's count, as specified by its README. For the Comparison
packages, filename complexity identifies the row, and original/compact/3compact
variants are compared separately. Every group's instance count is checked.

For mixed groups, no individual SAT/UNSAT labels are invented. `groups.csv`
compares aggregate totals. A group is `MATCH` only when every instance is decided,
the reference has no unknown entries, and both counts agree. It is `INCOMPLETE`
if some instances time out or fail, unless the already observed counts prove a
conflict. An incomplete historical reference is recorded as
`REFERENCE_INCOMPLETE`, not a successful exact comparison.

There are 20 multi-formula groups (100 instances each), of which 3 mix SAT and
UNSAT reference counts. In addition, each Comparison archive lacks reference
rows for 20 complexities of `montali_unsat1`; across its three variants this
leaves 60 instances per archive with no reference row. These instances are
still run and explicitly marked as lacking a reference.

## Outputs

- `metadata.json`: limits, versions/platform, source commit, archive hashes,
  executable/parser hashes, start/end times and actual wall duration.
- `source-sha256.txt`: hashes of the previously kernel-checked Rocq sources.
- `runs.jsonl`: one actual execution per distinct input, including resource
  outcomes, return codes, diagnostics, wall time and CPU time.
- `cases.csv`: all original instances and their outcomes; mixed groups have
  `GROUP_ONLY` individual comparisons.
- `groups.csv`: expected and actual SAT/UNSAT totals for each complexity/variant.
- `mismatches.csv`: individual contradictions to known reference labels.
- `summary.json`: totals for each archive and for the distinct executions.
- `build/`: extracted OCaml sources and the native executable; ignored by Git.

The aggregation tests explicitly check mixed-group matching/mismatching,
timeouts, incomplete reference data, already-provable partial conflicts, and
duplicate instance accounting.
