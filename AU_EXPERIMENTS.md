# AU closure experiments

## Stable pre-choice baseline

The branch `baseline/au-before-choice` preserves the complete source snapshot
before adding any dependent choice axiom. It includes the previously ignored
`traverse.v`, `hintikka.v`, and legacy `tableau.v`, and the existing research
reports. The reports are historical records, not current verification results.
Local `.vscode` settings and compiler products are not part of the snapshot.

Rocq version: 9.1.0 (OCaml 4.14.2).

The baseline verification scope consists of these 14 modules, in this order:

```
utils nnf closure seqt semantics fml ptree proper size
unravel hintikka traverse rules prune
```

Each module was compiled from a fresh copy of the sources, without project
`.vo` files, using `rocq compile -R . LTLTab MODULE.v`. The dependency closure
was also checked with `rocq check -silent -R . LTLTab LTLTab.rules LTLTab.prune`.
AU/EU fulfilment and `model_existence` retain their statements. Their assumptions
are the existing `Classical_Prop.classic`. The generic AU marked closure and
total rule interfaces still require the explicit `subset_path_lifting` argument;
the default interface retains AU pending. No choice axiom is installed here.

The legacy `tableau.v` is preserved for history, **not verified**: its first
fresh compilation error is at line 23, `lexnat2` not found; it also uses obsolete
single-child/loop interfaces. The DC experiment must replace this driver.

## Branch policy

- Do not advance or merge into `baseline/au-before-choice`.
- Develop the explicitly choice-dependent version on `experiment/au-dc`.
- The future `experiment/au-finite` must start from `baseline/au-before-choice`,
  not from the DC branch.
- Commit verified milestones separately and audit their assumptions.

## DC milestone 1: marked closure and total rule composition

Baseline commit: `8d78b3d` (unchanged branch `baseline/au-before-choice`).

The new module `au_choice.v` contains exactly one explicit axiom:

```coq
Axiom ctl_dependent_choice :
  forall A : Type, FunctionalDependentChoice_on A.
```

The standard-library definition expands to:

```coq
forall (R : A -> A -> Prop),
  (forall x, exists y, R x y) -> forall x0,
  exists f : nat -> A, f 0 = x0 /\ forall n, R (f n) (f (S n)).
```

This supplies `subset_path_lifting` and discharges the existing explicit path
premise. `au_marked_child_unsatisfiable`, `au_marked_parent_unsatisfiable`,
`covered_marked_closes`, `execute_rule_dc`, and `execute_initial_rule_dc` now
have complete proofs/interfaces with no pending result. They depend on this
DC axiom and the existing `Classical_Prop.classic`. No functional choice,
classical epsilon, constructive indefinite description, proof irrelevance,
or functional extensionality axiom has been added.

AU/EU fulfilment and `model_existence` still depend only on `classic` and their
source/statements are unchanged. The old pending-returning interface is also
retained, so importing this experiment does not disguise its earlier boundary.

Reproducible verification: `python3 verify_rocq.py`. The script copies only
sources to a new temporary directory, compiles 15 modules in dependency order,
prints assumptions, and kernel-checks the audit and dependency closure. It
retains compiler logs and SHA-256 source hashes. Milestone 1 passed Rocq 9.1.0
compilation and `rocq check` (exit 0), with logs from the recorded run at
`/tmp/ctl-rocq-verify-1g6ryp90/`.

## DC milestone 2: the recursive driver

Milestone 1 commit: `26197e0`.

`tableau.v` replaces the non-compiling legacy driver. `tableau` recurses over
`wdoseqt` (a sequent plus its well-formedness proof) using `seqt_size` and the
existing lexicographic well-founded order. `tableau_children` recursively
collects an arbitrary list of child certificates. Each recursive call uses
`request_children_well_formed` and `request_children_decrease`. The rule body
uses `execute_rule_dc`, so there is no pending result and no global filler
requirement on nonempty-history recursive subtrees.

`tableau_initial` upgrades the empty-history root to the original `status`.
`ltree_from_G` returns the actual loop-resolved tree for an Open root.
`soundness` uses the unchanged `model_existence`; `completeness` uses the
unsatisfiability proof carried by Closed. `correctness`, `closed_correctness`,
and `decide_satisfiable` provide the NNF decision interface. `tableau_equation`
proves the well-founded recursion equation without functional extensionality
or proof irrelevance. All these definitions/theorems are kernel-checked under
the explicit DC schema and existing classical logic.

The old, unverified `fml_correctness` used `fml_satable`, which permits dead-end
frames. It is replaced by a theorem for the already-existing
`complete_fml_satable`. The old `fml_satable` and both force relations are left
unchanged. This distinction is necessary: `fml.v` already contains the dead-end
`AX False` counterexample to an unrestricted-frame completeness statement.

Full verification command:

```
python3 verify_rocq.py --with-driver
```

This compiles all 16 modules from fresh source copies, audits the old and new
theorems' assumptions, and runs `rocq check`. It then extracts the driver to
OCaml in the temporary verification directory and runs 16 smoke tests:
empty/serial/blocked, literals and contradictions, alpha/beta, multiple EX
successors, AX/EX conflict, serial AX False, immediate and impossible EU/AU,
both previous EU regressions, and the AU choice loop/marked-parent examples.
There are also kernel-checked end-to-end regression theorems in `tableau.v`.

The extracted decision procedure contains no computational choice axiom to
realize: DC is used in Prop-valued closure proofs and erased during extraction.
This is not a proof that the correctness theorem is independent of DC.
Direct `vm_compute` on the proof-carrying Rocq driver was not established as a
practical evaluator (an initial empty-input attempt timed out at 30 seconds).
The executable smoke tests therefore use extraction; kernel checking verifies
the logical results separately. Extraction reports access to the existing
opaque, decidable `ListDec.incl_dec`; no semantic axiom is supplied at runtime.

Final milestone 2 run: `/tmp/ctl-rocq-verify-ok0in9qi/`. All 16 fresh source
modules compiled, the assumptions audit compiled, `rocq check` returned 0,
and all 16 extracted execution tests passed. Source hashes were compared
against the workspace after verification and matched. `Print Assumptions`
reports only `ctl_dependent_choice` and `Classical_Prop.classic` for the new
driver/correctness results; the unchanged fulfilment/model-existence results
continue to report only `classic`.

The experimental source changes relative to the baseline are restricted to
the new `au_choice.v` and updates to `rules.v` and `tableau.v`. Documentation
and the reproducible verifier are additional files. In particular `proper.v`,
`traverse.v`, `semantics.v`, `unravel.v`, `hintikka.v`, and `fml.v` have no
experimental changes. No experiment has been merged into the baseline.
