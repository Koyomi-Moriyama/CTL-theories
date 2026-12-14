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
