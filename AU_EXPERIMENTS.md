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
