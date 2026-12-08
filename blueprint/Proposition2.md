# Blueprint: DRT Proposition 2 (implementability)

Lean target: `proposition2` in `LinearContractTheory/Results/Proposition2.lean`.
Paper: DRT Appendix A.2, Proposition 2 ("immediate from LP duality of LP (11) with objective
`min 0`").

## Statement

```lean
theorem proposition2 (a : A) : M.WeaklyImplementable a ↔ ¬ M.HasCheaperRivalMixture a
```

## Paper proof (DRT)

Farkas / LP duality for the feasibility version of LP (11). The variables are `t ≥ 0` and the
constraints are the IC rows. A dual certificate normalizes to a convex combination of the rivals
with the same distribution and lower cost.

## Proposed Lean route

One line. Atlas-lean proves exactly this statement:

```lean
theorem proposition2 (a : A) : M.WeaklyImplementable a ↔ ¬ M.HasCheaperRivalMixture a :=
  M.weaklyImplementable_iff_no_cheaperRivalMixture a
```

The signature matches the atlas theorem: `{A O} [Fintype A] [Fintype O] (M : Model A O) (a : A)`,
with `Model.WeaklyImplementable` and `Model.HasCheaperRivalMixture` from
`Domains/Economics/ImplementableAction.lean`. The result file already opens
`Domains.Economics.HiddenAction`, so dot notation resolves. Atlas's proof runs `finite_farkas`
over `{j // j ≠ a}` × `O`, then normalizes the certificate in `cheaperMixture_of_certificate`.

## Depends on
- Results: none.
- Definition.lean preliminaries: none (the atlas import is already in `Definition.lean`).
- atlas: `Model.weaklyImplementable_iff_no_cheaperRivalMixture`.  ·  Mathlib: none.

## Missing preliminaries

None.

## Notes and risks

- `WeaklyImplementable` means LL + best response, with no tie-breaking and no IR. This is DRT's
  "implementable (up to tie-breaking)". No `IsSetting` hypothesis is needed, and none is present.
- Difficulty: trivial.
