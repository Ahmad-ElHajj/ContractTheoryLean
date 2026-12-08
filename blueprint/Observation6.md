# Blueprint: DRT Observation 6 (welfare increments)

Lean target: `observation6` in `LinearContractTheory/Results/Observation6.lean`.
Paper: DRT §5.1, Observation 6 and its proof (inequality (2)).

## Statement

```lean
theorem observation6 (hM : IsSetting M) {a a' : A} (hR : expReward M a' < expReward M a)
    (hW : welfare M a' ≤ welfare M a) :
    welfare M a - welfare M a' ≤ (1 - indiffShare M a' a) * expReward M a
```

## Paper proof (DRT)

`R_a − R_{a'} > 0` and `R_a − R_{a'} ≥ c_a − c_{a'}` (from the welfare hypothesis), so
`α_{a',a} = (c_a − c_{a'})/(R_a − R_{a'}) ≤ 1`. Then
`R_{a'} − c_{a'} ≥ α R_{a'} − c_{a'} = α R_a − c_a` (the second step is the definition of `α`),
so `(R_a − c_a) − (R_{a'} − c_{a'}) ≤ (1 − α) R_a`.

The step `R_{a'} ≥ α R_{a'}` silently uses `R_{a'} ≥ 0`. In Lean this comes from nonnegative
rewards, which is the only part of `hM` that is used.

## Proposed Lean route

This route was checked with `lake env lean` on a scratch file
(`/tmp/claude-1000/s/632937414102/scratchpad/bp/S51Test.lean`). It compiles and uses only the
standard axioms.

1. `hD : 0 < R_a − R_{a'}` by `sub_pos.2 hR`.
2. `hα : indiffShare M a' a * (R_a − R_{a'}) = c_a − c_{a'}` by `div_mul_cancel₀ _ hD.ne'`.
3. `hα1 : indiffShare M a' a ≤ 1` by `rw [indiffShare, div_le_one hD]`, then `unfold welfare at hW`
   and `linarith`.
4. `R_{a'} ≥ 0`. This is the proposed preliminary `expReward_nonneg`, i.e.
   `M.payment_nonneg hM.1 a'` from atlas.
5. `have h := mul_nonneg (sub_nonneg.2 hα1) (expReward_nonneg …)`, then `unfold welfare` and
   `nlinarith`. The certificate is linear in the product atoms:
   `RHS − LHS = (1 − α) R_{a'}`.

```lean
  have hD : 0 < expReward M a - expReward M a' := sub_pos.2 hR
  have hα : indiffShare M a' a * (expReward M a - expReward M a') = M.cost a - M.cost a' :=
    div_mul_cancel₀ _ hD.ne'
  have hα1 : indiffShare M a' a ≤ 1 := by
    rw [indiffShare, div_le_one hD]; unfold welfare at hW; linarith
  have h := mul_nonneg (sub_nonneg.2 hα1) (expReward_nonneg M hM a')
  unfold welfare
  nlinarith
```

## Depends on

- Results: none.
- Definition.lean: `welfare`, `indiffShare`, `IsSetting`.
- atlas: `Model.payment_nonneg`.
- Mathlib: `div_mul_cancel₀`, `div_le_one`, `mul_nonneg`, `sub_nonneg`, `nlinarith`.

## Missing preliminaries

- `expReward_nonneg (hr : ∀ j, 0 ≤ M.reward j) (a : A) : 0 ≤ expReward M a`, proved by
  `M.payment_nonneg hr a`. It is also used by Lemma 4 and Theorem 3. A variant taking
  `(hM : IsSetting M)` is equally fine.

## Notes and risks

- **Easy.** The proof is checked.
- The hypothesis `hR` (strict) is needed for the division. The welfare hypothesis gives `α ≤ 1`.
  A1, A2 and A3 are not used.
