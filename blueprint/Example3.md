# Blueprint: DRT Example 3 (two outcomes satisfy MLRP)

Lean target: `example3` in `LinearContractTheory/Results/Example3.lean`.
Paper: DRT App. B.1, Example 3.

## Statement

```lean
theorem example3 (M : Model A (Fin 2)) (hx : M.reward 0 < M.reward 1)
    (hc : ∀ a a', M.cost a < M.cost a' → expReward M a < expReward M a') : MLRP M
```

## Paper proof (DRT)

With `m = 2` outcomes `ℓ < h`, the probability `F_{i,h}` of the high outcome is strictly increasing
in cost (because the expected outcome is), "thus MLRP holds". No further detail.

## Proposed Lean route

1. Expected reward is affine in the top probability. atlas `payment_fin_two` (in
   `Domains.Economics.BinaryContracts`) gives
   `expReward M a = x₀ + (M.law a).weights 1 * (x₁ − x₀)` (unfold `expReward`).
2. Fix `a a'` with `M.cost a < M.cost a'`. By `hc`, `expReward M a < expReward M a'`. Since
   `x₁ − x₀ > 0` (`hx`), this gives `p < q`, where `p = (M.law a).weights 1` and
   `q = (M.law a').weights 1`. Cancel the positive factor with `mul_lt_mul_iff_of_pos_right` or
   `nlinarith`.
3. `LikelihoodRatioMonotone (M.law a').weights (M.law a).weights`: intro `j j' hjj'`. In `Fin 2`,
   `j < j'` forces `j = 0` and `j' = 1` (`fin_cases j <;> fin_cases j' <;> simp_all`, or
   `omega` on the values).
4. The remaining goal is `(1 − q) * p ≤ q * (1 − p)`, after rewriting
   `weights 0 = 1 − weights 1` with Mathlib `StdSimplex.total_fin_two`. It is equivalent to
   `p ≤ q`, since the `p q` terms cancel: `nlinarith` or `linarith` after `ring_nf`.

## Depends on

- Results: none.
- Definition.lean: `expReward`, `MLRP`, `LikelihoodRatioMonotone`.
- atlas: `Domains.Economics.BinaryContracts.payment_fin_two`.
- Mathlib: `Convexity.StdSimplex.total_fin_two`, `fin_cases`.

## Missing preliminaries

None.

## Notes and risks

- Proposition 7 needs the same fact for an arbitrary two-element ordered `O`, not for `Fin 2`.
  This statement is tied to `Fin 2`, so Proposition 7 should reprove the three-line argument
  (see `Proposition7.md`) rather than transport the model along `Fintype.orderIsoFinOfCardEq`.
- `Fintype A` is not needed and not assumed.
- Difficulty: easy.
