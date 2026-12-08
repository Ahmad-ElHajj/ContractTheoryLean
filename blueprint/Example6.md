# Blueprint: DRT Example 6 (a setting without MLRP)

Lean target: `example6` in `LinearContractTheory/Results/Example6.lean`.
Paper: DRT App. B.1, Example 6 (from [11]).

## Statement

```lean
theorem example6 (M : Model (Fin 2) (Fin 3)) (hM : IsExample6 M) :
    ¬ MLRP M ∧
      (∀ o, (M.law 0).weights o = 1/3 * ![1, 0, 0] o + 2/3 * ![0, 1/2, 1/2] o) ∧
      (∀ o, (M.law 1).weights o = 1/3 * ![1, 0, 0] o + 2/3 * ![0, 1/4, 3/4] o) ∧
      LikelihoodRatioMonotone ![1, 0, 0] ![1, 0, 0] ∧
      LikelihoodRatioMonotone ![0, 1/4, 3/4] ![0, 1/2, 1/2]
```

## Paper proof (DRT)

Stated by example. `F₁ = (1/3,1/3,1/3)` with `c₁ = 0`, and `F₂ = (1/3,1/6,1/2)` with `c₂ = 1`.
Each `F_i` equals `(1/3) F_i¹ + (2/3) F_i²`, and both component ratios are monotone. DRT leave the
failure of MLRP implicit.

## Proposed Lean route

Run `obtain ⟨hx, h0, h1, hc0, hc1⟩ := hM`.

1. **¬ MLRP.** Intro `h`. Specialize `h 0 1 (by rw [hc0, hc1]; norm_num) 0 1 (by decide)`. The
   resulting inequality is `F₂(0) F₁(1) ≤ F₂(1) F₁(0)`, that is `1/3·1/3 ≤ 1/6·1/3`. That is false
   (`1/9 > 1/18`). Rewrite with `h0`, `h1`, then close with `norm_num` (using
   `Matrix.cons_val_zero`, `Matrix.cons_val_one` and `Matrix.cons_val_two` if `simp` needs them).
   The pair `(1, 2)` gives `1/18 ≤ 1/6` and does not violate MLRP. Only `(0, 1)` does.
2. **Mixture identities.** Intro `o`, rewrite with `h0` or `h1`, then
   `fin_cases o <;> norm_num`.
3. **Component LR monotonicity.** Intro `j j' hjj'`, then
   `fin_cases j <;> fin_cases j' <;> simp_all <;> norm_num`.
   - For `![1,0,0]` against itself, every product with `j < j'` is `0 ≤ 0`.
   - For `![0,1/4,3/4]` against `![0,1/2,1/2]`: `(0,1)` and `(0,2)` give `0 ≤ 0`, and `(1,2)` gives
     `1/8 ≤ 3/8`.
   - The cases with `j ≥ j'` are discharged from `hjj'` by `simp_all` or `decide`.

## Depends on

- Results: none.
- Definition.lean: `IsExample6`, `MLRP`, `LikelihoodRatioMonotone`.
- atlas: none.
- Mathlib: `fin_cases`, `norm_num`, `Matrix.cons_val_zero`, `Matrix.cons_val_one`,
  `Matrix.cons_val_two`.

## Missing preliminaries

None.

## Notes and risks

- `hx` (the rewards) is not needed.
- Watch that `![1, 0, 0]` elaborates at type `Fin 3 → ℝ`. The statement already compiles, so it
  does.
- Difficulty: easy (pure computation).
