# Blueprint: DRT Proposition 1 (MLR ⟹ FOSD; the converse fails)

Lean target: `proposition1`, `proposition1_converse_fails` in
`LinearContractTheory/Results/Proposition1.lean`.
Paper: DRT §2, "Regularity assumptions" (cited from [42], stated without proof).

## Statement

```lean
theorem proposition1 (F G : StdSimplex ℝ O)
    (h : LikelihoodRatioMonotone F.weights G.weights) :
    FirstOrderDominates F.weights G.weights

theorem proposition1_converse_fails :
    ∃ F G : StdSimplex ℝ (Fin 3),
      FirstOrderDominates F.weights G.weights ∧ ¬ LikelihoodRatioMonotone F.weights G.weights
```

(`O` is `[Fintype O] [LinearOrder O]`; `LikelihoodRatioMonotone f g := ∀ j j', j < j' →
f j * g j' ≤ f j' * g j`; `FirstOrderDominates f g := ∀ k, ∑ j with k ≤ j, g j ≤ ∑ j with k ≤ j, f j`.)

## Paper proof (DRT)

Stated without proof (classical fact, reference [42]).

## Proposed Lean route

**Part 1** (cross-multiplied MLR, no division, so 0/0 cases need no care). Fix `k`. Let
`U := univ.filter (k ≤ ·)` and `L := univ.filter (¬ k ≤ ·)` (i.e. `j < k`).

1. For `j ∈ L`, `j' ∈ U` we have `j < j'` (`lt_of_lt_of_le` after `not_le`), so
   `F j * G j' ≤ F j' * G j` by `h`.
2. Sum over `L ×ˢ U` (double `Finset.sum_le_sum`) and factor with `Finset.sum_mul_sum`:
   `F(L) * G(U) ≤ F(U) * G(L)` where `F(S) := ∑ j ∈ S, F.weights j`.
3. Totals: `F(U) + F(L) = 1` and `G(U) + G(L) = 1` by `Finset.sum_filter_add_sum_filter_not`
   and `StdSimplex.total_of_fintype` (namespace `Convexity`).
4. Substitute `F(L) = 1 − F(U)`, `G(L) = 1 − G(U)`: `G(U) − F(U)G(U) ≤ F(U) − F(U)G(U)`, so
   `G(U) ≤ F(U)`. `nlinarith` / `linarith` after `ring_nf` with the products as atoms.

**Part 2** (explicit witness). `F = (1/2, 0, 1/2)`, `G = (1/2, 1/2, 0)`:
- Build with `StdSimplex.duple 0 2 (s := 1/2) (t := 1/2)` and `StdSimplex.duple 0 1 …`
  (both in `Mathlib/Geometry/Convex/ConvexSpace/Defs.lean`); weights are
  `Finsupp.single x s + Finsupp.single y t`, evaluated by `Finsupp.add_apply`,
  `Finsupp.single_apply`.
- FOSD: `∀ k : Fin 3`, `fin_cases k` and compute tails: `k=0`: `1 ≤ 1`; `k=1`: `1/2 ≤ 1/2`;
  `k=2`: `0 ≤ 1/2`. `simp [Finset.sum_filter, Fin.sum_univ_three]` then `norm_num`.
- Not MLR: take `j = 0`, `j' = 1`: `F 0 * G 1 = 1/4 > 0 = F 1 * G 0`.

## Depends on
- Results: none
- Definition.lean preliminaries: none (only the definitions)
- atlas: none
- Mathlib: `Finset.sum_mul_sum`, `Finset.sum_le_sum`, `Finset.sum_filter_add_sum_filter_not`,
  `Convexity.StdSimplex.total_of_fintype`, `Convexity.StdSimplex.duple`, `Finsupp.single_apply`,
  `Fin.sum_univ_three`

## Missing preliminaries

None.

## Notes and risks

- Part 1 was checked in a scratch file (`sum_filter_add_sum_filter_not` twice, `key` via
  `rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]` + double `Finset.sum_le_sum`
  with `h j j' (lt_of_lt_of_le hj hj')`, then `set FU/GU`, rewrite the complements as `1 − FU`,
  `1 − GU`, `nlinarith`): about 20 lines.
- The cross-multiplied definition makes Part 1 a pure finite-sum inequality; no zero-probability
  case analysis is needed (unlike DRT's Definition 1 with its "at least one positive" proviso).
- Evaluating `duple` weights may need `Finsupp.coe_add`/`Pi.add_apply` and `decide` on `Fin 3`
  equalities; alternatively construct `StdSimplex` directly via `⟨Finsupp.equivFunOnFinite.symm
  ![…], …⟩` if `duple` simp is awkward.
- `A` is an unused type variable of the section; harmless.
- Difficulty: easy.
