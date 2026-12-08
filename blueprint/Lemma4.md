# Blueprint: DRT Lemma 4 (the telescoping welfare bound)

Lean target: `lemma4` in `LinearContractTheory/Results/Lemma4.lean`.
Paper: DRT §5.1, Lemma 4 and its proof (inequalities (3), (4)).

## Statement

```lean
theorem lemma4 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {k : ℕ} (hk : k < N M) :
    welfare M (e k) ≤
      ∑ i ∈ Finset.range (k + 1), (1 - chainShare M e i) * expReward M (e i)
```

DRT's `k ∈ [N]` and `a_k` correspond to Lean's `k < N` and `e k` (0-indexed). DRT's
`α_{i−1,i}` is `chainShare M e i`.

## Paper proof (DRT)

The proof is by induction on `k`.
- **Base case.** `α_{0,1} = 0` and `R_1 − c_1 ≤ R_1`.
- **Step.** By Corollary 2, `R_k − c_k ≥ R_{k−1} − c_{k−1}`. Also `R_k > R_{k−1}`. Observation 6
  with `a = a_k`, `a' = a_{k−1}` gives inequality (4). Add (4) to the induction hypothesis (3).

## Proposed Lean route

This route was checked with `lake env lean` (scratch file
`/tmp/claude-1000/s/632937414102/scratchpad/bp/S51Test.lean`). Corollary 2 was stubbed with
`sorry`; the rest compiles.

Do induction on `k` (`induction k with`). The bound `hk` is threaded through: in the step, `ih`
needs `k < N M`, which `omega` gives.

1. **Base, `k = 0`.** After
   `simp only [zero_add, Finset.sum_range_one, chainShare, if_true, welfare]`, the goal is
   `R₀ − c₀ ≤ R₀ − (c₀ / R₀) * R₀` with `R₀ := expReward M (e 0)`. Do not use A3 here. Split on
   `R₀ = 0 ∨ 0 < R₀`, using `expReward_nonneg`:
   - if `R₀ = 0`: `c₀/0 = 0` and the goal becomes `−c₀ ≤ 0`, which is `M.cost_nonneg`;
   - if `R₀ > 0`: `rw [sub_mul, one_mul, div_mul_cancel₀ _ h.ne']`, and the two sides are equal.
2. **Step, `k + 1`.** `rw [Finset.sum_range_succ]`. Then:
   - the induction hypothesis: `ih (by omega)`;
   - `hR : R(e k) < R(e (k+1))` from `he.1 (Set.mem_Iio.2 _) (Set.mem_Iio.2 hk) (by omega)`.
     `he.1` is the `StrictMonoOn` part of `IsLinImplEnum`;
   - `corollary2 M hM he hk : welfare (e k) ≤ welfare (e (k+1))`;
   - `observation6 M hM hR (corollary2 …)`;
   - `chainShare M e (k+1) = indiffShare M (e k) (e (k+1))` by `simp [chainShare]`. The `if` is
     false, and `k + 1 − 1 = k`.

   Close with `rw [hc]; linarith`.

## Depends on

- Results:
  - `Corollary2.lean` (`corollary2`);
  - `Observation6.lean` (`observation6`).
- Definition.lean: `chainShare`, `indiffShare`, `IsLinImplEnum`, `welfare`, `N`.
- atlas: `Model.payment_nonneg` (via `expReward_nonneg`).
- Mathlib: `Finset.sum_range_succ`, `Finset.sum_range_one`, `div_mul_cancel₀`, `omega`, `linarith`.

## Missing preliminaries

- `expReward_nonneg` (see `Observation6.md`).

## Notes and risks

- **Easy** once Corollary 2 is available. The proof is checked modulo Corollary 2.
- **Base case.** `chainShare 0 = c/R` and A3 do not give `c₀ = 0` without Corollary 3's argument.
  The proof above avoids this by handling `R₀ = 0` and `R₀ > 0` directly. The inequality
  holds with equality when `R₀ > 0`.
