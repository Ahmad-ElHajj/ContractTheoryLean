# Blueprint: DRT Proposition 3 (monotone implementability)

Lean target: `proposition3` in `LinearContractTheory/Results/Proposition3.lean`.
Paper: DRT Appendix A.2, Proposition 3 (by LP duality of the monotone feasibility LP displayed
there).

## Statement

```lean
theorem proposition3 [LinearOrder O] (a : A) :
    MonotonelyImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a
```

with

- `MonotonelyImplementable M a := ∃ t, LimitedLiability t ∧ Monotone t ∧ M.BestResponse t a`;
- `HasCheaperDominatingRivalMixture M a := ∃ μ : StdSimplex ℝ {j // j ≠ a},
  FirstOrderDominates (mixture law) (M.law a).weights ∧ E_μ[c] < c_a`;
- `FirstOrderDominates f g := ∀ k, ∑ j with k ≤ j, g j ≤ ∑ j with k ≤ j, f j`.

## Paper proof (DRT)

Write down the LP `min 0` subject to the IC rows, `t_j ≥ t_{j−1}` and `t ≥ 0`. Its dual has
`λ ≥ 0` on rivals and `μ ≥ 0` on the monotonicity rows. Eliminating `μ` leaves exactly the tail
inequalities of first-order dominance. No further detail is given.

## Proposed Lean route

**Change of variables.** Monotone nonnegative contracts are exactly the nonnegative combinations of
the upper-tail indicators `u_k o := if k ≤ o then 1 else 0` (`k ∈ O`). Then
`M.payment (∑ k, z k • u_k) j = ∑ k, z k * T_j k`, where `T_j k := ∑ o with k ≤ o, (M.law j).weights o`.
This turns the problem into a plain Farkas system in `z ≥ 0` and needs no predecessor function on
`O`.

1. **Tail payments** (preliminary `payment_tailSum`). Use `Finset.mul_sum`, `Finset.sum_comm`,
   `Finset.sum_filter` and `mul_ite`.
2. **Decomposition** (preliminary `exists_tail_decomposition`). Every `t ≥ 0`, `Monotone t` equals
   `∑ k, z k * u_k` for some `z ≥ 0`. Prove it by strong induction on
   `(univ.filter (0 < t ·)).card`.
   - If the set is empty, `t = 0`; take `z = 0`.
   - Otherwise let `k₀ := (univ.filter (0 < t ·)).min' _` and `δ := t k₀ > 0`. Set
     `t' := t − δ • u_{k₀}`.
   - `t'` is nonnegative and monotone: for `o ≥ k₀`, `t o ≥ δ` by monotonicity; for `o < k₀`,
     `t o = 0` by minimality of `k₀`.
   - Its positive set is strictly smaller, because `k₀` drops out (`Finset.card_lt_card`,
     `Finset.filter_ssubset`).
   - Recurse and add `δ` at `k₀` (`Pi.single`).
3. **FOSD ⇒ expectation** (preliminary `sum_mul_le_of_firstOrderDominates`). If `f` FOSD `g` and
   `t ≥ 0` is monotone, then `∑ g * t ≤ ∑ f * t`. Proof: decompose `t` by step 2; each tail term
   is `z k * (tail_g k) ≤ z k * (tail_f k)` (`Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`).
4. **(⇒)** Given `t` and `μ`, average the best-response inequalities
   `pay_a − c_a ≥ pay_j − c_j` over `μ`:
   - `E_μ[pay_j(t)]` is `∑ o, mix(o) * t o`, after unfolding and `Finset.sum_comm`;
   - step 3 gives `∑ o, mix(o) * t o ≥ pay_a(t)`;
   - hence `c_a ≤ E_μ[c]`, contradicting `hμ.2`.

   Use `μ.total_of_fintype` for `E_μ[const] = const`.
5. **(⇐)** Apply a public copy of atlas's `finite_farkas` (preliminary below) with:
   - rows `I = {j // j ≠ a}` and columns `J = O`;
   - `B j k := T_j k − T_a k` and `b j := c_j − c_a`.

   Show the dual condition. Let `y ≥ 0` with `∀ k, 0 ≤ ∑ j, B j k * y j`, and suppose
   `∑ j, b j * y j < 0`. Then `y ≠ 0`, so `s := ∑ y > 0`. Normalize `y` to `μ` (preliminary
   `exists_stdSimplex_normalize`, modelled on atlas's private `cheaperMixture_of_certificate`):
   - the column condition divided by `s`, after `Finset.sum_comm`, is exactly
     `FirstOrderDominates mix (M.law a).weights`;
   - `∑ b y < 0` divided by `s` is `E_μ[c] < c_a`.

   This contradicts the hypothesis. So `z ≥ 0` exists with `∑ k, B j k z k ≤ b j`. Then
   `t := fun o => ∑ k, z k * u_k o` is nonnegative and monotone (termwise, since
   `k ≤ o → k ≤ o'`). It is a best response by step 1 and `Model.bestResponse_iff`; the case
   `j = a` is trivial.

## Depends on
- Results: none.
- Definition.lean preliminaries: `FirstOrderDominates`, `MonotonelyImplementable`,
  `HasCheaperDominatingRivalMixture`.
- atlas: `Model.bestResponse_iff`, `Model.payment`, `expectedUtility`. Atlas's `finite_farkas` is
  **private** in `ImplementableAction.lean`, so copy it. Its proof is 40 lines on top of the public
  `Matrix.exists_nonneg_mulVec_le_iff` (`MathlibExt/Analysis/Convex/LinearProgrammingDuality.lean`).
- Mathlib: `Finset.sum_comm`, `Finset.sum_filter`, `Finset.min'`, `Finset.min'_le`,
  `Finset.min'_mem`, `Finset.card_lt_card`, `Finset.filter_ssubset`, `Finsupp.onFinset`,
  `StdSimplex.total_of_fintype`.

## Missing preliminaries

```lean
/-- Public copy of atlas `ImplementableAction.finite_farkas` (private there). -/
theorem finite_farkas {I J : Type*} [Fintype I] [Fintype J] (B : I → J → ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, B i j * x j ≤ b i) ↔
      ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ ∑ i, B i j * y i) → 0 ≤ ∑ i, b i * y i
/-- Normalizing a nonnegative weight vector with positive mass. -/
theorem exists_stdSimplex_normalize {I : Type*} [Fintype I] (y : I → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hs : 0 < ∑ i, y i) :
    ∃ μ : StdSimplex ℝ I, ∀ f : I → ℝ, expectedUtility f μ = (∑ i, y i * f i) / ∑ i, y i
theorem payment_tailSum [LinearOrder O] (M : Model A O) (z : O → ℝ) (j : A) :
    M.payment (fun o => ∑ k, z k * if k ≤ o then 1 else 0) j =
      ∑ k, z k * ∑ o with k ≤ o, (M.law j).weights o
theorem exists_tail_decomposition [LinearOrder O] {t : O → ℝ} (h0 : ∀ o, 0 ≤ t o)
    (hm : Monotone t) :
    ∃ z : O → ℝ, (∀ k, 0 ≤ z k) ∧ ∀ o, t o = ∑ k, z k * if k ≤ o then 1 else 0
theorem sum_mul_le_of_firstOrderDominates [LinearOrder O] {f g t : O → ℝ}
    (hfg : FirstOrderDominates f g) (h0 : ∀ o, 0 ≤ t o) (hm : Monotone t) :
    ∑ o, g o * t o ≤ ∑ o, f o * t o
```

## Notes and risks

- **Edge case `A = {a}`.** There are no rivals, `StdSimplex ℝ {j // j ≠ a}` is empty, and the
  `I`-indexed Farkas system is trivially feasible. Both sides hold.
- **Decidability.** `FirstOrderDominates` is elaborated with `LinearOrder`'s `decidableLE`, while
  `HasCheaperDominatingRivalMixture` sits under `open Classical`. Since the filter lives inside
  `FirstOrderDominates`, there should be no instance clash. Still, state `payment_tailSum` with
  `∑ o with k ≤ o` so that it matches syntactically.
- **Alternative.** Work with variables `t` plus explicit monotonicity rows over pairs `o ≤ o'`;
  the dual's flow `ν` telescopes on tails. That avoids the decomposition for (⇐) but still needs
  step 3 for (⇒). The tail-indicator route is uniform.
- Difficulty: medium. The decomposition induction (step 2) is the main new proof; the rest mirrors
  atlas's Proposition 2.
