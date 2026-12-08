# Blueprint: DRT Lemma 1 (monotonicity of the upper-envelope mapping)

Lean target: `lemma1` in `LinearContractTheory/Results/Lemma1.lean`.
Paper: DRT §3, Lemma 1; proof in App. D.2.

## Statement

```lean
theorem lemma1 (hM : IsSetting M) {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α < α') (hα' : α' ≤ 1) {a : A}
    (ha : OnUpperEnvelope (expReward M) M.cost α a) :
    (∃ a', OnUpperEnvelope (expReward M) M.cost α' a') ∧
      ∀ a', OnUpperEnvelope (expReward M) M.cost α' a' →
        a' = a ∨ (expReward M a < expReward M a' ∧ M.cost a < M.cost a' ∧
          welfare M a ≤ welfare M a')
```

`OnUpperEnvelope R c α a := 0 ≤ α R a − c a ∧ (∀ b, α R b − c b ≤ α R a − c a) ∧
∀ b, α R b − c b = α R a − c a → R b ≤ R a`.

## Paper proof (DRT)

The envelope of lines with nonnegative slopes `R_a` is convex, so it crosses zero at most once
(`u(α) ≠ ∅ ⟹ u(α') ≠ ∅`) and its slopes increase (`R_a < R_{a'}`); A1 gives `c_a < c_{a'}`; if
`R_a − c_a > R_{a'} − c_{a'}`, line `ℓ_a` would lie above `ℓ_{a'}` at both `0` and `1`, contradicting
`u(α') = a'`. DRT claim the three strict facts even if `u(α) = u(α')`; the Lean statement allows
`a' = a` (see the docstring).

## Proposed Lean route

Write `R := expReward M`, `c := M.cost`, `U β b := β R b − c b`.
`hM = ⟨hr, ⟨hinj, hmono⟩, -, -⟩`.

**Existence.**
1. `U α' a ≥ U α a ≥ 0`, since `R a ≥ 0` (proposed `expReward_nonneg hr`) and `α ≤ α'`.
2. Apply the proposed generic `exists_onUpperEnvelope` with the witness `a`. Its proof:
   `Finset.exists_max_image univ (U α')` gives a utility maximizer `a₁`; let
   `T := univ.filter (fun b => U α' b = U α' a₁)`, and `Finset.exists_max_image T R` gives `a₂`;
   then `a₂` satisfies all three clauses (nonnegativity from step 1).

**Order.** Let `a'` be on the envelope at `α'`, `a' ≠ a` (else left disjunct).
3. From `ha.2.1 a'` and `ha'.2.1 a`:
   `U α a' ≤ U α a` and `U α' a ≤ U α' a'`. Adding: `(α' − α)(R a' − R a) ≥ 0`, so `R a ≤ R a'`
   (`nlinarith` or `le_of_mul_le_mul_left` with `α' − α > 0`).
4. `R a ≠ R a'` by `hinj` (`a ≠ a'`), so `R a < R a'`; then `c a < c a'` by `hmono`.
5. Welfare: from `U α' a ≤ U α' a'`, `c a' − c a ≤ α'(R a' − R a) ≤ R a' − R a` (since `α' ≤ 1`,
   `R a' − R a > 0`): `welfare M a ≤ welfare M a'` (`unfold welfare; nlinarith`).

## Depends on
- Results: none
- Definition.lean preliminaries: definitions only (`OnUpperEnvelope`, `welfare`)
- atlas: `Model.payment_nonneg` (via `expReward_nonneg`)
- Mathlib: `Finset.exists_max_image`, `nlinarith`

## Missing preliminaries

- `expReward_nonneg (hr : ∀ j, 0 ≤ M.reward j) (a : A) : 0 ≤ expReward M a`.
- `exists_onUpperEnvelope [Fintype A] {R c : A → ℝ} {α : ℝ} (h : ∃ a, 0 ≤ α * R a - c a) :
  ∃ a, OnUpperEnvelope R c α a` (pure `(R, c)` fact; also used by Corollary 1 and §4).
- `OnUpperEnvelope.eq_of_injective {R c : A → ℝ} (hR : Function.Injective R) {α : ℝ} {a b : A}
  (ha : OnUpperEnvelope R c α a) (hb : OnUpperEnvelope R c α b) : a = b`
  (ties both ways: `R a ≤ R b ≤ R a`). Not needed here, but the natural companion.

## Notes and risks

- Uses: nonnegative rewards (existence only, via `R a ≥ 0`) and A1 (both clauses). **Not A2, not
  A3**, and `hα : 0 ≤ α` is unused. An A3-free primed version with hypotheses
  `(hr : ∀ j, 0 ≤ M.reward j) (h1 : NoDominatedActions (expReward M) M.cost)` serves Theorem 5;
  its first conjunct is exactly "the IR region of linear contracts is an up-set in `α`".
- The strict claims in the second disjunct are all derived from `a' ≠ a` plus A1; no convexity
  argument is needed.
- Difficulty: easy.
