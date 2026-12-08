# Blueprint: DRT Lemma 3 (restricting to affine contracts)

Lean target: `lemma3` in `LinearContractTheory/Results/Lemma3.lean`.
Paper: DRT §4.1, Lemma 3 with Claims 1–4 and Observation 4; Claims 1, 2, 4 in Appendix E.

## Statement

```lean
theorem lemma3 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) (t : O → ℝ)
    (ht : Model.LimitedLiability t) :
    ∃ F, S.Compatible F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
      payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineContract α₀ α₁)
```

## Paper proof (DRT)

Write `0 = x₁ < … < x_m`. Let `F'_a` be supported on `{x₁, x_m}` with mean `R_a`.
- **Claim 1 (`t₁ > t_m`).** Take `F = F'`. Payments decrease in `R_a`, so the implemented action
  has `R ≤ R_z` for the zero-cost action `z`. The linear contract `0` does at least as well.
- **Otherwise,** let `l₁ = α₀ + α₁ x` be the line through `(x₁, t₁)` and `(x_m, t_m)`. Then
  `α₀ = t₁ ≥ 0` and `α₁ ≥ 0`. If `t` is affine we are done.
- **Claim 2.** Otherwise some `(x_j, t_j)` is off `l₁`. Let `F''_a` be supported on `{x₁, x_j}`
  or on `{x_j, x_m}`, with mean `R_a`. Let `i*` be the action the affine contract `l₁`
  implements.
  - **Claim 3 (point above `l₁`).** Take `F_{i*} = F''`, `F_k = F'` otherwise. By Observation 4,
    `t` pays `l₁(R_k)` for `k ≠ i*` and at least `l₁(R_{i*})` for `i*`. So `t` still implements
    `i*`, at a higher payment.
  - **Claim 4 (point below `l₁`).** Take `F_{i*} = F'`, `F_k = F''` otherwise. By Observation 4,
    `t` pays exactly `l₁(R_{i*})` for `i*` and at most `l₁(R_k)` for the others.

## Proposed Lean route

**Step 0. Data from `hS`.**
`obtain ⟨hcard, hr, hinj, ⟨F₀, hF₀⟩, hstd, ⟨o₁, hx₁⟩⟩ := hS`.
- Let `oₘ` maximize `S.reward` (`Finite.exists_max`, or `Finset.exists_max_image` on `univ`).
- `0 < x oₘ`: since `3 ≤ card O`, some `o ≠ o₁` exists (`Fintype.exists_ne_of_one_lt_card`).
  By `hinj`, `x o ≠ 0`, so `0 < x o ≤ x oₘ`. Hence `oₘ ≠ o₁`.
- For every action `a`, `S.expReward a ∈ [0, x oₘ]`. The lower bound is `S.expReward_nonneg`.
  The upper bound: `S.expReward a = expectedUtility x (F₀ a) ≤ x oₘ`, by
  `Finset.sum_le_sum` and `total_of_fintype`.
- Package this as preliminary `exists_extreme_outcomes` (below).
- Set `α₀ := t o₁` and `α₁ := (t oₘ − t o₁) / x oₘ`.

**Step 1. Two-point distributions.** Use preliminary `twoPoint` (below). On `{o, o'}` with
`x o < x o'` and `R ∈ [x o, x o']` it has mean `R`. By `observation4` (Results/Observation4), it
gives `expectedUtility u (twoPoint …) = u o + (u o' − u o)/(x o' − x o) * (R − x o)`.
- `F' a := twoPoint o₁ oₘ (S.expReward a)`.
- `F''_j a := if S.expReward a ≤ x j then twoPoint o₁ j _ else twoPoint j oₘ _`.

Both are compatible by construction (`S.Compatible` is the mean condition). So is any pointwise
mix `fun k => if k = i then G k else G' k` of compatible families.

**Step 2. Invariance of the affine contract.** For compatible `F`:
- `(S.toModel F).payment (S.affineContract α₀ α₁) a = α₀ + α₁ * S.expReward a`, from
  `payment_affineWage` (Observation5 blueprint), `affineWage_toModel` and `expReward_toModel`.
- Hence `payoff_congr` / `implements_congr` (below) show that `Implements (S.toModel F) aff i`
  does not depend on the compatible `F`.
- Choose `i*` once: `exists_implements` in `S.toModel F₀`. The affine contract has limited
  liability: `α₀ = t o₁ ≥ 0` and `α₁ ≥ 0` in the case where it is used.

**Step 3. Claim 1 (`t oₘ < t o₁`).** Take `F = F'`, `α₀ = α₁ = 0`.
- Under `F'`, `payment t a = t o₁ + s * R_a` with slope `s = (t oₘ − t o₁)/x oₘ < 0`.
- Let `t` implement `i` (`exists_implements`), and let `z` have cost `0`.
- BR gives `pay(i) − c_i ≥ pay(z)`, so `pay(i) ≥ pay(z)`, so `R_i ≤ R_z`.
- `payoff t = R_i − pay(i) ≤ R_i ≤ R_z`, using `Model.payment_nonneg ht`.
- `S.affineContract 0 0` is the zero contract. It implements some `b`, and `z` is also a best
  response to it. So `Selected` gives `R_z ≤ R_b = payoff (affine 0 0)`.

**Step 4. Case `t o₁ ≤ t oₘ`.** Then `0 ≤ α₀` (`ht o₁`) and `0 ≤ α₁` (`div_nonneg`). Split on
`∃ j, l₁(x j) < t j`, else `∃ j, t j < l₁(x j)`, else `t = S.affineContract α₀ α₁` (funext;
the last case uses any compatible `F`, `le_rfl`). This replaces DRT's collinearity Claim 2.
- In the first two cases, `j ≠ o₁` and `j ≠ oₘ`, because `t` agrees with `l₁` there
  (`field_simp`).
- So `0 < x j < x oₘ`, by `hinj`, `hr` and the maximality of `oₘ`.

**Step 5. Claims 3 and 4 via payment-shift.** Apply preliminary `payoff_le_of_payment_shift`
with `s = S.affineContract α₀ α₁` implementing `i*`, and `Δ_k = pay_t(k) − pay_s(k)`.
- **Claim 3:** `F := fun k => if k = i* then F''_j k else F' k`. Then `Δ_k = 0` for `k ≠ i*`
  (Observation 4 on `{o₁, oₘ}` gives `l₁(R_k)`) and `Δ_{i*} ≥ 0`.
- **Claim 4:** `F := fun k => if k = i* then F' k else F''_j k`. Then `Δ_{i*} = 0` and
  `Δ_k ≤ 0`.
- **Chord comparisons.** With `δ := t j − l₁(x j)`:
  - on `{o₁, j}`, `l₂(R) − l₁(R) = δ · R / x j`;
  - on `{j, oₘ}`, `l₃(R) − l₁(R) = δ · (x oₘ − R)/(x oₘ − x j)`.

  Prove each identity by `field_simp; ring`. The signs then follow from `R ∈ [0, x oₘ]`.

## Depends on
- Results: `Observation4` (`observation4`); `Observation5.md`'s preliminary `payment_affineWage`.
- Definition.lean preliminaries: `exists_implements`, `payoff_eq`, `affineWage_toModel`,
  `linearWage_toModel`.
- atlas: `Model.payment_nonneg`, `Model.bestResponse_iff`, `Model.payment_const`,
  `Model.Selected`.  ·  Mathlib: `StdSimplex.duple`, `StdSimplex.weights_duple`,
  `Finite.exists_max`, `Fintype.exists_ne_of_one_lt_card`, `Finset.sum_le_sum`, `div_nonneg`.

## Missing preliminaries

```lean
-- Ambiguous settings (namespace AmbiguousSetting)
theorem expReward_toModel {F} (hF : S.Compatible F) : expReward (S.toModel F) = S.expReward
theorem isSetting_toModel (hS : S.IsAmbiguous) {F} (hF : S.Compatible F) :
    IsSetting (S.toModel F)
theorem exists_extreme_outcomes (hS : S.IsAmbiguous) :
    ∃ o₁ oₘ, S.reward o₁ = 0 ∧ 0 < S.reward oₘ ∧ (∀ o, S.reward o ≤ S.reward oₘ) ∧
      ∀ a, S.expReward a ≤ S.reward oₘ
-- Two-point lotteries
theorem expectedUtility_duple (u : O → ℝ) (o o' : O) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : s + r = 1) : expectedUtility u (StdSimplex.duple o o' hs hr h) = s * u o + r * u o'
noncomputable def twoPoint (x : O → ℝ) (o o' : O) (R : ℝ) (hlt : x o < x o')
    (h₁ : x o ≤ R) (h₂ : R ≤ x o') : StdSimplex ℝ O  -- duple with weights (x o' − R, R − x o)/(x o' − x o)
theorem expectedUtility_twoPoint_mean : expectedUtility x (twoPoint x o o' R hlt h₁ h₂) = R
theorem twoPoint_weights_eq_zero : o'' ≠ o → o'' ≠ o' → (twoPoint x o o' R …).weights o'' = 0
-- Invariance: same costs, rewards and payments ⇒ same implementation and payoff
theorem implements_congr {M M' : Model A O} {t t' : O → ℝ} (hc : ∀ a, M.cost a = M'.cost a)
    (hR : ∀ a, expReward M a = expReward M' a) (hp : ∀ a, M.payment t a = M'.payment t' a)
    (a : A) : Implements M t a ↔ Implements M' t' a
theorem payoff_congr (same hypotheses) : payoff M t = payoff M' t'
-- Payment shift (replaces DRT's "t also incentivizes a_{i*}")
theorem payoff_le_of_payment_shift [Finite A] {M : Model A O} (hz : HasZeroCostAction M.cost)
    {s t : O → ℝ} {a : A} (hs : Implements M s a) (ht : Model.LimitedLiability t)
    (hΔ : ∀ k, M.payment t k - M.payment s k ≤ M.payment t a - M.payment s a)
    (h0 : 0 ≤ M.payment t a - M.payment s a) : payoff M t ≤ payoff M s
```

- `payoff_le_of_payment_shift`: let `t` implement `b`. From `u_t(b) ≥ u_t(a)` and `Δ_b ≤ Δ_a`
  we get `u_s(b) ≥ u_s(a)`. So `b` is a best response under `s`, `Δ_b = Δ_a`, and
  `profit_t(b) = profit_s(b) − Δ_a ≤ profit_s(a)`.
- `implements_congr`: unfold `Implements`, `Selected`, `BestResponse`, `Participates`,
  `agentUtility` and `profit`. Every quantity is rewritten by `hc`, `hR`, `hp`.

## Notes and risks

- **Main cost.** Proof-carrying `twoPoint` arguments make `if … then twoPoint … else …` awkward.
  Defining `F''` with `dite` on `S.expReward a ≤ x j` is cleanest. Alternatively parametrize
  `twoPoint` by `q ∈ [0, 1]` and prove the mean separately.
- **Not needed:** A1, A2 and the full `3 ≤ card O` (only `2 ≤ card O`, for `x oₘ > 0`).
- **Ties.** The argument uses `Selected`/`payoff_eq` only through `payoff_le_of_payment_shift`,
  so ties are handled uniformly.
- Difficulty: hard (long but elementary; mostly bookkeeping).
