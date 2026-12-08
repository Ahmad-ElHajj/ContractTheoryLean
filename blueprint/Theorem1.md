# Blueprint: DRT Theorem 1 (robust optimality of linear contracts)

Lean target: `theorem1` in `LinearContractTheory/Theorem1.lean`.
Paper: DRT §4 (Lemma 3 with Claims 1–4, Observations 4–5, Corollary 5, proof of Theorem 1),
Appendix E, and Corollary 4 (§3).

This is a working plan, not a frozen proof. Its purpose is to list the steps and to find the
preliminaries still missing from `Definition.lean`.

## Statement

```lean
theorem theorem1 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α : ℝ}
    (hα : S.IsOptimalLinear α) (t : O → ℝ) (ht : Model.LimitedLiability t) :
    S.worstCase t ≤ S.worstCase (S.linearContract α)
```

## Paper proof (DRT)

1. **Lemma 3.** For every limited-liability `t` there are compatible distributions `F` and an
   affine contract `t'_j = α₀ + α₁ x_j` with `α₀, α₁ ≥ 0` such that
   `payoff_F(t) ≤ payoff_F(t')`.
2. An affine contract's payoff depends only on `(R, c)`, so it is the same for every compatible `F`.
3. **Observation 5 and Corollary 5.** The linear contract `α₁` does at least as well as the affine
   contract `(α₀, α₁)`.
4. An optimal linear contract does at least as well as `α₁`. Its payoff is also independent of the
   compatible `F` (Corollary 4), so its worst case equals its payoff under any compatible `F`.

## Proposed Lean route

### Step 0. Facts already proved in `Definition.lean`

- `payoff_eq`, `exists_implements`, `profit_linearWage`, `agentUtility_linearWage`.
- `AmbiguousSetting.isGLB_worstCase`: `worstCase` is a genuine infimum. Its lower bound is
  `neg_sum_abs_le_payoff`.
- `AmbiguousSetting.linearWage_toModel`: `linearContract` is atlas `linearWage`.

### Step 1. Final assembly

For limited-liability `t`:

```
worstCase t ≤ payoff_F t                       -- isGLB_worstCase.1 at F (Lemma 3's F)
            ≤ payoff_F (affine α₀ α₁)           -- Lemma 3
            ≤ payoff_F (linear α₁)              -- Observation 5
            ≤ payoff_F (linear α)               -- hα (α₁ ≥ 0)
            = payoff_G (linear α)  for all compatible G   -- Corollary 4
```

Then `≤ worstCase (linear α)` follows from `isGLB_worstCase.2` (the lower-bound property of the
infimum).

### Step 2. Corollary 4: linear payoffs depend only on `(R, c)`

`T1.payoff_linear_eq` states that for compatible `F` and `G`:

```
payoff (S.toModel F) (S.linearContract α) = payoff (S.toModel G) (S.linearContract α)
```

- By `agentUtility_linearWage` and `profit_linearWage`, every quantity entering `Implements` is
  `α R_a − c_a` or `(1 − α) R_a`.
- Under compatibility, `expReward (S.toModel F) a = S.expReward a`.
- So `Implements (S.toModel F) (lin α) a ↔ Implements (S.toModel G) (lin α) a`, and the profits
  agree. Unfold `Selected`, `BestResponse` and `Participates`.

DRT obtain this from the upper-envelope Lemma 2. The direct computation is shorter.

### Step 3. Affine contracts and Observation 5

- **Definition** (new preliminary): `affineContract α₀ α₁ : O → ℝ := fun j => α₀ + α₁ * x_j`.
- **Payments** (`T1.payment_affine`): `payment (affine α₀ α₁) a = α₀ + α₁ R_a`.
  - Proof: `M.payment_const` together with linearity of `expectedUtility`. Atlas has
    `payment_linearWage` and `payment_const`, but no additivity lemma yet.
- **Corollary 4 for affine contracts** (`T1.payoff_affine_eq`): the affine payoff is the same
  for all compatible `F`. Same proof as Step 2.
- **Observation 5** (`T1.payoff_affine_le_linear`): `0 ≤ α₀ → payoff (affine α₀ α₁) ≤ payoff (linear α₁)`.
  - Shifting all payments by the constant `α₀` leaves best responses and their order by profit
    unchanged. So the same actions are `Selected`, and each profit drops by `α₀`.
  - IR for the linear contract follows from A3 (`participates_of_zero_cost`, using that
    `linearWage` has limited liability for `α₁ ≥ 0` and `x ≥ 0`).

### Step 4. Payment-shift comparison (general helper for Claims 3–4)

`T1.payoff_le_of_shift`. Let `s, t` be limited-liability contracts in one model, with A3. Suppose
`s` implements `a`, `Δ_k := pay_t(k) − pay_s(k)`, `Δ_k ≤ Δ_a` for all `k`, and `0 ≤ Δ_a`.
Then `payoff t ≤ payoff s`.

Proof:
- Let `b` be implemented by `t`.
- Since `u_t(b) ≥ u_t(a)` and `Δ_b ≤ Δ_a`, we get `u_s(b) ≥ u_s(a)`. So `b` is a best response
  under `s` and `Δ_b = Δ_a`.
- Then `profit_t(b) = profit_s(b) − Δ_a ≤ profit_s(a) − Δ_a ≤ profit_s(a)`.

Atlas `revealed_payment_difference` has the same flavour.

This lemma replaces DRT's informal "contract t will also incentivize action a_{i*}" arguments in
both Claim 3 (`Δ_{i*} ≥ 0`, others `0`) and Claim 4 (`Δ_{i*} = 0`, others `≤ 0`).

### Step 5. Lemma 3

**Setting up the extreme outcomes.**
- Let `o₁` be the outcome with reward `0` (A4). Since rewards are nonnegative, it is the minimum.
- Let `o_m` be an outcome with maximal reward. It has `x_m > 0` because rewards are injective and
  there are at least 3 outcomes.
- From the existence of a compatible `F`, `0 ≤ R_a ≤ x_m` for every `a`: an expectation lies
  between the minimum and maximum values.

**Two-point distributions** (new preliminary). For outcomes `o ≠ o'` with `x_o ≤ R ≤ x_o'`, build a
`StdSimplex` on `{o, o'}` with mean `R`.
- Mathlib already has `StdSimplex.duple o o' hs ht h` (weights `s, t ≥ 0`, `s + t = 1`) and
  `StdSimplex.single`.
- Needed lemma: `expectedUtility f (duple o o' …) = s f(o) + t f(o')`.

**Observation 4** (`T1.payment_twoPoint`). Over a two-point distribution with mean `R`, the expected
payment equals `l(R)`, where `l` is the line through `(x_o, t_o)` and `(x_o', t_o')`. This is pure
algebra once the previous lemma is available.

**Case split.** Let `l₁` be the line through `(x₁, t₁)` and `(x_m, t_m)`, with intercept `α₀ = t₁ ≥ 0`
(because `x₁ = 0`).
- **Claim 1 (`t₁ > t_m`).**
  - Take `F = F'`, supported on `{o₁, o_m}`. Payments decrease in `R_a`.
  - The implemented action `i*` has `R_{i*} ≤ R_z` for a zero-cost `z`: being a best response
    forces `pay(i*) ≥ pay(z)`.
  - Then `payoff_t ≤ R_{i*} ≤ R_z ≤ payoff(linear 0)`, and `linear 0 = affine 0 0`.
- **Otherwise `t₁ ≤ t_m`,** so `α₁ ≥ 0`. Split on the sign of `t_j − l₁(x_j)` over the outcomes `j`.
  Choosing the sign this way avoids DRT's collinearity argument (Claim 2).
  - **All `t_j = l₁(x_j)`:** `t` is the affine contract itself. Take any compatible `F`.
  - **Some `t_j > l₁(x_j)` (Claim 3):**
    - Let `i*` be the action that `affine α₀ α₁` implements. Under any compatible `F`, this action
      depends only on `(R, c)`; choose it with `exists_implements`.
    - Take `F_{i*} = F''` (two-point on `{o₁, o_j}` or `{o_j, o_m}`) and `F_k = F'` for `k ≠ i*`.
    - Then `Δ_k = 0` for `k ≠ i*` and `Δ_{i*} ≥ 0`, because the chords `l₂` and `l₃` lie above
      `l₁` on their intervals.
    - Apply `payoff_le_of_shift` with `s = affine`.
  - **Some `t_j < l₁(x_j)` (Claim 4):**
    - Take `F_{i*} = F'` and `F_k = F''` for `k ≠ i*`.
    - Then `Δ_{i*} = 0` and `Δ_k ≤ 0`.
    - Apply `payoff_le_of_shift`.
- The "chord above or below" facts compare two lines at one point. They follow from `nlinarith`
  or `linarith` after clearing denominators, using `x₁ < x_j < x_m`.

## Missing preliminaries to add to `Definition.lean`

1. `affineContract` and `payment_affine` (linearity of `payment` in the contract; atlas lacks
   `payment_add`/`payment_smul`).
2. Corollary 4 for linear and affine contracts: implementation and payoff depend only on `(R, c)`
   (`implements_linear_iff_of_compatible`, `payoff_linear_eq`).
3. The payment-shift comparison `payoff_le_of_shift`.
4. Two-point distributions: `expectedUtility` of `StdSimplex.duple` and `StdSimplex.single`; a
   constructor `twoPoint o o' R` with mean `R` when `x_o ≤ R ≤ x_o'`.
5. Extreme outcomes in an ambiguous setting: `o₁` with `x = 0` minimal, `o_m` maximal with
   `x_m > 0`, and `R_a ∈ [0, x_m]`.

## Notes and risks

- **Lemma 3 is the bulk of the work:** three cases, each with an explicit distribution.
- **Which assumptions are used:** A1–A2 do not seem to be needed (DRT say so as well). A3 is used
  for IR, and A4 for `α₀ = t₁ ≥ 0`. The theorem keeps A1–A2 to stay with the paper.
- **`IsOptimalLinear` quantifies over every compatible `F`.** Step 1 only uses it at Lemma 3's `F`.
