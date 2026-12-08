# Blueprint: main.tex Prop 10 (extreme curvatures)

Lean file: `CurvedContracts/Results/PropExtreme.lean`. Source: main.tex §3, Proposition 10. The
file also has the companion `prop_extreme_top_pos`, added in fix pass 2.

| Claim | Expected verdict | Source |
|---|---|---|
| `prop_extreme_top` | **false** | `-- SUSPECT`; auditors B, D, E round 1 (F3), Lean refutations exist |
| `prop_extreme_top_pos` | true | companion; B_round2, D_round2, E_round2 |
| `prop_extreme_bottom` | true | not flagged |
| `prop_extreme_ranking` | true | not flagged (B_round1 table) |
| `prop_extreme_positive` | true | not flagged; B_round1 found the restriction to `c_k < c_i` "needed and faithful" |

The sources agree. Note that `prop_extreme_bottom` has **no** degenerate counterexample. For a
reward-`0` action, `1 − |λ|Φ = M(λ) ≡ 1` and `p̲ e^{0} = 1`, so the equivalence holds.

Notation: `w_j = (M.law a).weights j`, `M(λ) = mgf M λ a = ∑_j w_j e^{λx_j}`,
`x̄ = topReward M a`, `p̄ = topProb M a`, `x̲ = bottomReward M a`, `p̲ = bottomProb M a`. For
`λ ≠ 0`, `Φ = (M − 1)/λ` (`expTransfer_eq_mgf`). Support API: PropPhi.md §D
(`tendsto_mgf_mul_exp_topReward`, `tendsto_mgf_mul_exp_bottomReward`, `topProb_pos`,
`mgf_le_exp_topReward`, …).

---

## `prop_extreme_top` (expected **false**)

```lean
def prop_extreme_top : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    IsEquivalent atTop (fun l => expTransfer M l a)
      (fun l => topProb M a * Real.exp (l * topReward M a) / l)
```

**Refutation.** Witness: `unitModel : Model Unit Unit` with law `StdSimplex.single ()`, cost `0`
and reward `0`.
- `IsSetting`:
  - rewards `0 ≥ 0`;
  - A1: `expReward` is injective on `Unit`, and its cost condition holds vacuously, since
    `R a < R a'` is impossible;
  - A2: the welfare maximizer `()` is unique;
  - A3: `cost () = 0`.
- Values: `Φ ≡ 0` (`φ_λ(0) = 0`), `x̄ = 0` (the support is `{()}` and its reward is `0`),
  `p̄ = 1`.
- So the claim reads `0 ~ (fun l => 1 * e^0 / l) = 1/l` at `atTop`. Then
  `isEquivalent_zero_iff_eventually_zero` applied to the `symm` gives `1/l = 0` eventually,
  which is false for `l > 0`.

The failing statement is the asymptotic equivalence itself: main.tex needs `x̄ > 0`. Existing
machine-checked refutation: `AuditB.not_prop_extreme_top` (`blueprint/curved/audit/lean/B_Refute1.lean`,
lines 13–66, with `unitModel`, `unitModel_setting`, `unit_expTransfer`, `unit_topReward`,
`unit_topProb`). Also `AuditE.not_prop_extreme_top` (`E_Scratch2.lean`, line 70) and
`not_prop_extreme_top` (`D_Refute.lean`, line 86). To port, replace the Showcase import; the
Prelims import is already there (`payment_eq_of_law_eq_single`). Difficulty: easy.

## `prop_extreme_top_pos`

```lean
def prop_extreme_top_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < topReward M a →
      IsEquivalent atTop (fun l => expTransfer M l a)
        (fun l => topProb M a * Real.exp (l * topReward M a) / l)
```
**True.** Use `Asymptotics.isEquivalent_of_tendsto_one`; in this Mathlib its only hypothesis is
`Tendsto (u / v) l (𝓝 1)`. For `λ > 0`:

`Φ(λ) / (p̄ e^{λx̄}/λ) = (M(λ) − 1)/(p̄ e^{λx̄}) = (M(λ)e^{−λx̄} − e^{−λx̄}) / p̄`.

- `M(λ) e^{−λx̄} → p̄` (`tendsto_mgf_mul_exp_topReward`).
- `e^{−λx̄} → 0` (`Real.tendsto_exp_neg_atTop_nhds_zero` ∘ `tendsto_id.atTop_mul_const hx̄`;
  this is where `x̄ > 0` is used).
- So the ratio tends to `(p̄ − 0)/p̄ = 1` (`p̄ > 0`).

Lean: `Tendsto.congr'` on `eventually_gt_atTop 0`. The pointwise identity uses
`Pi.div_apply`, `expTransfer_eq_mgf`, `field_simp`, `← Real.exp_add`. Difficulty: medium
(about 40 lines including the support API; the API is shared).

## `prop_extreme_bottom`

```lean
def prop_extreme_bottom : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    IsEquivalent atBot (fun l => 1 - |l| * expTransfer M l a)
      (fun l => bottomProb M a * Real.exp (-(|l| * bottomReward M a)))
```
**True.** For `λ < 0`: `|λ| = −λ`, so `1 − |λ|Φ = 1 + (M − 1) = M(λ)`, and
`p̲ e^{−|λ|x̲} = p̲ e^{λx̲}`. Then `isEquivalent_of_tendsto_one`, with
`M(λ)/(p̲ e^{λx̲}) = M(λ)e^{−λx̲}/p̲ → p̲/p̲ = 1` (`tendsto_mgf_mul_exp_bottomReward`, `p̲ > 0`).
This works for every action, including `x̲ = 0`. Difficulty: medium-easy given the API.

## `prop_extreme_ranking`

```lean
def prop_extreme_ranking : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a b : A,
    ((topReward M b < topReward M a ∨
        (topReward M b = topReward M a ∧ topProb M b < topProb M a)) →
      ∀ᶠ l in atTop, expTransfer M l b < expTransfer M l a) ∧
    ((bottomReward M b < bottomReward M a ∨
        (bottomReward M b = bottomReward M a ∧ bottomProb M a < bottomProb M b)) →
      ∀ᶠ l in atBot, expTransfer M l b < expTransfer M l a)
```
**True.**

**Top.** For `λ > 0`, `Φ_b < Φ_a ⟺ M_b < M_a ⟺ M_b e^{−λx̄_a} < M_a e^{−λx̄_a}`
(`div_lt_div_iff_of_pos_right`, `mul_lt_mul_of_pos_right`). The right side tends to
`p̄_a > 0`. The left side:
- if `x̄_b < x̄_a`: `M_b e^{−λx̄_a} = (M_b e^{−λx̄_b})·e^{−λ(x̄_a − x̄_b)} → p̄_b · 0 = 0`;
- if `x̄_b = x̄_a`: `→ p̄_b < p̄_a`.

Conclude with `Filter.Tendsto.eventually_lt` and `eventually_gt_atTop 0`. No `x̄ > 0`
assumption is needed. If `x̄_a = 0`, every reward of `a` and `b` is `0`, so `p̄_a = p̄_b = 1`, and
neither hypothesis holds; the uniform argument covers this anyway.

**Bottom.** For `λ < 0`, `Φ_b < Φ_a ⟺ (M_b − 1)/λ < (M_a − 1)/λ ⟺ M_a < M_b`
(`div_lt_div_right_of_neg`) `⟺ M_a e^{−λx̲_b} < M_b e^{−λx̲_b}`. The right side tends to
`p̲_b > 0`. The left side:
- if `x̲_b < x̲_a`: `M_a e^{−λx̲_b} = (M_a e^{−λx̲_a})·e^{λ(x̲_a − x̲_b)} → p̲_a · 0 = 0`
  as `λ → −∞`;
- if `x̲_b = x̲_a`: `→ p̲_a < p̲_b`.

Difficulty: medium (about 80 lines; four limit computations, all from the two `tendsto_mgf_…`
lemmas).

## `prop_extreme_positive`

```lean
def prop_extreme_positive : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → (∀ j, 0 < M.reward j) →
    (∀ a : A, Tendsto (fun l => |l| * expTransfer M l a) atBot (𝓝 1)) ∧
    ∀ i k : A, M.cost k < M.cost i → ∀ C : ℝ, ∀ᶠ l in atBot, ∀ α : ℝ, 0 ≤ α →
      α * expTransfer M l k - M.cost k ≤ α * expTransfer M l i - M.cost i →
        C ≤ α ∧ C ≤ α * expTransfer M l i
```
**True.**
1. For `λ < 0`, `|λ|Φ_a = 1 − M_a(λ)`. `M_a(λ) = ∑ w_j e^{λx_j} → 0`, since every `x_j > 0`
   (`tendsto_finsetSum` with `Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hx)`, or
   `M ≤ e^{λx̲}` with `x̲ > 0`). So the limit is `1`.
2. Let `δ = c_i − c_k > 0`. Fix `C`, and choose `η ∈ (0, 1/2]` with `δ/η ≥ C` and
   `δ(1−η)/η ≥ C`, e.g. `η = min (1/2) (δ/(2|C| + 2δ))`. Eventually (`atBot`) `λ ≤ −1`,
   `M_i(λ) ≤ η` and `M_k(λ) ≤ η` (by 1). On that event, for `λ < 0`:
   - `Φ_i − Φ_k = (M_k − M_i)/|λ| ≤ η/|λ|`, and `Φ_i = (1 − M_i)/|λ| ≥ (1 − η)/|λ| > 0`.
   - The constraint `α(Φ_i − Φ_k) ≥ δ > 0` with `α ≥ 0` forces `Φ_i − Φ_k > 0`. Then
     `α ≥ δ/(Φ_i − Φ_k) ≥ δ|λ|/η ≥ δ/η ≥ C` (using `|λ| ≥ 1`).
   - `αΦ_i ≥ (δ|λ|/η)·(1 − η)/|λ| = δ(1−η)/η ≥ C`.

   Use `Filter.Eventually.and`, `eventually_le_atBot`, and `(tendsto_order.1 _).2 η hη` for each
   `M`. The arithmetic is `div_le_iff₀`, `le_div_iff₀` and `nlinarith`.

Difficulty: medium (the explicit `η` bookkeeping is the main work).

## Dependencies

- Stage C claims: none as verdicts.
- Shared API: PropPhi.md §C (`expTransfer_eq_mgf`, `mgf_pos`) and §D (all of it), which is
  shared with RemCertaintyEquiv.
- Downstream: `E_round3_gap_proof.md` (step 2) and the curved Thm 31 / Cor two proofs use the
  limit `λ e^{−λx_ω} Φ_a(λ) → F_{a,ω}`, i.e. `tendsto_mgf_mul_exp_topReward` composed with
  `expTransfer_eq_mgf`. Making the §D lemmas public in `Prelims` serves those files too.
- Audit Lean: `B_Refute1.lean` (`unitModel`, `not_prop_extreme_top`).
- Stage B Prelims: `payment_eq_of_law_eq_single` (refutation).
- Mathlib: `Asymptotics.isEquivalent_of_tendsto_one`,
  `Asymptotics.isEquivalent_zero_iff_eventually_zero`, `Real.tendsto_exp_neg_atTop_nhds_zero`,
  `Real.tendsto_exp_atBot`, `Filter.Tendsto.atTop_mul_const`, `Filter.Tendsto.atBot_mul_const`,
  `tendsto_finsetSum`, `Filter.Tendsto.eventually_lt`, `Filter.Tendsto.congr'`, `tendsto_order`.

## Missing preliminaries

The support-extremes block of PropPhi.md §D:
- `exists_topReward`, `reward_le_topReward`, `topProb_pos`, `topProb_mul_exp_le_mgf`,
  `mgf_le_exp_topReward`;
- `tendsto_mgf_mul_exp_topReward`, `tendsto_mgf_mul_exp_bottomReward`;
- the bottom versions.

Optionally, `tendsto_mgf_atBot_of_pos (h : ∀ j, 0 < M.reward j) : Tendsto (fun l => mgf M l a) atBot (𝓝 0)`.

## Difficulty summary

`top` false, easy (port); `top_pos` medium; `bottom` medium-easy; `ranking` medium; `positive`
medium.
