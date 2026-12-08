/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Results.MlrpGap
public import LinearContractTheory.Results.Theorem7
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Port of DRT Theorem 7

Source: DRT Thm 7 (PORTING #30, group G1); with the variant `port_theorem7_a_ge3` (fix pass 2, not
in DRT).
Blueprint: `blueprint/curved/PortTheorem7.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem7_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem7_a_ge3`: **false** (by `mlrp_gap_upper`) (companion/variant table; auditors'
  analysis); see the `-- EXPECTED FALSE` comment.
* `port_theorem7_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: at `n = 2` (PORTING §4, CT), as `port_theorem3_a` (needs `cor_two_value`), and
-- at every `n ≥ 2` by `mlrp_gap_upper` (auditor E, round 2; see `port_theorem7_a_ge3`).
/-- **Port of DRT Thm 7 (sup over λ).** (PORTING #30(a); orchestrator decision 7.) For every `n`
and `ε > 0` there is an MLRP setting with `n` actions and `3` outcomes where curved contracts lose
a factor of at least `n − ε`, and all `n` actions are implemented by curved contracts with
`α ∈ [0, 1]` (`N_cur = n`, the port of DRT's `N = n`). -/
def port_theorem7_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ NcurvedAny M = n

theorem port_theorem7_a_verdict : ¬ port_theorem7_a := by
  intro h
  obtain ⟨M, hM, hpos, hle, -⟩ := h 3 (by norm_num) (1 / 2) (by norm_num)
  have hb := mlrp_gap_upper_verdict M hM (by norm_num)
  norm_num at hle hb
  linarith

-- EXPECTED FALSE: by `mlrp_gap_upper` (auditor E, round 2): on every MLRP setting with
-- `n ≥ 2` actions, `OPT ≤ (n − 1)·CUR`, so `(n − ε)·CUR ≤ OPT` fails for `ε < 1` (take `n = 3`,
-- `ε = 1/2`). The implication "bound ⇒ ¬ this claim" is kernel-checked in auditor E's scratch.
/-- **Variant of port `port_theorem7_a`; not in DRT.** As `port_theorem7_a`, but only for
`n ≥ 3` actions. The original is refuted at `n = 2` (auditors C and E, round 1: main.tex Cor 28's
`CUR = OPT` on two-action MLRP settings). For `n ≥ 3` it is expected false too, by
`mlrp_gap_upper` (auditor E, round 2). -/
def port_theorem7_a_ge3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ NcurvedAny M = n

theorem port_theorem7_a_ge3_verdict : ¬ port_theorem7_a_ge3 := by
  intro h
  obtain ⟨M, hM, hpos, hle, -⟩ := h 3 (by norm_num) (1 / 2) (by norm_num)
  have hb := mlrp_gap_upper_verdict M hM (by norm_num)
  norm_num at hle hb
  linarith

namespace PortTheorem7

/-! ### `port_theorem7_b`: DRT's App. F.2 instance at a small scale

Rescaling a model by `σ > 0` (`scaledModel`) turns the curved contract `(α, λ)` into `σ` times the
contract `α ψ_σ`, with effective rewards `ψ_σ(j) = φ_λ(σ x_j)/σ → x_j` as `σ → 0⁺`. On
`Theorem7.model`, for small `σ`: every action stays strictly implemented by some share in
`[0, 1]` (`eventually_implements_effReward`, `exists_strict_linear_model`), and every contract
`α ψ_σ` earns at most `1 + 2η + ε₁` (`eventually_payoff_effReward_model_le`). Self-contained: no
general scaling API is assumed. -/

open Theorem3 Theorem7

/-! ### `φ_λ` at small scales (private copies of facts from `DefinitionTests` and `MlrpGap`) -/

private theorem curvedTransform_strictMono (lam : ℝ) : StrictMono (curvedTransform lam) := by
  intro y y' hyy'
  rcases lt_trichotomy lam 0 with h | h | h
  · simp only [curvedTransform, h.ne, ↓reduceIte]
    rw [div_lt_div_right_of_neg h]
    have : Real.exp (lam * y') < Real.exp (lam * y) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left hyy' h)
    linarith
  · subst h; simpa [curvedTransform] using hyy'
  · simp only [curvedTransform, h.ne', ↓reduceIte]
    rw [div_lt_div_iff_of_pos_right h]
    have : Real.exp (lam * y) < Real.exp (lam * y') :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hyy' h)
    linarith

private theorem curvedTransform_nonneg {lam y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  have h0 : curvedTransform lam 0 = 0 := by by_cases h : lam = 0 <;> simp [curvedTransform, h]
  simpa [h0] using (curvedTransform_strictMono lam).monotone hy

/-- Scaling: `φ_λ(k x) = k φ_{kλ}(x)`. -/
private theorem curvedTransform_mul_left (lam : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    curvedTransform lam (k * x) = k * curvedTransform (k * lam) x := by
  by_cases h : lam = 0
  · subst h; simp [curvedTransform]
  · have hkl : k * lam ≠ 0 := mul_ne_zero hk h
    simp only [curvedTransform, h, hkl, ↓reduceIte]
    rw [show lam * (k * x) = k * lam * x by ring]
    field_simp

/-- `λ ↦ φ_λ(y)` is continuous at `λ = 0`. -/
private theorem tendsto_curvedTransform_zero (y : ℝ) :
    Tendsto (fun l => curvedTransform l y) (𝓝 0) (𝓝 y) := by
  have hd : HasDerivAt (fun l : ℝ => Real.exp (l * y)) y 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const y).exp
    simpa using this
  have hs := hd.tendsto_slope_zero
  have h1 : Tendsto (fun l => curvedTransform l y) (𝓝[≠] 0) (𝓝 y) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl' : l ≠ 0 := hl
    simp only [curvedTransform, hl', ↓reduceIte, zero_add, zero_mul, Real.exp_zero, smul_eq_mul]
    field_simp
  have h0 : curvedTransform 0 y = y := by simp [curvedTransform]
  rw [← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
  refine ⟨h1, ?_⟩
  rw [tendsto_pure_left]
  intro s hs'
  rw [h0]
  exact mem_of_mem_nhds hs'

/-- The effective reward `φ_λ(σ y)/σ` tends to `y` as the scale `σ → 0⁺`. -/
theorem tendsto_curvedTransform_mul_div (lam y : ℝ) :
    Tendsto (fun σ => curvedTransform lam (σ * y) / σ) (𝓝[>] 0) (𝓝 y) := by
  have h1 : Tendsto (fun σ : ℝ => σ * lam) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun σ : ℝ => σ * lam) (𝓝 0) (𝓝 (0 * lam)) := tendsto_id.mul_const lam
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ((tendsto_curvedTransform_zero y).comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : σ ≠ 0 := ne_of_gt hσ
  simp only [Function.comp_apply]
  rw [curvedTransform_mul_left lam hσ' y]
  field_simp

/-! ### Rescaling a model: `scaledModel M σ = (σ c, F, σ x)` -/

section Scaling

variable {A O : Type*} [Fintype O] (M : Model A O) {σ : ℝ} (hσ : 0 < σ)

theorem payment_scaledModel (t : O → ℝ) (a : A) :
    (scaledModel M σ hσ.le).payment t a = M.payment t a := rfl

theorem expReward_scaledModel' (a : A) :
    expReward (scaledModel M σ hσ.le) a = σ * expReward M a :=
  payment_smul M σ M.reward a

theorem agentUtility_scaledModel (t : O → ℝ) (a : A) :
    (scaledModel M σ hσ.le).agentUtility (σ • t) a = σ * M.agentUtility t a := by
  rw [Model.agentUtility, Model.agentUtility, payment_scaledModel M hσ, payment_smul]
  change σ * M.payment t a - σ * M.cost a = _
  ring

theorem profit_scaledModel (t : O → ℝ) (a : A) :
    (scaledModel M σ hσ.le).profit (σ • t) a = σ * M.profit t a := by
  rw [Model.profit, Model.profit, payment_scaledModel M hσ, payment_scaledModel M hσ,
    payment_smul]
  change M.payment (σ • M.reward) a - _ = _
  rw [payment_smul]
  ring

theorem implements_scaledModel_iff (t : O → ℝ) (a : A) :
    Implements (scaledModel M σ hσ.le) (σ • t) a ↔ Implements M t a := by
  simp only [Implements, Model.Selected, Model.BestResponse, Model.Participates,
    agentUtility_scaledModel M hσ, profit_scaledModel M hσ, mul_le_mul_iff_of_pos_left hσ,
    mul_nonneg_iff_of_pos_left hσ]

theorem payoff_scaledModel [Finite A] (hz : HasZeroCostAction M.cost) {t : O → ℝ}
    (ht : Model.LimitedLiability t) :
    payoff (scaledModel M σ hσ.le) (σ • t) = σ * payoff M t := by
  obtain ⟨a, ha⟩ := exists_implements hz ht
  rw [payoff_eq ha, payoff_eq ((implements_scaledModel_iff M hσ t a).2 ha),
    profit_scaledModel M hσ]

theorem mul_OPT_le_OPT_scaledModel [Fintype A] (hz : HasZeroCostAction M.cost) :
    σ * OPT M ≤ OPT (scaledModel M σ hσ.le) := by
  have : OPT M ≤ OPT (scaledModel M σ hσ.le) / σ := by
    refine isLUB_OPT.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [le_div_iff₀ hσ, mul_comm, ← payoff_scaledModel M hσ hz ht]
    exact payoff_le_OPT fun o => mul_nonneg hσ.le (ht o)
  rwa [le_div_iff₀ hσ, mul_comm] at this

theorem isMLRPSetting_scaledModel [LinearOrder O] {M : Model A O} (hM : IsMLRPSetting M) :
    IsMLRPSetting (scaledModel M σ hσ.le) := by
  obtain ⟨⟨⟨hr, ⟨hinj, hmono⟩, ⟨a, ha, huniq⟩, ⟨z, hz⟩⟩, hmon, hreach⟩, hstrict, hmlrp⟩ := hM
  have hR : ∀ b, expReward (scaledModel M σ hσ.le) b = σ * expReward M b :=
    expReward_scaledModel' M hσ
  have hc : ∀ b, (scaledModel M σ hσ.le).cost b = σ * M.cost b := fun _ => rfl
  refine ⟨⟨⟨fun j => mul_nonneg hσ.le (hr j), ⟨fun b b' h => hinj ?_, fun b b' h => ?_⟩,
    ⟨a, fun a' => ?_, fun b hb => huniq b fun a' => ?_⟩, ⟨z, ?_⟩⟩,
    fun j j' h => mul_le_mul_of_nonneg_left (hmon h) hσ.le, hreach⟩,
    fun j j' h => mul_lt_mul_of_pos_left (hstrict h) hσ, fun b b' h => hmlrp b b' ?_⟩
  · rw [hR, hR] at h
    exact mul_left_cancel₀ hσ.ne' h
  · rw [hR, hR] at h
    rw [hc, hc]
    exact mul_lt_mul_of_pos_left (hmono b b' ((mul_lt_mul_iff_of_pos_left hσ).1 h)) hσ
  · rw [hR, hR, hc, hc, ← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (ha a') hσ.le
  · have := hb a'
    rw [hR, hR, hc, hc, ← mul_sub, ← mul_sub] at this
    exact (mul_le_mul_iff_of_pos_left hσ).1 this
  · rw [hc, hz, mul_zero]
  · rw [hc, hc] at h
    exact (mul_lt_mul_iff_of_pos_left hσ).1 h

end Scaling

/-! ### Effective rewards `ψ_σ(j) = φ_λ(σ x_j)/σ` -/

section Effective

variable {A O : Type*} [Fintype O] (M : Model A O)

/-- `ψ_σ(j) = φ_λ(σ x_j)/σ`: on `scaledModel M σ`, the curved contract `(α, λ)` is `σ` times the
contract `α ψ_σ` on `M` (`curvedWage_scaledModel`), and `ψ_σ → x` as `σ → 0⁺`. -/
noncomputable def effReward (lam σ : ℝ) (j : O) : ℝ := curvedTransform lam (σ * M.reward j) / σ

omit [Fintype O] in
theorem curvedWage_scaledModel {σ : ℝ} (hσ : 0 < σ) (α lam : ℝ) :
    curvedWage (scaledModel M σ hσ.le) α lam = σ • (α • effReward M lam σ) := by
  funext j
  simp only [curvedWage, Pi.smul_apply, smul_eq_mul, effReward]
  change α * curvedTransform lam (σ * M.reward j) = _
  field_simp

omit [Fintype O] in
theorem effReward_nonneg (hr : ∀ j, 0 ≤ M.reward j) {σ : ℝ} (hσ : 0 < σ) (lam : ℝ) (j : O) :
    0 ≤ effReward M lam σ j :=
  div_nonneg (curvedTransform_nonneg (mul_nonneg hσ.le (hr j))) hσ.le

theorem tendsto_payment_effReward (lam : ℝ) (a : A) :
    Tendsto (fun σ => M.payment (effReward M lam σ) a) (𝓝[>] 0) (𝓝 (expReward M a)) := by
  simp only [Model.payment, expectedUtility, expReward]
  exact tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (tendsto_curvedTransform_mul_div lam (M.reward j))

/-- **Persistence of strict implementation.** If the linear contract `α` makes `a` the unique best
response, then for every curvature `λ` and all small scales `σ`, the contract `α ψ_σ` implements
`a`. -/
theorem eventually_implements_effReward [Fintype A] {M : Model A O}
    (hz : HasZeroCostAction M.cost) (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {a : A} (h : ∀ b, b ≠ a → α * expReward M b - M.cost b < α * expReward M a - M.cost a) :
    ∀ᶠ σ in 𝓝[>] 0, Implements M (α • effReward M lam σ) a := by
  have hU : ∀ σ b, M.agentUtility (α • effReward M lam σ) b =
      α * M.payment (effReward M lam σ) b - M.cost b := fun σ b => by
    rw [Model.agentUtility, payment_smul]
  have h1 : ∀ᶠ σ in 𝓝[>] 0, ∀ b, b ≠ a → α * M.payment (effReward M lam σ) b - M.cost b <
      α * M.payment (effReward M lam σ) a - M.cost a := by
    rw [eventually_all]
    intro b
    by_cases hb : b = a
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have ht : Tendsto (fun σ => (α * M.payment (effReward M lam σ) a - M.cost a) -
          (α * M.payment (effReward M lam σ) b - M.cost b)) (𝓝[>] 0)
          (𝓝 ((α * expReward M a - M.cost a) - (α * expReward M b - M.cost b))) :=
        (((tendsto_payment_effReward M lam a).const_mul α).sub_const _).sub
          (((tendsto_payment_effReward M lam b).const_mul α).sub_const _)
      filter_upwards [ht.eventually (lt_mem_nhds (sub_pos.2 (h b hb)))] with σ hσ _
      linarith
  filter_upwards [h1, self_mem_nhdsWithin] with σ hσ hσ0
  have hσ0' : 0 < σ := hσ0
  have hLL : Model.LimitedLiability (α • effReward M lam σ) := fun j =>
    mul_nonneg hα (effReward_nonneg M hr hσ0' lam j)
  have hstrict : M.StrictlyImplements (α • effReward M lam σ) a := fun b hb => by
    rw [hU, hU]
    exact hσ b hb
  obtain ⟨z, hz⟩ := hz
  exact ⟨M.selected_of_strict hstrict,
    M.participates_of_zero_cost hLL hz (M.selected_of_strict hstrict).1⟩

end Effective

/-! ### DRT's App. F.2 instance (`Theorem7.model`) under small-scale curved contracts -/

section Model7

variable {k : ℕ} {δ η : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1)

private theorem curvedTransform_zero_right' (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

theorem effReward_model_zero (lam σ : ℝ) : effReward (model k hδ hη) lam σ 0 = 0 := by
  simp [effReward, model, curvedTransform_zero_right']

theorem payment_model_of_ne {t : Fin 3 → ℝ} (ht0 : t 0 = 0) {b : Fin (k + 1)}
    (hb : (b : ℕ) ≠ k) : (model k hδ hη).payment t b = δ ^ (k - b) * t 1 := by
  rw [payment_model]
  simp [weights, hb, ht0]

theorem payment_model_last {t : Fin 3 → ℝ} (ht0 : t 0 = 0) :
    (model k hδ hη).payment t (Fin.last k) = (1 - η) * t 1 + η * t 2 := by
  rw [payment_model]
  simp [weights, ht0]

/-- Each action `i` is the unique best response to the linear contract `1 − δ^i + δ^k/8 ∈ [0, 1]`
(DRT's share `1 − δ^i` makes `i` tie with `i − 1`; the extra `δ^k/8` breaks the tie). -/
theorem exists_strict_linear_model (hδ2 : δ ≤ 1 / 2) (hη4 : η ≤ 1 / 4) (i : Fin (k + 1)) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ b, b ≠ i →
      α * expReward (model k hδ hη) b - (model k hδ hη).cost b <
        α * expReward (model k hδ hη) i - (model k hδ hη).cost i := by
  set G := model k hδ hη
  set α := 1 - δ ^ (i : ℕ)
  set τ := δ ^ k / 8 with hτdef
  have hδk : 0 < δ ^ k := pow_pos hδ.1 k
  have hτ : 0 < τ := by positivity
  have hik : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
  have hpi : δ ^ k ≤ δ ^ (i : ℕ) := pow_le_pow_of_le_one hδ.1.le hδ.2.le hik
  have hpi1 : δ ^ (i : ℕ) ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith [pow_nonneg hδ.1.le (i : ℕ)]
  refine ⟨α + τ, ⟨by linarith, by linarith⟩, fun b hb => ?_⟩
  have hU : ∀ m : Fin (k + 1), (α + τ) * expReward G m - G.cost m =
      (α * δ⁻¹ ^ (m : ℕ) - ladderCost δ 0 m) + α * (if (m : ℕ) = k then η else 0) +
        τ * expReward G m := fun m => by
    rw [expReward_model, cost_model]
    ring
  rw [hU, hU]
  have hR0 : ∀ m : Fin (k + 1), 0 ≤ expReward G m := fun m => by
    rw [expReward_model]
    have := extra_nonneg (k := k) hη.1.le (m : ℕ)
    have := pow_nonneg (inv_nonneg.mpr hδ.1.le) (m : ℕ)
    linarith
  have hei : 0 ≤ α * (if (i : ℕ) = k then η else 0) :=
    mul_nonneg hα0 (extra_nonneg (k := k) hη.1.le _)
  rcases lt_or_gt_of_ne hb with h | h
  · have h1 := ladder_util_le hδ.1 hδ.2 0 (show (b : ℕ) ≤ i from h.le)
    have hbk : (b : ℕ) ≠ k := by
      have : (b : ℕ) < i := h
      omega
    have h2 : α * (if (b : ℕ) = k then η else 0) = 0 := by simp [hbk]
    have h4 : τ * expReward G b < τ * expReward G i :=
      mul_lt_mul_of_pos_left (strictMono_expReward_model hδ hη h) hτ
    linarith
  · have h1 := ladder_util_add_gap_le hδ.1 hδ.2 0 (show (i : ℕ) < b from h)
    have hgap := half_le_gap hδ.1 hδ2
    have h2 : α * (if (b : ℕ) = k then η else 0) ≤ η := by
      have := extra_le (k := k) hη.1.le (b : ℕ)
      have := extra_nonneg (k := k) hη.1.le (b : ℕ)
      nlinarith
    have h4 : τ * expReward G b < 1 / 4 := by
      rw [expReward_model]
      have hbk : (b : ℕ) ≤ k := Nat.lt_succ_iff.mp b.isLt
      have hx : δ⁻¹ ^ (b : ℕ) ≤ δ⁻¹ ^ k :=
        pow_le_pow_right₀ ((one_le_inv₀ hδ.1).mpr hδ.2.le) hbk
      have he := extra_le (k := k) hη.1.le (b : ℕ)
      have hX : δ ^ k * δ⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδ.1.ne', one_pow]
      have hδk1 : δ ^ k ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
      have : τ * (δ⁻¹ ^ (b : ℕ) + if (b : ℕ) = k then η else 0) ≤ τ * (δ⁻¹ ^ k + η) :=
        mul_le_mul_of_nonneg_left (by linarith) hτ.le
      have : τ * (δ⁻¹ ^ k + η) = 1 / 8 + δ ^ k * η / 8 := by
        rw [hτdef, mul_add, show δ ^ k / 8 * δ⁻¹ ^ k = δ ^ k * δ⁻¹ ^ k / 8 by ring, hX]
        ring
      nlinarith [hη.1]
    have h5 : 0 ≤ τ * expReward G i := mul_nonneg hτ.le (hR0 i)
    linarith

/-- **Small-scale bound.** For every `ε₁ > 0`, eventually as `σ → 0⁺`, every contract `α ψ_σ`
(`α ≥ 0`) earns at most `1 + 2η + ε₁` on the App. F.2 instance. Below the top action this is the
ladder bound (the curved contract is linear on the non-top actions, which put no mass on the top
outcome); at the top action it is IC against the predecessor, in the limit `σ → 0`. -/
theorem eventually_payoff_effReward_model_le (hk : 1 ≤ k) (hδ2 : δ ≤ 1 / 2) (lam : ℝ)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∀ᶠ σ in 𝓝[>] 0, ∀ α : ℝ, 0 ≤ α →
      payoff (model k hδ hη) (α • effReward (model k hδ hη) lam σ) ≤ 1 + 2 * η + ε₁ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set G := model (m + 1) hδ hη with hG
  set B := 1 + 2 * η + ε₁ with hB
  set X := δ⁻¹ ^ (m + 1) with hX
  have hη0 := hη.1
  have hX1 : 1 < X := one_lt_inv_pow hδ.1 hδ.2 (Nat.succ_ne_zero m)
  have hxpre : δ⁻¹ ^ m = δ * X := inv_pow_eq_mul_inv_pow_succ hδ.1.ne' m
  set top : Fin (m + 2) := Fin.last (m + 1) with htop
  set pre : Fin (m + 2) := ⟨m, by omega⟩ with hpre
  have hRtop : expReward G top = X + η := by
    rw [expReward_model]
    simp [htop, hX]
  have hRpre : expReward G pre = δ * X := by
    rw [expReward_model]
    simp [hpre, hxpre]
  set D := ladderCost δ 0 (m + 1) - ladderCost δ 0 m with hDdef
  have hD : D = (1 - δ) * (X - 1) := ladderCost_succ_sub hδ.1.ne' 0 m
  have hgap : 0 < (X + η) - δ * X := by nlinarith [hδ.2]
  have halg : (X + η) * ((X + η) - δ * X) - (X + η) * D ≤ (1 + 2 * η) * ((X + η) - δ * X) := by
    rw [hD]
    have : 0 ≤ η * (δ + (1 - 2 * δ) * X + η) := by
      have : 0 ≤ (1 - 2 * δ) * X := mul_nonneg (by linarith) (by linarith)
      have := hδ.1
      positivity
    nlinarith
  have hP := tendsto_payment_effReward G lam top
  have hQ := tendsto_payment_effReward G lam pre
  rw [hRtop] at hP
  rw [hRpre] at hQ
  have hE1 : ∀ᶠ σ in 𝓝[>] 0,
      0 < G.payment (effReward G lam σ) top - G.payment (effReward G lam σ) pre :=
    (hP.sub hQ).eventually (lt_mem_nhds hgap)
  have hE2 : ∀ᶠ σ in 𝓝[>] 0,
      (X + η) * (G.payment (effReward G lam σ) top - G.payment (effReward G lam σ) pre) -
        G.payment (effReward G lam σ) top * D <
      B * (G.payment (effReward G lam σ) top - G.payment (effReward G lam σ) pre) := by
    have ht := ((hP.sub hQ).const_mul B).sub (((hP.sub hQ).const_mul (X + η)).sub (hP.mul_const D))
    have hpos : 0 < B * ((X + η) - δ * X) - ((X + η) * ((X + η) - δ * X) - (X + η) * D) := by
      have : 0 < ε₁ * ((X + η) - δ * X) := mul_pos hε₁ hgap
      rw [hB]
      nlinarith
    filter_upwards [ht.eventually (lt_mem_nhds hpos)] with σ hσ
    linarith
  filter_upwards [hE1, hE2, self_mem_nhdsWithin] with σ h1 h2 hσ0
  have hσ0' : 0 < σ := hσ0
  intro α hα
  have hψ0 : ∀ j, 0 ≤ effReward G lam σ j :=
    effReward_nonneg G (reward_nonneg_model hδ hη) hσ0' lam
  have hLL : Model.LimitedLiability (α • effReward G lam σ) := fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hα (hψ0 j)
  have hz : HasZeroCostAction G.cost := ⟨0, ladderCost_zero 0⟩
  obtain ⟨a, ha⟩ := exists_implements hz hLL
  rw [payoff_eq ha]
  have hprof : G.profit (α • effReward G lam σ) a =
      expReward G a - α * G.payment (effReward G lam σ) a := by
    rw [Model.profit, payment_smul]
    rfl
  have hU : ∀ b, G.agentUtility (α • effReward G lam σ) b =
      α * G.payment (effReward G lam σ) b - G.cost b := fun b => by
    rw [Model.agentUtility, payment_smul]
  have hpay0 : ∀ b, 0 ≤ G.payment (effReward G lam σ) b := fun b => G.payment_nonneg hψ0 b
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  rw [hprof]
  obtain ⟨a, ha'⟩ := a
  rcases a with _ | j
  · -- the bottom action
    have h0 : (0 : ℕ) ≠ m + 1 := by omega
    have : expReward G ⟨0, ha'⟩ = 1 := by
      rw [expReward_model]
      simp
    rw [this]
    nlinarith [mul_nonneg hα (hpay0 ⟨0, ha'⟩)]
  · by_cases hj : j = m
    · -- the top action: IC against its predecessor
      subst hj
      have hta : (⟨j + 1, ha'⟩ : Fin (j + 2)) = top := rfl
      rw [hta] at ha ⊢
      have hbr := ha.1.1 pre
      rw [hU, hU, cost_model, cost_model] at hbr
      have hIC : D ≤
          α * (G.payment (effReward G lam σ) top - G.payment (effReward G lam σ) pre) := by
        rw [hDdef]
        simp only [htop, hpre, Fin.val_last] at hbr
        linarith
      have h3 : G.payment (effReward G lam σ) top * D ≤ G.payment (effReward G lam σ) top *
          (α * (G.payment (effReward G lam σ) top - G.payment (effReward G lam σ) pre)) :=
        mul_le_mul_of_nonneg_left hIC (hpay0 top)
      have h4 : (X + η - B) * (G.payment (effReward G lam σ) top -
          G.payment (effReward G lam σ) pre) < (α * G.payment (effReward G lam σ) top) *
            (G.payment (effReward G lam σ) top - G.payment (effReward G lam σ) pre) := by
        nlinarith
      have h5 := lt_of_mul_lt_mul_right h4 h1.le
      rw [hRtop]
      linarith
    · -- a ladder action below the top: the curved contract is linear there
      have hjm : j + 1 < m + 1 := by omega
      have hbr := ha.1.1 ⟨j, by omega⟩
      rw [hU, hU, cost_model, cost_model] at hbr
      have hψ1 : effReward G lam σ 0 = 0 := effReward_model_zero hδ hη lam σ
      have hpowb : ∀ b : ℕ, b ≤ m + 1 → δ ^ (m + 1 - b) = δ ^ (m + 1) * δ⁻¹ ^ b := fun b hb => by
        have h1 := pow_sub_mul_inv_pow (m + 1) hδ.1.ne' hb
        have h2 : δ ^ (m + 1) * δ⁻¹ ^ (m + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hδ.1.ne', one_pow]
        calc δ ^ (m + 1 - b) = δ ^ (m + 1 - b) * (δ ^ (m + 1) * δ⁻¹ ^ (m + 1)) := by
              rw [h2, mul_one]
          _ = δ ^ (m + 1) * (δ ^ (m + 1 - b) * δ⁻¹ ^ (m + 1)) := by ring
          _ = _ := by rw [h1]
      set β := α * effReward G lam σ 1 * δ ^ (m + 1) with hβ
      have hpayb : ∀ b : Fin (m + 2), (b : ℕ) ≠ m + 1 →
          α * G.payment (effReward G lam σ) b = β * δ⁻¹ ^ (b : ℕ) := fun b hb => by
        rw [payment_model_of_ne hδ hη hψ1 hb, hpowb b (Nat.lt_succ_iff.mp b.isLt), hβ]
        ring
      rw [hpayb ⟨j, by omega⟩ (by simp; omega), hpayb ⟨j + 1, ha'⟩ (by simp; omega)] at hbr
      simp only at hbr
      have hsb := ladder_share_bound hδ.1 hδ.2 (s := 0) hbr
      rw [hpayb ⟨j + 1, ha'⟩ (by simp; omega), expReward_model]
      have : ((⟨j + 1, ha'⟩ : Fin (m + 2)) : ℕ) ≠ m + 1 := by simp; omega
      simp only [this, ↓reduceIte, add_zero]
      linarith

end Model7

/-- `port_theorem7_b`, proved: for `n = 1` Stage B's `oneModel`; for `n = k + 1 ≥ 2` DRT's App. F.2
instance (`Theorem7.model`, with `ε/2` parameters) rescaled by a small `σ > 0`. -/
theorem port_theorem7_b_proof (lam : ℝ) (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧
        Ncurved M lam = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- One action.
    set M := oneModel
    have hr : ∀ j, 0 ≤ M.reward j := isMLRPSetting_oneModel.1.1.1
    have hbdd : BddAbove {payoff M (curvedWage M α lam) | (α : ℝ) (_ : 0 ≤ α)} :=
      ⟨∑ a, |welfare M a|, by rintro _ ⟨α, -, rfl⟩; exact payoff_le _⟩
    have hLLc : ∀ α : ℝ, 0 ≤ α → Model.LimitedLiability (curvedWage M α lam) := fun α hα j =>
      mul_nonneg hα (curvedTransform_nonneg (hr j))
    have hzero : curvedWage M 0 lam = 0 := by funext j; simp [curvedWage]
    have hc0 : M.cost 0 = 0 := rfl
    have hbr0 : M.BestResponse (curvedWage M 0 lam) 0 := fun j => by rw [Subsingleton.elim j 0]
    have himp0 : Implements M (curvedWage M 0 lam) 0 :=
      ⟨M.selected_of_strict (fun j hj => absurd (Subsingleton.elim j 0) hj),
        M.participates_of_zero_cost (hLLc 0 le_rfl) hc0 hbr0⟩
    have hpay0 : payoff M (curvedWage M 0 lam) = 1 := by
      rw [payoff_eq himp0, Model.profit, hzero, payment_zero, sub_zero]
      exact expReward_oneModel 0
    have hlow : 1 ≤ CURat M lam := hpay0 ▸ le_csSup hbdd ⟨0, le_rfl, rfl⟩
    have hup : CURat M lam ≤ OPT M := csSup_le ⟨_, 0, le_rfl, rfl⟩ (by
      rintro _ ⟨α, hα, rfl⟩
      exact payoff_le_OPT (hLLc α hα))
    refine ⟨M, isMLRPSetting_oneModel, by linarith, ?_, ?_⟩
    · push_cast
      nlinarith
    · have : curvedImpl M lam = Set.univ := Set.eq_univ_of_forall fun i => by
        rw [Subsingleton.elim i 0]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, himp0⟩
      rw [Ncurved, this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · -- `n = k + 1 ≥ 2`: DRT's parameters for `ε/2`.
    set δ : ℝ := min (1 / 2) (ε / (4 * (k + 1))) with hδdef
    set η : ℝ := min (1 / 4) (ε / (8 * (k + 1))) with hηdef
    set ε₁ : ℝ := ε / (4 * (k + 1)) with hε₁def
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη4 : η ≤ 1 / 4 := min_le_left _ _
    have hε₁ : 0 < ε₁ := by positivity
    have hδε : δ * (k + 1) ≤ ε / 4 :=
      calc δ * (k + 1) ≤ ε / (4 * (k + 1)) * (k + 1) := by gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp
    have hηε : η * (k + 1) ≤ ε / 8 :=
      calc η * (k + 1) ≤ ε / (8 * (k + 1)) * (k + 1) := by gcongr; exact min_le_right _ _
        _ = ε / 8 := by field_simp
    have hε₁ε : ε₁ * (k + 1) = ε / 4 := by rw [hε₁def]; field_simp
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0, by linarith⟩
    have hη : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη0, by linarith⟩
    set G := model k hδ hη with hG
    have hGM : IsMLRPSetting G := isMLRPSetting_model hδ hη hk
    have hr : ∀ j, 0 ≤ G.reward j := hGM.1.1.1
    have hz : HasZeroCostAction G.cost := ⟨0, ladderCost_zero 0⟩
    choose α' hα' hstrict using exists_strict_linear_model hδ hη hδ2 hη4
    have hev : ∀ᶠ σ in 𝓝[>] 0, (∀ i, Implements G (α' i • effReward G lam σ) i) ∧
        (∀ α : ℝ, 0 ≤ α → payoff G (α • effReward G lam σ) ≤ 1 + 2 * η + ε₁) ∧ 0 < σ := by
      have h1 : ∀ᶠ σ in 𝓝[>] 0, ∀ i, Implements G (α' i • effReward G lam σ) i :=
        eventually_all.2 fun i => eventually_implements_effReward hz hr lam (hα' i).1 (hstrict i)
      filter_upwards [h1, eventually_payoff_effReward_model_le hδ hη hk hδ2 lam hε₁,
        self_mem_nhdsWithin] with σ h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨σ, hall, hpay, hσ⟩ := hev.exists
    set M := scaledModel G σ hσ.le with hM
    have hcw : ∀ α, curvedWage M α lam = σ • (α • effReward G lam σ) := fun α =>
      curvedWage_scaledModel G hσ α lam
    have hLLψ : ∀ α : ℝ, 0 ≤ α → Model.LimitedLiability (α • effReward G lam σ) := fun α hα j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hα (effReward_nonneg G hr hσ lam j)
    have hpayM : ∀ α : ℝ, 0 ≤ α →
        payoff M (curvedWage M α lam) = σ * payoff G (α • effReward G lam σ) := fun α hα => by
      rw [hcw]
      exact payoff_scaledModel G hσ hz (hLLψ α hα)
    have hbdd : BddAbove {payoff M (curvedWage M α lam) | (α : ℝ) (_ : 0 ≤ α)} :=
      ⟨∑ a, |welfare M a|, by rintro _ ⟨α, -, rfl⟩; exact payoff_le _⟩
    have hup : CURat M lam ≤ σ * (1 + 2 * η + ε₁) := by
      refine csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨α, hα, rfl⟩
      rw [hpayM α hα]
      exact mul_le_mul_of_nonneg_left (hpay α hα) hσ.le
    have hlow : σ ≤ CURat M lam := by
      have h1 : payoff M (curvedWage M 0 lam) ≤ CURat M lam := le_csSup hbdd ⟨0, le_rfl, rfl⟩
      rw [hpayM 0 le_rfl, zero_smul] at h1
      have hbr : G.BestResponse 0 0 := fun j => by
        simp only [Model.agentUtility, payment_zero, zero_sub, neg_le_neg_iff]
        rw [cost_model, cost_model]
        exact (ladderCost_strictMono hδ.1 hδ.2 0).monotone (Nat.zero_le _)
      have h2 : G.profit 0 0 ≤ payoff G 0 := profit_le_payoff hz (fun _ => le_rfl) hbr
      have h3 : G.profit 0 0 = 1 := by
        rw [Model.profit, payment_zero, sub_zero]
        change expReward G 0 = 1
        rw [expReward_model]
        have : ¬ ((0 : Fin (k + 1)) : ℕ) = k := by simp; omega
        simp only [this, ↓reduceIte, add_zero]
        simp
      have : σ * 1 ≤ σ * payoff G 0 := mul_le_mul_of_nonneg_left (h3 ▸ h2) hσ.le
      linarith
    have hOPT : σ * (1 + k * (1 - δ) + η) ≤ OPT M :=
      (mul_le_mul_of_nonneg_left (welfare_top_le_OPT hδ hη) hσ.le).trans
        (mul_OPT_le_OPT_scaledModel G hσ hz)
    have hN : Ncurved M lam = k + 1 := by
      have : curvedImpl M lam = Set.univ := Set.eq_univ_of_forall fun i =>
        ⟨α' i, hα' i, by rw [hcw]; exact (implements_scaledModel_iff G hσ _ i).2 (hall i)⟩
      rw [Ncurved, this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨M, isMLRPSetting_scaledModel hσ hGM, by linarith, ?_, hN⟩
    push_cast
    have hk' : (0 : ℝ) ≤ k := k.cast_nonneg
    have hOPT0 : 0 ≤ σ * (1 + k * (1 - δ) + η) := by
      have : 0 ≤ (k : ℝ) * (1 - δ) := mul_nonneg hk' (by linarith)
      positivity
    rcases le_or_gt ((k : ℝ) + 1 - ε) 0 with h | h
    · have : ((k : ℝ) + 1 - ε) * CURat M lam ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (by linarith)
      linarith
    · have e1 : ((k : ℝ) + 1 - ε) * CURat M lam ≤ ((k : ℝ) + 1 - ε) * (σ * (1 + 2 * η + ε₁)) :=
        mul_le_mul_of_nonneg_left hup h.le
      have e2 : ((k : ℝ) + 1 - ε) * (1 + 2 * η + ε₁) ≤ 1 + k * (1 - δ) + η := by
        have : ((k : ℝ) + 1 - ε) * (2 * η + ε₁) ≤ (k + 1) * (2 * η + ε₁) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith
      have e3 : ((k : ℝ) + 1 - ε) * (σ * (1 + 2 * η + ε₁)) ≤ σ * (1 + k * (1 - δ) + η) := by
        calc ((k : ℝ) + 1 - ε) * (σ * (1 + 2 * η + ε₁))
            = σ * (((k : ℝ) + 1 - ε) * (1 + 2 * η + ε₁)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e2 hσ.le
      linarith

end PortTheorem7

/-- **Port of DRT Thm 7 (fixed λ).** (PORTING #30(b).) For every curvature `λ`, `n` and `ε > 0`
there is an MLRP setting with `n` actions and `3` outcomes where curved contracts of curvature `λ`
lose a factor of at least `n − ε`, and all `n` actions are in `curvedImpl M λ` (`N_λ = n`).

Note (auditor C, round 1): as for `port_theorem3_b`, with `∀ λ ∃ M` this follows from DRT Thm 7
by rescaling (effective curvature `k λ → 0`), so it carries little information beyond DRT; the
order `∃ M ∀ λ` would essentially coincide with the sup port `port_theorem7_a`. -/
def port_theorem7_b : Prop :=
  ∀ lam : ℝ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ Ncurved M lam = n

theorem port_theorem7_b_verdict : port_theorem7_b := by
  intro lam n hn ε hε
  exact PortTheorem7.port_theorem7_b_proof lam n hn ε hε

end CurvedContracts
