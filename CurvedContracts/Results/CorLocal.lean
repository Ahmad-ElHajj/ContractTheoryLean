/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Theorem3
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Results.PropElasticity

/-!
# main.tex Cor 25: linear contracts are generically not locally optimal (§6)

Source: main.tex §6, Corollary 25; with the companion `cor_local_near_zero` (fix pass 2, not in
main.tex).
Blueprint: `blueprint/curved/CorLocal.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_local`: **suspect**, the `R_k = 0` part only: probably false (see the `-- SUSPECT` comment).
* `cor_local_near_zero`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace CorLocal

/-! ### Helpers for the refutation of `cor_local`

The witness of `blueprint/curved/CorLocal.md` (auditors B, D, E): rewards `x = (0, 1, 2)`;
action `0` (`k`) is `δ₀` with cost `0`, action `1` (`k'`) is `(4/5, 0, 1/5)` with cost `3/10`,
action `2` (`i`) is `δ₁` with cost `1/2`. So `R = (0, 2/5, 1)`. The optimal linear contract
`α = 1/2` implements `i` (`ALG = 1/2`) with the unique binding constraint against `k`, and
`R_k = 0`; but at `λ = log 3` the constraint against `k'` binds and `P_i(log 3) = 1 ≠ 1/2`. -/

/-- The law of `k'`: `(4/5, 0, 1/5)`. -/
noncomputable def gambleLaw : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![4/5, 0, 1/5] (fun j => by fin_cases j <;> norm_num)
    (by simp only [Fin.sum_univ_three]; norm_num)

/-- The witness model. -/
noncomputable def localModel : Model (Fin 3) (Fin 3) where
  law := ![StdSimplex.single 0, gambleLaw, StdSimplex.single 1]
  cost := ![0, 3/10, 1/2]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 1, 2]

theorem localModel_reward : localModel.reward = ![0, 1, 2] := rfl
theorem localModel_cost : localModel.cost = ![0, 3/10, 1/2] := rfl

theorem localModel_payment0 (t : Fin 3 → ℝ) : localModel.payment t 0 = t 0 :=
  payment_eq_of_law_eq_single rfl t

theorem localModel_payment1 (t : Fin 3 → ℝ) :
    localModel.payment t 1 = 4/5 * t 0 + 1/5 * t 2 := by
  change expectedUtility t gambleLaw = _
  rw [gambleLaw, expectedUtility_simplexOfFun, Fin.sum_univ_three]
  simp

theorem localModel_payment2 (t : Fin 3 → ℝ) : localModel.payment t 2 = t 1 :=
  payment_eq_of_law_eq_single rfl t

theorem fin_three_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

theorem localModel_expReward (a : Fin 3) : expReward localModel a = ![0, 2/5, 1] a := by
  rcases fin_three_cases a with rfl | rfl | rfl
  · rw [expReward, localModel_payment0, localModel_reward]; rfl
  · rw [expReward, localModel_payment1, localModel_reward]; norm_num
  · rw [expReward, localModel_payment2, localModel_reward]; rfl

theorem localModel_setting : IsSetting localModel := by
  refine ⟨fun j => by fin_cases j <;> norm_num [localModel_reward],
    ⟨fun a b h => ?_, fun a b h => ?_⟩, ⟨2, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩
  · simp only [localModel_expReward] at h
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h
  · simp only [localModel_expReward] at h
    revert h
    fin_cases a <;> fin_cases b <;> norm_num [localModel_cost]
  · simp only [localModel_expReward, localModel_cost]
    fin_cases a <;> norm_num
  · have := ha 2
    simp only [localModel_expReward, localModel_cost] at this
    fin_cases a <;> first | rfl | norm_num at this

/-- The linear contract `α = 1/2` implements `i` (agent utilities `(0, −1/10, 0)`; the
principal's tie-break picks `i`). -/
theorem implements_half : Implements localModel (linearWage localModel (1/2)) 2 := by
  rw [implements_linearWage_iff]
  simp only [localModel_expReward, localModel_cost]
  refine ⟨⟨fun b => ?_, fun b _ => ?_⟩, by norm_num⟩
  · fin_cases b <;> norm_num
  · fin_cases b <;> norm_num

theorem payoff_half : payoff localModel (linearWage localModel (1/2)) = 1/2 := by
  rw [payoff_linearWage_of_implements implements_half, localModel_expReward]
  norm_num

/-- `LIN = 1/2`. -/
theorem ALG_localModel : ALG localModel = 1/2 := by
  refine le_antisymm (Theorem3.ALG_le_of_forall_implements (by norm_num)
    fun α _ a ha => ?_) (payoff_half ▸ payoff_le_ALG (by norm_num))
  have hbr := (implements_linearWage_iff.1 ha).1.1 0
  simp only [localModel_expReward, localModel_cost] at hbr
  rw [localModel_expReward]
  fin_cases a <;> norm_num at hbr ⊢ <;> linarith

theorem expTransfer_zero (a : Fin 3) : expTransfer localModel 0 a = expReward localModel a := by
  simp [expTransfer, expReward, curvedTransform]

/-- At `λ = 0`, `i` has the unique binding constraint against `k`: at `α₀ = 1/2`, `k'` gives the
agent `−1/10 < 0`. -/
theorem uniqueBindingConstraint_zero : UniqueBindingConstraint localModel 0 2 0 := by
  simp only [UniqueBindingConstraint, indiffShareCurved, expTransfer_zero, localModel_expReward,
    localModel_cost]
  refine ⟨by norm_num, by norm_num, fun j hj2 hj0 => ?_⟩
  fin_cases j
  · exact absurd rfl hj0
  · norm_num
  · exact absurd rfl hj2

theorem curvedTransform_of_ne {lam : ℝ} (h : lam ≠ 0) (y : ℝ) :
    curvedTransform lam y = (Real.exp (lam * y) - 1) / lam := by
  simp [curvedTransform, h]

/-- `φ_{log b}(n) = (bⁿ − 1)/log b`. -/
theorem curvedTransform_log_natCast {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (n : ℕ) :
    curvedTransform (Real.log b) n = (b ^ n - 1) / Real.log b := by
  rw [curvedTransform_of_ne (Real.log_ne_zero_of_pos_of_ne_one hb hb1), mul_comm,
    Real.exp_nat_mul, Real.exp_log hb]

theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

/-- `Φ(log 3) = (0, 8/(5 log 3), 2/log 3)`. -/
theorem expTransfer_log3 :
    expTransfer localModel (Real.log 3) 0 = 0 ∧
      expTransfer localModel (Real.log 3) 1 = 8 / (5 * Real.log 3) ∧
      expTransfer localModel (Real.log 3) 2 = 2 / Real.log 3 := by
  have h0 := curvedTransform_log_natCast (b := 3) (by norm_num) (by norm_num) 0
  have h1 := curvedTransform_log_natCast (b := 3) (by norm_num) (by norm_num) 1
  have h2 := curvedTransform_log_natCast (b := 3) (by norm_num) (by norm_num) 2
  norm_num at h0 h1 h2
  have hL := log3_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [expTransfer, localModel_payment0, localModel_reward]
    simpa using h0
  · rw [expTransfer, localModel_payment1, localModel_reward]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [h0, h2]
    field_simp
    norm_num
  · rw [expTransfer, localModel_payment2, localModel_reward]
    simpa using h1

theorem payment_curvedWage {A O : Type*} [Fintype O] (M : Model A O) (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a := by
  simp only [Model.payment, expectedUtility, curvedWage, expTransfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem agentUtility_curvedWage {A O : Type*} [Fintype O] (M : Model A O) (α lam : ℝ) (a : A) :
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage]

/-- At `λ = log 3`, `i` is a best response to the curved contract `α = log 3/2` (agent utilities
`(0, 1/2, 1/2)`). -/
theorem bestResponse_log3 :
    localModel.BestResponse (curvedWage localModel (Real.log 3 / 2) (Real.log 3)) 2 := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_log3
  have hL := log3_pos.ne'
  intro j
  rw [agentUtility_curvedWage, agentUtility_curvedWage, h2]
  rcases fin_three_cases j with rfl | rfl | rfl
  · rw [h0, localModel_cost]
    field_simp
    norm_num
  · rw [h1, localModel_cost]
    field_simp
    norm_num
  · rw [h2]

theorem log3_mem_curvatureSet : Real.log 3 ∈ curvatureSet localModel 2 := by
  have hα : (0 : ℝ) ≤ Real.log 3 / 2 := (div_pos log3_pos (by norm_num)).le
  exact ⟨Real.log 3 / 2, hα, bestResponse_log3⟩

/-- `P_i(log 3) = 1`: every best-response share has `α ≥ log 3/2` (the constraint against `k'`),
and `α = log 3/2` pays `1`. -/
theorem minCurvedPayment_log3 : minCurvedPayment localModel (Real.log 3) 2 = 1 := by
  obtain ⟨-, h1, h2⟩ := expTransfer_log3
  have hL := log3_pos
  refine IsLeast.csInf_eq ⟨⟨Real.log 3 / 2, ⟨(div_pos hL (by norm_num)).le, bestResponse_log3⟩,
    ?_⟩, ?_⟩
  · rw [h2]; field_simp
  · rintro _ ⟨α, ⟨-, hbr⟩, rfl⟩
    have := hbr 1
    rw [agentUtility_curvedWage, agentUtility_curvedWage, h1, h2] at this
    simp only [localModel_cost] at this
    norm_num at this
    rw [h2]
    have e : α * (2 / Real.log 3) - α * (8 / (5 * Real.log 3)) = 2 / 5 * (α / Real.log 3) := by
      field_simp; ring
    have e2 : α * (2 / Real.log 3) = 2 * (α / Real.log 3) := by ring
    rw [e2]
    linarith

end CorLocal

-- SUSPECT (the `R_k = 0` part only): "`P_i = c_i − c_k` for every `λ`" fails away from `λ = 0`,
-- where another constraint can bind. Counterexample: `x = (0, 1, 2)`; `k = δ_0` (cost 0),
-- `k' = 0.8 δ_0 + 0.2 δ_2` (cost 0.3), `i = δ_1` (cost 0.5); A1–A3 hold, the optimal linear
-- contract `α = 0.5` implements `i` with the unique binding constraint against `k`, but for
-- `λ ∈ (log 2, log 4)`, `i ∈ Λ_i` and the constraint against `k'` gives
-- `P_i(λ) = 0.2/(1 − 0.2(e^λ + 1)) > 0.5` (e.g. `P_i(log 3) = 1`).
/-- **main.tex Cor 25 (linear contracts are generically not locally optimal).** Let the optimal
linear contract implement `i` with a unique binding constraint against `k`. If `R_k > 0`: when
`μ_{i,2}/R_i > μ_{k,2}/R_k` a slightly convex contract is strictly better (every small enough
`λ > 0` has `CURat M λ > LIN`); when `μ_{i,2}/R_i < μ_{k,2}/R_k` a slightly concave one is; and
`λ = 0` can be locally optimal only if `μ_{i,2}/R_i = μ_{k,2}/R_k`. If instead `R_k = 0`, then
`ρ_{ki} ≡ 0` and `P_i = c_i − c_k` for every `λ` (read: every `λ ∈ Λ_i`, where `P_i` is defined),
so curvature is irrelevant. -/
def cor_local : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, (∃ α : ℝ, 0 ≤ α ∧ Implements M (linearWage M α) i ∧
        payoff M (linearWage M α) = ALG M) →
      UniqueBindingConstraint M 0 i k →
      (0 < expReward M k →
        (moment M 2 k / expReward M k < moment M 2 i / expReward M i →
          ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam) ∧
        (moment M 2 i / expReward M i < moment M 2 k / expReward M k →
          ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam) ∧
        ((∀ᶠ lam in 𝓝 0, CURat M lam ≤ CURat M 0) →
          moment M 2 i / expReward M i = moment M 2 k / expReward M k)) ∧
      (expReward M k = 0 →
        (∀ lam : ℝ, transferRatio M lam k i = 0) ∧
          ∀ lam ∈ curvatureSet M i, minCurvedPayment M lam i = M.cost i - M.cost k)

theorem cor_local_verdict : ¬ cor_local := by
  -- Witness (auditors B, D, E): `x = (0, 1, 2)`, `k = δ₀` (cost `0`), `k' = (4/5, 0, 1/5)`
  -- (cost `3/10`), `i = δ₁` (cost `1/2`). The optimal linear contract `α = 1/2` implements `i`
  -- with the unique binding constraint against `k`, and `R_k = 0`; but `log 3 ∈ Λ_i` and
  -- `P_i(log 3) = 1 ≠ 1/2 = c_i − c_k`.
  intro h
  have h1 := (h CorLocal.localModel CorLocal.localModel_setting 2 0
    ⟨1/2, by norm_num, CorLocal.implements_half,
      by rw [CorLocal.payoff_half, CorLocal.ALG_localModel]⟩
    CorLocal.uniqueBindingConstraint_zero).2
    (by rw [CorLocal.localModel_expReward]; rfl)
  have h2 := h1.2 (Real.log 3) CorLocal.log3_mem_curvatureSet
  rw [CorLocal.minCurvedPayment_log3, CorLocal.localModel_cost] at h2
  norm_num at h2

namespace CorLocal

/-! ### Helpers for `cor_local_near_zero` -/

section NearZero

variable {A O : Type} [Fintype A] [Fintype O] {M : Model A O}

/-- A unique binding constraint persists near `λ₀` (a private copy of
`PropElasticity.uniqueBindingConstraint_eventually`). -/
private theorem ubc_eventually {lam₀ : ℝ} {i k : A} (h : UniqueBindingConstraint M lam₀ i k) :
    ∀ᶠ lam in 𝓝 lam₀, UniqueBindingConstraint M lam i k := by
  obtain ⟨hΦ, hc, hj⟩ := h
  have hcont : ∀ a, Continuous fun l => expTransfer M l a := fun a => continuous_expTransfer M a
  have hD : ContinuousAt (fun l => indiffShareCurved M l k i) lam₀ := by
    unfold indiffShareCurved
    exact continuousAt_const.div ((hcont i).sub (hcont k)).continuousAt (sub_ne_zero.2 hΦ.ne')
  have h1 : ∀ᶠ lam in 𝓝 lam₀, expTransfer M lam k < expTransfer M lam i :=
    (hcont k).continuousAt.eventually_lt (hcont i).continuousAt hΦ
  have h3 : ∀ᶠ lam in 𝓝 lam₀, ∀ j, j ≠ i → j ≠ k →
      indiffShareCurved M lam k i * expTransfer M lam j - M.cost j <
        indiffShareCurved M lam k i * expTransfer M lam i - M.cost i := by
    rw [Filter.eventually_all]
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h => absurd hji h
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun _ _ h => absurd hjk h
    have := ((hD.mul (hcont j).continuousAt).sub continuousAt_const).eventually_lt
      ((hD.mul (hcont i).continuousAt).sub continuousAt_const) (hj j hji hjk)
    exact this.mono fun _ h _ _ => h
  filter_upwards [h1, h3] with lam h1 h3
  exact ⟨h1, hc, h3⟩

end NearZero

/-- A positive derivative at `0` gives `f 0 < f t` for small `t > 0`. -/
private theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hd : 0 < d) : ∀ᶠ t in 𝓝[>] 0, f 0 < f t := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hd), self_mem_nhdsWithin]
    with t ht htpos
  simp only [zero_add, smul_eq_mul] at ht
  have htpos : 0 < t := htpos
  have := mul_pos htpos ht
  rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul] at this
  linarith

/-- A negative derivative at `0` gives `f 0 < f t` for small `t < 0`. -/
private theorem eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hd : d < 0) : ∀ᶠ t in 𝓝[<] 0, f 0 < f t := by
  filter_upwards [hf.tendsto_slope_zero_left.eventually (gt_mem_nhds hd), self_mem_nhdsWithin]
    with t ht htneg
  simp only [zero_add, smul_eq_mul] at ht
  have htneg : t < 0 := htneg
  have := mul_pos_of_neg_of_neg htneg ht
  rw [← mul_assoc, mul_inv_cancel₀ htneg.ne, one_mul] at this
  linarith

end CorLocal

/-- **Companion (repaired variant) of `cor_local`; not in main.tex.** As `cor_local`, with the
`R_k = 0` part made local: `λ ∈ Λ_i` and `P_i(λ) = c_i − c_k` for every `λ` in some
neighbourhood `|λ| < δ` of `0` (the unique binding constraint persists near `0`). The `R_k > 0`
first-order part and `ρ_{ki} ≡ 0` are kept as in the original. It excludes the counterexample of
auditors B, D and E (round 1, F6/F7): `x = (0, 1, 2)`, `k = δ_0` (cost 0),
`k' = 0.8 δ_0 + 0.2 δ_2` (cost 0.3), `i = δ_1` (cost 0.5), where `P_i(log 3) = 1 ≠ 1/2`: away from
`0` another constraint binds. -/
def cor_local_near_zero : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, (∃ α : ℝ, 0 ≤ α ∧ Implements M (linearWage M α) i ∧
        payoff M (linearWage M α) = ALG M) →
      UniqueBindingConstraint M 0 i k →
      (0 < expReward M k →
        (moment M 2 k / expReward M k < moment M 2 i / expReward M i →
          ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam) ∧
        (moment M 2 i / expReward M i < moment M 2 k / expReward M k →
          ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam) ∧
        ((∀ᶠ lam in 𝓝 0, CURat M lam ≤ CURat M 0) →
          moment M 2 i / expReward M i = moment M 2 k / expReward M k)) ∧
      (expReward M k = 0 →
        (∀ lam : ℝ, transferRatio M lam k i = 0) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, |lam| < δ →
            lam ∈ curvatureSet M i ∧ minCurvedPayment M lam i = M.cost i - M.cost k)

theorem cor_local_near_zero_verdict : cor_local_near_zero := by
  intro A O _ _ M hM i k ⟨α, hα, himp, hpay⟩ hubc
  have hr := hM.1
  -- `ALG ≤ U_i(0)`: the optimal linear contract is the curved contract `(α, 0)`.
  have hALG : ALG M ≤ curvedUtility M 0 i := by
    rw [← curvedWage_zero] at himp
    rw [← hpay, ← curvedWage_zero]
    exact (payoff_le_curvedUtility hr hα himp).2
  -- Near `0` the unique binding constraint persists, so `λ ∈ Λ_i` and `U_i(λ) ≤ CURat λ`.
  have hstep1 : ∀ᶠ lam in 𝓝 0, curvedUtility M lam i ≤ CURat M lam :=
    (CorLocal.ubc_eventually hubc).mono fun lam hl =>
      curvedUtility_le_CURat hM hl.minCurvedShare_eq.2.1
  have hΦ := hubc.1
  rw [expTransfer_zero, expTransfer_zero] at hΦ
  have hc := hubc.2.1
  refine ⟨fun hRk => ?_, fun hRk0 => ?_⟩
  · have hRi : 0 < expReward M i := hRk.trans hΦ
    have hd := prop_elasticity_zero_verdict M hM i k hubc hRk
    have hden : 0 < 2 * (expReward M i - expReward M k) ^ 2 :=
      mul_pos two_pos (pow_pos (sub_pos.2 hΦ) 2)
    have hA : moment M 2 k / expReward M k < moment M 2 i / expReward M i →
        ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam := by
      intro hlt
      rw [div_lt_div_iff₀ hRk hRi] at hlt
      have hdpos : 0 < (M.cost i - M.cost k) *
          (moment M 2 i * expReward M k - moment M 2 k * expReward M i) /
            (2 * (expReward M i - expReward M k) ^ 2) :=
        div_pos (mul_pos (by linarith) (by linarith)) hden
      filter_upwards [CorLocal.eventually_lt_of_hasDerivAt_pos hd hdpos,
        hstep1.filter_mono nhdsWithin_le_nhds] with lam h1 h2
      linarith
    have hB : moment M 2 i / expReward M i < moment M 2 k / expReward M k →
        ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam := by
      intro hlt
      rw [div_lt_div_iff₀ hRi hRk] at hlt
      have hdneg : (M.cost i - M.cost k) *
          (moment M 2 i * expReward M k - moment M 2 k * expReward M i) /
            (2 * (expReward M i - expReward M k) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hden
      filter_upwards [CorLocal.eventually_lt_of_hasDerivAt_neg hd hdneg,
        hstep1.filter_mono nhdsWithin_le_nhds] with lam h1 h2
      linarith
    refine ⟨hA, hB, fun hloc => ?_⟩
    rw [CURat_zero] at hloc
    rcases lt_trichotomy (moment M 2 i / expReward M i) (moment M 2 k / expReward M k) with
      h | h | h
    · exfalso
      obtain ⟨lam, h1, h2⟩ := ((hB h).and (hloc.filter_mono nhdsWithin_le_nhds)).exists
      linarith
    · exact h
    · exfalso
      obtain ⟨lam, h1, h2⟩ := ((hA h).and (hloc.filter_mono nhdsWithin_le_nhds)).exists
      linarith
  · have hΦk : ∀ lam, expTransfer M lam k = 0 := fun lam =>
      (expTransfer_eq_zero_iff M hr lam k).2 hRk0
    refine ⟨fun lam => by rw [transferRatio, hΦk, zero_div], ?_⟩
    have hev : ∀ᶠ lam in 𝓝 (0 : ℝ), lam ∈ curvatureSet M i ∧
        minCurvedPayment M lam i = M.cost i - M.cost k := by
      filter_upwards [CorLocal.ubc_eventually hubc] with lam hl
      obtain ⟨-, hmem, hs⟩ := hl.minCurvedShare_eq
      refine ⟨hmem, ?_⟩
      have hΦi : 0 < expTransfer M lam i := by have := hl.1; rwa [hΦk] at this
      rw [minCurvedPayment_eq M hr hmem, hs, indiffShareCurved, hΦk, sub_zero]
      field_simp
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ, hδ, fun lam hlam => hδ' (by rwa [Real.dist_eq, sub_zero])⟩

end CurvedContracts
