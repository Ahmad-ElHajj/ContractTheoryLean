/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Theorem4

/-!
# Port of DRT Theorem 4

Source: DRT Thm 4 (PORTING #31, group G1).
Blueprint: `blueprint/curved/PortTheorem4.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem4_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem4_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortTheorem4

/-! ### Witness S₄ (PORTING's S, with middle reward `7` and `c₁ = 1/2`)

Outcomes `x = (0, 7, 16)`; action `0` is `(15/16)δ₀ + (1/16)δ₁₆` with cost `0`, action `1` is `δ₇`
with cost `1/2`. So `R = (1, 7)` and `W = (1, 13/2)`. At `λ = ln 2`,
`Φ(ln 2) = (65535/16, 127)/ln 2`: action `1` has the larger revenue but the smaller transfer, so it
is never a curved best response at `λ = ln 2`, and `curvedImpl = {0}`. -/

private theorem exp_log_two_mul (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

/-- Witness S₄: `x = (0, 7, 16)`; action `0` is `(15/16)δ₀ + (1/16)δ₁₆` (cost `0`), action `1` is
`δ₇` (cost `1/2`). -/
noncomputable def S4 : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then
      mix (15 / 16) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)
    else StdSimplex.single 1
  cost := ![0, 1 / 2]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 7, 16]

theorem S4_reward : S4.reward = ![0, 7, 16] := rfl
theorem S4_cost : S4.cost = ![0, 1 / 2] := rfl

theorem pay_S4 (w : Fin 3 → ℝ) :
    S4.payment w 0 = 15 / 16 * w 0 + 1 / 16 * w 2 ∧ S4.payment w 1 = w 1 := by
  refine ⟨?_, by simp [Model.payment, S4, expectedUtility_single]⟩
  simp only [Model.payment, S4, ite_true, expectedUtility_mix, expectedUtility_single]
  norm_num

theorem expReward_S4 (a : Fin 2) : expReward S4 a = ![1, 7] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_S4 _).1, S4_reward]; norm_num
  · simp only [expReward]; rw [(pay_S4 _).2, S4_reward]; simp

theorem welfare_S4_one : welfare S4 1 = 13 / 2 := by
  rw [welfare, expReward_S4, S4_cost]; norm_num

theorem S4_setting : IsSetting S4 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [S4_reward]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [expReward_S4]
  · intro a b hab
    rw [expReward_S4, expReward_S4] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num [S4_cost]
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> norm_num [expReward_S4, S4_cost]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [expReward_S4, S4_cost] at h1; norm_num at h1
      · rfl
  · exact ⟨0, by simp [S4_cost]⟩

theorem expTransfer_S4 :
    expTransfer S4 (Real.log 2) 0 = 65535 / 16 / Real.log 2 ∧
      expTransfer S4 (Real.log 2) 1 = 127 / Real.log 2 := by
  have hL0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e0 : Real.exp (Real.log 2 * 0) = 1 := by simp
  have e7 : Real.exp (Real.log 2 * 7) = 128 := by
    have := exp_log_two_mul 7; norm_num at this; exact this
  have e16 : Real.exp (Real.log 2 * 16) = 65536 := by
    have := exp_log_two_mul 16; norm_num at this; exact this
  constructor
  · rw [expTransfer, (pay_S4 _).1]
    simp only [curvedTransform, hL0, ite_false, S4_reward, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [e0, e16]; field_simp; norm_num
  · rw [expTransfer, (pay_S4 _).2]
    simp only [curvedTransform, hL0, ite_false, S4_reward, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [e7]; norm_num

/-- At `λ = ln 2`, action `1` is never a best response to a curved contract (`α ≥ 0`). -/
theorem not_bestResponse_S4 {α : ℝ} (hα : 0 ≤ α) :
    ¬ S4.BestResponse (curvedWage S4 α (Real.log 2)) 1 := by
  intro h
  have h0 := h 0
  rw [agentUtility_curvedWage, agentUtility_curvedWage, expTransfer_S4.1, expTransfer_S4.2,
    S4_cost] at h0
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : 127 / Real.log 2 ≤ 65535 / 16 / Real.log 2 :=
    div_le_div_of_nonneg_right (by norm_num) hL.le
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  nlinarith [mul_le_mul_of_nonneg_left hle hα]

/-- At `λ = ln 2` every curved contract implements action `0` (or nothing), so its payoff is at
most `R_0 = 1`. -/
theorem CURat_S4_le : CURat S4 (Real.log 2) ≤ 1 := by
  refine (isLUB_CURat S4 (Real.log 2)).2 ?_
  rintro _ ⟨α, hα, rfl⟩
  refine payoff_le_of_forall_implements zero_le_one fun a ha => ?_
  fin_cases a
  · rw [profit_curvedWage, expReward_S4]
    have := expTransfer_nonneg S4 S4_setting.1 (Real.log 2) 0
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    nlinarith [mul_nonneg hα this]
  · exact absurd ha.1.1 (not_bestResponse_S4 hα)

/-- The zero curved contract implements action `0`, with payoff `1`. -/
theorem payoff_S4_zero : payoff S4 (curvedWage S4 0 (Real.log 2)) = 1 := by
  have h : Implements S4 (curvedWage S4 0 (Real.log 2)) 0 := by
    refine implements_of_strict_of_zero_cost (z := 0)
      (limitedLiability_curvedWage S4 _ le_rfl S4_setting.1) (by simp [S4_cost]) ?_
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp [agentUtility_curvedWage, S4_cost]
  rw [payoff_curvedWage_of_implements h, expReward_S4]; simp

theorem CURat_S4_nonneg : 0 ≤ CURat S4 (Real.log 2) := by
  have := (isLUB_CURat S4 (Real.log 2)).1 ⟨0, le_rfl, rfl⟩
  rw [payoff_S4_zero] at this
  linarith

end PortTheorem4

-- EXPECTED FALSE: PORTING §4 instance S with `H = 16`, at `λ = ln 2`: `K = 2`, and
-- `W_1 = 7 > 4 = 2K · CURat`.
/-- **Port of DRT Thm 4 (fixed λ).** (PORTING #31(a).) If every expected reward lies in `[1, H)`,
then for every curvature `λ`: `R_a − c_a ≤ 2K · CURat λ` for every action, `OPT ≤ 2K · CURat λ`,
and `K ≤ ⌈log₂ H⌉`. The bucket count `K` (`rewardBuckets`) is of expected rewards, a revenue
role: it keeps `R`. -/
def port_theorem4_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ H : ℝ, (∀ a, expReward M a ∈ Set.Ico 1 H) → ∀ lam : ℝ,
      (∀ a, welfare M a ≤ 2 * rewardBuckets M * CURat M lam) ∧
        OPT M ≤ 2 * rewardBuckets M * CURat M lam ∧ rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊

theorem port_theorem4_a_verdict : ¬ port_theorem4_a := by
  -- Witness S₄ with `H = 8` at `λ = ln 2`: the claim's own `K ≤ ⌈log₂ 8⌉₊ = 3` and `CURat ≤ 1`
  -- give `13/2 = W_1 ≤ 2K · CURat ≤ 6`.
  intro h
  have hR : ∀ a, expReward PortTheorem4.S4 a ∈ Set.Ico 1 8 := by
    intro a; fin_cases a <;> norm_num [PortTheorem4.expReward_S4]
  obtain ⟨hW, -, hK⟩ := h PortTheorem4.S4 PortTheorem4.S4_setting 8 hR (Real.log 2)
  have hlog : ⌈Real.logb 2 8⌉₊ = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlog] at hK
  have hK3 : (rewardBuckets PortTheorem4.S4 : ℝ) ≤ 3 := by exact_mod_cast hK
  have hC := PortTheorem4.CURat_S4_le
  have hC0 := PortTheorem4.CURat_S4_nonneg
  have h1 := hW 1
  rw [PortTheorem4.welfare_S4_one] at h1
  have hK0 : (0 : ℝ) ≤ rewardBuckets PortTheorem4.S4 := Nat.cast_nonneg _
  nlinarith [mul_le_mul hK3 hC hC0 (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Port of DRT Thm 4 (sup over λ).** (PORTING #31(b).) If every expected reward lies in
`[1, H)`, then `R_a − c_a ≤ 2K · CUR` for every action, `OPT ≤ 2K · CUR`, and `K ≤ ⌈log₂ H⌉`. -/
def port_theorem4_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ H : ℝ, (∀ a, expReward M a ∈ Set.Ico 1 H) →
      (∀ a, welfare M a ≤ 2 * rewardBuckets M * CUR M) ∧
        OPT M ≤ 2 * rewardBuckets M * CUR M ∧ rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊

theorem port_theorem4_b_verdict : port_theorem4_b := by
  intro A O _ _ M hM H hR
  obtain ⟨hW, hO, hK⟩ := theorem4 M hM hR
  have h := ALG_le_CUR M
  have hK0 : (0 : ℝ) ≤ 2 * rewardBuckets M := by positivity
  exact ⟨fun a => (hW a).trans (mul_le_mul_of_nonneg_left h hK0),
    hO.trans (mul_le_mul_of_nonneg_left h hK0), hK⟩

end CurvedContracts
