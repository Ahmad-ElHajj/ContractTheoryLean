/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Theorem5

/-!
# Port of DRT Theorem 5

Source: DRT Thm 5 (PORTING #33, group G1).
Blueprint: `blueprint/curved/PortTheorem5.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem5_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem5_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortTheorem5

/-! ### Witness S′ (PORTING §4; no zero-cost action)

Outcomes `x = (0, 12, 16)`; action `0` is `(7/8)δ₀ + (1/8)δ₁₆` with cost `1`, action `1` is `δ₁₂`
with cost `2`. So `R = (2, 12)`, `W = (1, 10)`, and every cost lies in `[1, 4)`. At `λ = ln 2`,
`Φ(ln 2) = (65535/8, 4095)/ln 2`: action `1` is never a curved best response, so every curved
contract of curvature `ln 2` earns at most `R_0 − c_0 = 1` (IR at action `0`). -/

private theorem exp_log_two_mul (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

/-- Witness S′: `x = (0, 12, 16)`; action `0` is `(7/8)δ₀ + (1/8)δ₁₆` (cost `1`), action `1` is
`δ₁₂` (cost `2`). -/
noncomputable def Sp : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then
      mix (7 / 8) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)
    else StdSimplex.single 1
  cost := ![1, 2]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 12, 16]

theorem Sp_reward : Sp.reward = ![0, 12, 16] := rfl
theorem Sp_cost : Sp.cost = ![1, 2] := rfl

theorem pay_Sp (w : Fin 3 → ℝ) :
    Sp.payment w 0 = 7 / 8 * w 0 + 1 / 8 * w 2 ∧ Sp.payment w 1 = w 1 := by
  refine ⟨?_, by simp [Model.payment, Sp, expectedUtility_single]⟩
  simp only [Model.payment, Sp, ite_true, expectedUtility_mix, expectedUtility_single]
  norm_num

theorem expReward_Sp (a : Fin 2) : expReward Sp a = ![2, 12] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_Sp _).1, Sp_reward]; norm_num
  · simp only [expReward]; rw [(pay_Sp _).2, Sp_reward]; simp

theorem welfare_Sp_one : welfare Sp 1 = 10 := by
  rw [welfare, expReward_Sp, Sp_cost]; norm_num

theorem Sp_costRange : IsCostRangeSetting Sp 4 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [Sp_reward]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [expReward_Sp]
  · intro a b hab
    rw [expReward_Sp, expReward_Sp] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num [Sp_cost]
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> norm_num [expReward_Sp, Sp_cost]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [expReward_Sp, Sp_cost] at h1; norm_num at h1
      · rfl
  · intro a; fin_cases a <;> norm_num [Sp_cost]

theorem expTransfer_Sp :
    expTransfer Sp (Real.log 2) 0 = 65535 / 8 / Real.log 2 ∧
      expTransfer Sp (Real.log 2) 1 = 4095 / Real.log 2 := by
  have hL0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e0 : Real.exp (Real.log 2 * 0) = 1 := by simp
  have e12 : Real.exp (Real.log 2 * 12) = 4096 := by
    have := exp_log_two_mul 12; norm_num at this; exact this
  have e16 : Real.exp (Real.log 2 * 16) = 65536 := by
    have := exp_log_two_mul 16; norm_num at this; exact this
  constructor
  · rw [expTransfer, (pay_Sp _).1]
    simp only [curvedTransform, hL0, ite_false, Sp_reward, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [e0, e16]; field_simp; norm_num
  · rw [expTransfer, (pay_Sp _).2]
    simp only [curvedTransform, hL0, ite_false, Sp_reward, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [e12]; norm_num

/-- At `λ = ln 2`, action `1` is never a best response to a curved contract (`α ≥ 0`). -/
theorem not_bestResponse_Sp {α : ℝ} (hα : 0 ≤ α) :
    ¬ Sp.BestResponse (curvedWage Sp α (Real.log 2)) 1 := by
  intro h
  have h0 := h 0
  rw [agentUtility_curvedWage, agentUtility_curvedWage, expTransfer_Sp.1, expTransfer_Sp.2,
    Sp_cost] at h0
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : 4095 / Real.log 2 ≤ 65535 / 8 / Real.log 2 :=
    div_le_div_of_nonneg_right (by norm_num) hL.le
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  nlinarith [mul_le_mul_of_nonneg_left hle hα]

/-- At `λ = ln 2` every curved contract either is refused or implements action `0`, with IR
`α Φ_0 ≥ c_0 = 1`; so its payoff is at most `R_0 − 1 = 1`. -/
theorem CURat_Sp_le : CURat Sp (Real.log 2) ≤ 1 := by
  refine (isLUB_CURat Sp (Real.log 2)).2 ?_
  rintro _ ⟨α, hα, rfl⟩
  refine payoff_le_of_forall_implements zero_le_one fun a ha => ?_
  fin_cases a
  · have hIR := ha.2
    simp only [Model.Participates, agentUtility_curvedWage, Sp_cost] at hIR
    rw [profit_curvedWage, expReward_Sp]
    simp only [Fin.zero_eta, Matrix.cons_val_zero] at hIR ⊢
    linarith
  · exact absurd ha.1.1 (not_bestResponse_Sp hα)

theorem CURat_Sp_nonneg : 0 ≤ CURat Sp (Real.log 2) := by
  refine le_trans ?_ ((isLUB_CURat Sp (Real.log 2)).1 ⟨0, le_rfl, rfl⟩)
  refine payoff_nonneg_of_forall fun a _ => ?_
  rw [profit_curvedWage, zero_mul, sub_zero]
  exact expReward_nonneg Sp_costRange.1 a

end PortTheorem5

-- EXPECTED FALSE: PORTING §4 instance S′ (no A3; `IsCostRangeSetting` with `C = 4`) at
-- `λ = ln 2`: `L = 2`, `CURat = 1` and `W_1 = 10 > 8 = 4L · CURat`.
/-- **Port of DRT Thm 5 (fixed λ).** (PORTING #33(a).) If every cost lies in `[1, C)`
(`IsCostRangeSetting`: A1, A2, no A3), then for every curvature `λ`: `R_a − c_a ≤ 4L · CURat λ`
for every action, `OPT ≤ 4L · CURat λ`, and `L ≤ ⌈log₂ C⌉`. -/
def port_theorem5_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (C : ℝ), IsCostRangeSetting M C →
    ∀ lam : ℝ,
      (∀ a, welfare M a ≤ 4 * costBuckets M * CURat M lam) ∧
        OPT M ≤ 4 * costBuckets M * CURat M lam ∧ costBuckets M ≤ ⌈Real.logb 2 C⌉₊

theorem port_theorem5_a_verdict : ¬ port_theorem5_a := by
  -- Witness S′ with `C = 4` at `λ = ln 2`: the claim's own `L ≤ ⌈log₂ 4⌉₊ = 2` and `CURat ≤ 1`
  -- give `10 = W_1 ≤ 4L · CURat ≤ 8`.
  intro h
  obtain ⟨hW, -, hL⟩ := h PortTheorem5.Sp 4 PortTheorem5.Sp_costRange (Real.log 2)
  have hlog : ⌈Real.logb 2 4⌉₊ = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlog] at hL
  have hL2 : (costBuckets PortTheorem5.Sp : ℝ) ≤ 2 := by exact_mod_cast hL
  have hC := PortTheorem5.CURat_Sp_le
  have hC0 := PortTheorem5.CURat_Sp_nonneg
  have h1 := hW 1
  rw [PortTheorem5.welfare_Sp_one] at h1
  nlinarith [mul_le_mul hL2 hC hC0 (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Port of DRT Thm 5 (sup over λ).** (PORTING #33(b).) If every cost lies in `[1, C)`, then
`R_a − c_a ≤ 4L · CUR` for every action, `OPT ≤ 4L · CUR`, and `L ≤ ⌈log₂ C⌉`. -/
def port_theorem5_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (C : ℝ), IsCostRangeSetting M C →
    (∀ a, welfare M a ≤ 4 * costBuckets M * CUR M) ∧
      OPT M ≤ 4 * costBuckets M * CUR M ∧ costBuckets M ≤ ⌈Real.logb 2 C⌉₊

theorem port_theorem5_b_verdict : port_theorem5_b := by
  intro A O _ _ M C hM
  obtain ⟨hW, hO, hL⟩ := theorem5 M hM
  have h := ALG_le_CUR M
  have hL0 : (0 : ℝ) ≤ 4 * costBuckets M := by positivity
  exact ⟨fun a => (hW a).trans (mul_le_mul_of_nonneg_left h hL0),
    hO.trans (mul_le_mul_of_nonneg_left h hL0), hL⟩

end CurvedContracts
