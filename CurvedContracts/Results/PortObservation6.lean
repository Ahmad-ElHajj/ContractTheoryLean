/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Observation 6

Source: DRT Obs 6 (PORTING #24, group G1).
Blueprint: `blueprint/curved/PortObservation6.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_observation6`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortObservation6

/-! ### Helpers for the refutation of `port_observation6`: witness P (PORTING §4)

Ported from auditor C (`blueprint/curved/audit/lean/C_C_RefuteP.lean`). -/

/-- P: `x = (0, 3, 4)`; action 0 is `¾δ₀ + ¼δ₄` (cost 0), action 1 is `δ₃` (cost 19/10). -/
noncomputable def PM : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then
      mix (3 / 4) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)
    else StdSimplex.single 1
  cost := ![0, 19 / 10]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 3, 4]

theorem PM_reward : PM.reward = ![0, 3, 4] := rfl
theorem PM_cost : PM.cost = ![0, 19 / 10] := rfl

theorem pay_P (w : Fin 3 → ℝ) :
    PM.payment w 0 = 3 / 4 * w 0 + 1 / 4 * w 2 ∧ PM.payment w 1 = w 1 := by
  refine ⟨?_, by simp [Model.payment, PM, expectedUtility_single]⟩
  simp only [Model.payment, PM, ite_true, expectedUtility_mix, expectedUtility_single]
  norm_num

theorem expR_P (a : Fin 2) : expReward PM a = ![1, 3] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_P _).1, PM_reward]; norm_num
  · simp only [expReward]; rw [(pay_P _).2, PM_reward]; simp

theorem PM_setting : IsSetting PM := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [PM_reward]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [expR_P]
  · intro a b hab
    rw [expR_P, expR_P] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num [PM_cost]
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> norm_num [expR_P, PM_cost]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [expR_P, PM_cost] at h1; norm_num at h1
      · rfl
  · exact ⟨0, by simp [PM_cost]⟩

theorem exp_log_two_mul (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

end PortObservation6

-- EXPECTED FALSE: witness P (PORTING §4) at `λ = ln 2`: the left side is `1/10`, the right side
-- `3 − 266/65 = −71/65`.
/-- **Port of DRT Obs 6 (fixed λ).** (PORTING #24.) If `Φ_{a'}(λ) < Φ_a(λ)` and
`R_{a'} − c_{a'} ≤ R_a − c_a`, then `W_a − W_{a'} ≤ R_a − α_{a',a}(λ) Φ_a(λ)` (DRT's
`(1 − α_{a',a}) R_a`, revenue minus share times slope). Hypothesis ported: DRT's `R_{a'} < R_a`
is a slope condition (it makes the indifference share well defined), so it becomes
`Φ_{a'}(λ) < Φ_a(λ)`. -/
def port_observation6 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (a a' : A), expTransfer M lam a' < expTransfer M lam a →
      welfare M a' ≤ welfare M a →
        welfare M a - welfare M a' ≤
          expReward M a - indiffShareCurved M lam a' a * expTransfer M lam a

theorem port_observation6_verdict : ¬ port_observation6 := by
  -- Witness P (auditor C) at `λ = ln 2`, `a = 1`, `a' = 0`: `Φ(ln 2) = (15/4, 7)/ln 2`,
  -- `W = (1, 11/10)`; the left side is `1/10`, the right side `3 − 266/65 = −71/65`.
  intro h
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL0 : L ≠ 0 := hL.ne'
  have e0 : Real.exp (L * 0) = 1 := by simp
  have e3 : Real.exp (L * 3) = 8 := by
    have := PortObservation6.exp_log_two_mul 3; norm_num at this; exact this
  have e4 : Real.exp (L * 4) = 16 := by
    have := PortObservation6.exp_log_two_mul 4; norm_num at this; exact this
  have T0 : expTransfer PortObservation6.PM L 0 = 15 / 4 / L := by
    rw [expTransfer, (PortObservation6.pay_P _).1]
    simp only [curvedTransform, hL0, ite_false, PortObservation6.PM_reward, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [e0, e4]; field_simp; norm_num
  have T1 : expTransfer PortObservation6.PM L 1 = 7 / L := by
    rw [expTransfer, (PortObservation6.pay_P _).2]
    simp only [curvedTransform, hL0, ite_false, PortObservation6.PM_reward, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [e3]; norm_num
  have hT : expTransfer PortObservation6.PM L 0 < expTransfer PortObservation6.PM L 1 := by
    rw [T0, T1]; apply div_lt_div_of_pos_right _ hL; norm_num
  have hW : welfare PortObservation6.PM 0 ≤ welfare PortObservation6.PM 1 := by
    simp [welfare, PortObservation6.expR_P, PortObservation6.PM_cost]; norm_num
  have key := h PortObservation6.PM PortObservation6.PM_setting L 1 0 hT hW
  simp only [welfare, indiffShareCurved, PortObservation6.expR_P, PortObservation6.PM_cost, T0,
    T1] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
  field_simp at key
  norm_num at key

end CurvedContracts
