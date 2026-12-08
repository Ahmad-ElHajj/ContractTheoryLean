import CurvedContracts.Showcase

/-! Auditor C, scratch: refutation of `port_observation6` (witness P, `λ = ln 2`). -/

open Domains.Economics.HiddenAction LinearContractTheory CurvedContracts Convexity
open MathlibExt.Economics.ExpectedUtility

namespace AuditC

/-- P: `x = (0, 3, 4)`; action 0 is `¾δ₀ + ¼δ₄` (cost 0), action 1 is `δ₃` (cost 19/10). -/
noncomputable def PM : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then
      mix (3 / 4) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)
    else StdSimplex.single 1
  cost := ![0, 19 / 10]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 3, 4]

lemma PM_reward : PM.reward = ![0, 3, 4] := rfl
lemma PM_cost : PM.cost = ![0, 19 / 10] := rfl

lemma pay_P (w : Fin 3 → ℝ) :
    PM.payment w 0 = 3 / 4 * w 0 + 1 / 4 * w 2 ∧ PM.payment w 1 = w 1 := by
  refine ⟨?_, by simp [Model.payment, PM, expectedUtility_single]⟩
  simp only [Model.payment, PM, ite_true, expectedUtility_mix, expectedUtility_single]
  norm_num

lemma expR_P (a : Fin 2) : expReward PM a = ![1, 3] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_P _).1, PM_reward]; norm_num
  · simp only [expReward]; rw [(pay_P _).2, PM_reward]; simp

lemma PM_setting : IsSetting PM := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [PM_reward]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [expR_P]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [expR_P, PM_cost] <;> norm_num at hab ⊢
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> simp [welfare, expR_P, PM_cost] <;> norm_num
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [expR_P, PM_cost] at h1; norm_num at h1
      · rfl
  · exact ⟨0, by simp [PM_cost]⟩

lemma exp_log_two_mul' (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

theorem port_observation6_false : ¬ port_observation6 := by
  intro h
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL0 : L ≠ 0 := hL.ne'
  have e0 : Real.exp (L * 0) = 1 := by simp
  have e3 : Real.exp (L * 3) = 8 := by
    have := exp_log_two_mul' 3; norm_num at this; exact this
  have e4 : Real.exp (L * 4) = 16 := by
    have := exp_log_two_mul' 4; norm_num at this; exact this
  have T0 : expTransfer PM L 0 = 15 / 4 / L := by
    rw [expTransfer, (pay_P _).1]
    simp only [curvedTransform, hL0, ite_false, PM_reward, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one]
    rw [e0, e4]; field_simp; norm_num
  have T1 : expTransfer PM L 1 = 7 / L := by
    rw [expTransfer, (pay_P _).2]
    simp only [curvedTransform, hL0, ite_false, PM_reward, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.head_cons]
    rw [e3]; norm_num
  have hT : expTransfer PM L 0 < expTransfer PM L 1 := by
    rw [T0, T1]; apply div_lt_div_of_pos_right _ hL; norm_num
  have hW : welfare PM 0 ≤ welfare PM 1 := by
    simp [welfare, expR_P, PM_cost]; norm_num
  have key := h PM PM_setting L 1 0 hT hW
  simp only [welfare, indiffShareCurved, expR_P, PM_cost, T0, T1] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at key
  field_simp at key
  norm_num at key

#print axioms port_observation6_false

end AuditC
