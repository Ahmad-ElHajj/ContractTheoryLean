import CurvedContracts.Showcase

/-! Auditor C, scratch: refutation of `port_corollary4_b` (witness C4, `λ = ln 2`, `α = ln 2 / 5`). -/

open Domains.Economics.HiddenAction LinearContractTheory CurvedContracts Convexity
open MathlibExt.Economics.ExpectedUtility

namespace AuditC

/-- C4, setting `M`: `x = (0, 2, 4)`, action 0 is `δ₀` (cost 0), action 1 is `δ₂` (cost 1). -/
noncomputable def C4M : Model (Fin 2) (Fin 3) where
  law i := StdSimplex.single (![0, 1] i)
  cost := ![0, 1]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 2, 4]

/-- C4, setting `M′`: same rewards and costs; action 1 is `½δ₀ + ½δ₄`. -/
noncomputable def C4M' : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then StdSimplex.single 0
    else mix (1 / 2) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)
  cost := ![0, 1]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 2, 4]

lemma C4M_reward : C4M.reward = ![0, 2, 4] := rfl
lemma C4M_cost : C4M.cost = ![0, 1] := rfl
lemma C4M'_reward : C4M'.reward = ![0, 2, 4] := rfl
lemma C4M'_cost : C4M'.cost = ![0, 1] := rfl

lemma pay_M (w : Fin 3 → ℝ) : C4M.payment w 0 = w 0 ∧ C4M.payment w 1 = w 1 := by
  simp [Model.payment, C4M, expectedUtility_single]

lemma pay_M' (w : Fin 3 → ℝ) :
    C4M'.payment w 0 = w 0 ∧ C4M'.payment w 1 = 1 / 2 * w 0 + 1 / 2 * w 2 := by
  refine ⟨by simp [Model.payment, C4M', expectedUtility_single], ?_⟩
  simp only [Model.payment, C4M', one_ne_zero, ite_false, expectedUtility_mix,
    expectedUtility_single]
  norm_num

lemma expR_M (a : Fin 2) : expReward C4M a = ![0, 2] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_M _).1, C4M_reward]; simp
  · simp only [expReward]; rw [(pay_M _).2, C4M_reward]; simp

lemma expR_M' (a : Fin 2) : expReward C4M' a = ![0, 2] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_M' _).1, C4M'_reward]; simp
  · simp only [expReward]; rw [(pay_M' _).2, C4M'_reward]; simp; norm_num

lemma setting_of (M : Model (Fin 2) (Fin 3)) (hr : M.reward = ![0, 2, 4]) (hc : M.cost = ![0, 1])
    (hR : ∀ a, expReward M a = ![0, 2] a) : IsSetting M := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [hr]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num at hab
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> simp [hR, hc]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [hR, hc] at h1
      · rfl
  · exact ⟨0, by simp [hc]⟩

lemma exp_log_two_mul (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

theorem port_corollary4_b_false : ¬ port_corollary4_b := by
  intro h
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL0 : L ≠ 0 := hL.ne'
  have hα : L / 5 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have key := (h C4M C4M' (setting_of C4M rfl rfl expR_M) (setting_of C4M' rfl rfl expR_M')
    (Equiv.refl _) (fun a => by simp [expR_M, expR_M']) (fun a => rfl) L (L / 5) hα).1 1
  have e0 : Real.exp (L * 0) = 1 := by simp
  have e2 : Real.exp (L * 2) = 4 := by
    have := exp_log_two_mul 2; norm_num at this; exact this
  have e4 : Real.exp (L * 4) = 16 := by
    have := exp_log_two_mul 4; norm_num at this; exact this
  -- utilities
  have uM0 : C4M.agentUtility (curvedWage C4M (L / 5) L) 0 = 0 := by
    rw [Model.agentUtility, (pay_M _).1]
    simp [curvedWage, curvedTransform, hL0, C4M_reward, C4M_cost]
  have uM1 : C4M.agentUtility (curvedWage C4M (L / 5) L) 1 = -2 / 5 := by
    rw [Model.agentUtility, (pay_M _).2]
    simp only [curvedWage, curvedTransform, hL0, ite_false, C4M_reward, C4M_cost,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
    rw [e2]; field_simp; norm_num
  have uM'0 : C4M'.agentUtility (curvedWage C4M' (L / 5) L) 0 = 0 := by
    rw [Model.agentUtility, (pay_M' _).1]
    simp [curvedWage, curvedTransform, hL0, C4M'_reward, C4M'_cost]
  have uM'1 : C4M'.agentUtility (curvedWage C4M' (L / 5) L) 1 = 1 / 2 := by
    rw [Model.agentUtility, (pay_M' _).2]
    simp only [curvedWage, curvedTransform, hL0, ite_false, C4M'_reward, C4M'_cost,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [e0, e4]; field_simp; norm_num
  have hM' : Implements C4M' (curvedWage C4M' (L / 5) L) 1 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j; fin_cases j
      · simp only [Fin.zero_eta, uM'0, Fin.mk_one, uM'1]; norm_num
      · exact le_rfl
    · intro j hj; fin_cases j
      · have := hj 1; simp only [Fin.mk_one, uM'1, Fin.zero_eta, uM'0] at this; norm_num at this
      · exact le_rfl
    · show 0 ≤ _; rw [uM'1]; norm_num
  have hM := key.mpr hM'
  have := hM.1.1 0
  rw [uM0, uM1] at this
  norm_num at this

#print axioms port_corollary4_b_false

end AuditC
