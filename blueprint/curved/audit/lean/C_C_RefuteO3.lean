import CurvedContracts.Showcase

/-! Auditor C, scratch: refutation of `port_observation3_example` (witness O3, `λ = −ln 2`). -/

open Domains.Economics.HiddenAction LinearContractTheory CurvedContracts Convexity
open MathlibExt.Economics.ExpectedUtility

namespace AuditC

/-- DRT's Observation 3 example: `x = (1, 3, 6)`, action `i` leads to outcome `i`, `c = (0, 1, 2)`. -/
noncomputable def O3M : Model (Fin 3) (Fin 3) where
  law i := StdSimplex.single i
  cost := ![0, 1, 2]
  cost_nonneg := by intro a; fin_cases a <;> simp
  reward := ![1, 3, 6]

lemma O3M_isExample : IsObservation3Example O3M := ⟨rfl, fun _ => rfl, rfl⟩

lemma exp_neg_log_two_mul (n : ℕ) : Real.exp (-Real.log 2 * n) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [show -Real.log 2 * (n : ℝ) = Real.log (((2 : ℝ) ^ n)⁻¹) by
    rw [Real.log_inv, Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

lemma payment_O3M (w : Fin 3 → ℝ) (a : Fin 3) : O3M.payment w a = w a := by
  simp [Model.payment, O3M, expectedUtility_single]

theorem port_observation3_example_false : ¬ port_observation3_example := by
  intro h
  have himp := (h O3M O3M_isExample (-Real.log 2)).2
  have hbr := himp.1.1 1
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL0 : -L ≠ 0 := by linarith
  have e1 : Real.exp (-L * 1) = 1 / 2 := by
    have := exp_neg_log_two_mul 1; norm_num at this ⊢; simpa using this
  have e3 : Real.exp (-L * 3) = 1 / 8 := by
    have := exp_neg_log_two_mul 3; norm_num at this ⊢; linarith [this]
  have e6 : Real.exp (-L * 6) = 1 / 64 := by
    have := exp_neg_log_two_mul 6; norm_num at this ⊢; linarith [this]
  have hr : O3M.reward = ![1, 3, 6] := rfl
  have hc : O3M.cost = ![0, 1, 2] := rfl
  simp only [Model.agentUtility, payment_O3M, curvedWage, indiffShareCurved, expTransfer,
    curvedTransform, hL0, ite_false, hr, hc] at hbr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hbr
  rw [e1, e3, e6] at hbr
  have key : (2 - 1) / ((1 / 64 - 1) / -L - (1 / 8 - 1) / -L) * ((1 / 8 - 1) / -L) - 1 = (7 : ℝ) ∧
      (2 - 1) / ((1 / 64 - 1) / -L - (1 / 8 - 1) / -L) * ((1 / 2 - 1) / -L) - 0 = (32 / 7 : ℝ) := by
    constructor <;> field_simp <;> ring
  rw [key.1, key.2] at hbr
  norm_num at hbr

end AuditC
#print axioms AuditC.port_observation3_example_false
