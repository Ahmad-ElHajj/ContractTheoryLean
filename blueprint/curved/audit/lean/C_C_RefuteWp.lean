import CurvedContracts.Showcase

/-! Auditor C, scratch: refutation of `port_observation2` (witness W′, `λ = ln 2`, `α = 2 ln 2 / 13`). -/

open Domains.Economics.HiddenAction LinearContractTheory CurvedContracts Convexity
open MathlibExt.Economics.ExpectedUtility

namespace AuditC

/-- W′: `x = (0, 1, 3, 4)`; action 0 is `δ₁` (cost 0), action 1 is `½δ₀ + ½δ₄` (cost 1),
action 2 is `δ₃` (cost 3/2). -/
noncomputable def WpM : Model (Fin 3) (Fin 4) where
  law i := if i = 1 then
      mix (1 / 2) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 3)
    else StdSimplex.single (![1, 0, 2] i)
  cost := ![0, 1, 3 / 2]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 1, 3, 4]

lemma WpM_reward : WpM.reward = ![0, 1, 3, 4] := rfl
lemma WpM_cost : WpM.cost = ![0, 1, 3 / 2] := rfl

lemma pay_Wp (w : Fin 4 → ℝ) :
    WpM.payment w 0 = w 1 ∧ WpM.payment w 1 = 1 / 2 * w 0 + 1 / 2 * w 3 ∧
      WpM.payment w 2 = w 2 := by
  refine ⟨by simp [Model.payment, WpM, expectedUtility_single], ?_,
    by simp [Model.payment, WpM, expectedUtility_single]⟩
  simp only [Model.payment, WpM, ite_true, expectedUtility_mix, expectedUtility_single]
  norm_num

lemma expR_Wp (a : Fin 3) : expReward WpM a = ![1, 2, 3] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp only [expReward]; rw [(pay_Wp _).1, WpM_reward]; simp
  · simp only [expReward]; rw [(pay_Wp _).2.1, WpM_reward]; simp; norm_num
  · simp only [expReward]; rw [(pay_Wp _).2.2, WpM_reward]; simp

lemma WpM_setting : IsSetting WpM := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [WpM_reward]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [expR_Wp] <;> norm_num at hab
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [expR_Wp, WpM_cost] <;> (try norm_num at hab) <;> (try norm_num)
  · refine ⟨2, ?_, ?_⟩
    · intro a'; fin_cases a' <;> simp [expR_Wp, WpM_cost] <;> norm_num
    · intro y hy
      have h2 := hy 2
      fin_cases y
      · simp [expR_Wp, WpM_cost] at h2; norm_num at h2
      · simp [expR_Wp, WpM_cost] at h2; norm_num at h2
      · rfl
  · exact ⟨0, by simp [WpM_cost]⟩

lemma exp_log_two_mul'' (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

theorem port_observation2_false : ¬ port_observation2 := by
  intro h
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL0 : L ≠ 0 := hL.ne'
  have e0 : Real.exp (L * 0) = 1 := by simp
  have e1 : Real.exp (L * 1) = 2 := by
    have := exp_log_two_mul'' 1; norm_num at this ⊢; exact this
  have e3 : Real.exp (L * 3) = 8 := by
    have := exp_log_two_mul'' 3; norm_num at this; exact this
  have e4 : Real.exp (L * 4) = 16 := by
    have := exp_log_two_mul'' 4; norm_num at this; exact this
  set w := curvedWage WpM (2 * L / 13) L with hw
  have w0 : w 0 = 0 := by simp [hw, curvedWage, curvedTransform, hL0, WpM_reward]
  have w1 : w 1 = 2 / 13 := by
    simp only [hw, curvedWage, curvedTransform, hL0, ite_false, WpM_reward, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.head_cons]
    rw [e1]; field_simp; norm_num
  have w2 : w 2 = 14 / 13 := by
    simp only [hw, curvedWage, curvedTransform, hL0, ite_false, WpM_reward, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one]
    rw [e3]; field_simp; norm_num
  have w3 : w 3 = 30 / 13 := by
    simp only [hw, curvedWage, curvedTransform, hL0, ite_false, WpM_reward, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons]
    rw [e4]; field_simp; norm_num
  have u0 : WpM.agentUtility w 0 = 2 / 13 := by
    rw [Model.agentUtility, (pay_Wp _).1, w1, WpM_cost]; simp
  have u1 : WpM.agentUtility w 1 = 2 / 13 := by
    rw [Model.agentUtility, (pay_Wp _).2.1, w0, w3, WpM_cost]; simp; norm_num
  have u2 : WpM.agentUtility w 2 = -11 / 26 := by
    rw [Model.agentUtility, (pay_Wp _).2.2, w2, WpM_cost]; simp; norm_num
  have p0 : WpM.profit w 0 = 11 / 13 := by
    have := WpM.profit_add_agentUtility w 0
    have hR := expR_Wp 0; simp only [expReward] at hR
    rw [hR, u0, WpM_cost] at this; simp at this; linarith
  have p1 : WpM.profit w 1 = 11 / 13 := by
    have := WpM.profit_add_agentUtility w 1
    have hR := expR_Wp 1; simp only [expReward] at hR
    rw [hR, u1, WpM_cost] at this; simp at this; linarith
  have hbr : ∀ a : Fin 3, a ≠ 2 → WpM.BestResponse w a := by
    intro a ha j
    fin_cases a <;> fin_cases j <;> simp_all <;> norm_num
  have hnot2 : ¬ WpM.BestResponse w 2 := by
    intro hb; have := hb 0; rw [u0, u2] at this; norm_num at this
  have himp : ∀ a : Fin 3, a ≠ 2 → Implements WpM w a := by
    intro a ha
    refine ⟨⟨hbr a ha, ?_⟩, ?_⟩
    · intro j hj
      fin_cases j
      · fin_cases a <;> simp_all
      · fin_cases a <;> simp_all
      · exact absurd hj hnot2
    · show 0 ≤ _
      fin_cases a <;> simp_all <;> norm_num
  have hα : (0 : ℝ) ≤ 2 * L / 13 := by positivity
  have := h WpM WpM_setting L (2 * L / 13) hα 0 1 (himp 0 (by decide)) (himp 1 (by decide))
  exact absurd this (by decide)

#print axioms port_observation2_false

end AuditC
