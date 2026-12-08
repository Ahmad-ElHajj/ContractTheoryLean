import CurvedContracts.Showcase

/-! Auditor C, scratch: refutation of `port_lemma7_b` (witness X2 = DRT Example 2). -/

open Domains.Economics.HiddenAction LinearContractTheory CurvedContracts Convexity
open MathlibExt.Economics.ExpectedUtility

namespace AuditC

/-- DRT Example 2: `x = (1, 3)`, action `i` leads to outcome `i`, `c = (0, 4/3)`. -/
noncomputable def X2M : Model (Fin 2) (Fin 2) where
  law i := StdSimplex.single i
  cost := ![0, 4/3]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![1, 3]

lemma X2M_reward : X2M.reward = ![1, 3] := rfl
lemma X2M_cost : X2M.cost = ![0, 4/3] := rfl

lemma payment_X2M (w : Fin 2 → ℝ) (a : Fin 2) : X2M.payment w a = w a := by
  simp [Model.payment, X2M, expectedUtility_single]

lemma expReward_X2M (a : Fin 2) : expReward X2M a = ![1, 3] a := by
  simp [expReward, payment_X2M, X2M_reward]

lemma curvedTransform_one_pos (lam : ℝ) : 0 < curvedTransform lam 1 := by
  unfold curvedTransform
  split_ifs with h
  · norm_num
  · rcases lt_or_gt_of_ne h with hl | hl
    · exact div_pos_of_neg_of_neg (by rw [mul_one]; linarith [Real.exp_lt_one_iff.mpr hl]) hl
    · exact div_pos (by rw [mul_one]; linarith [Real.one_lt_exp_iff.mpr hl]) hl

lemma X2M_ordered : IsOrderedSetting X2M := by
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [X2M_reward]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [expReward_X2M]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [expReward_X2M, X2M_cost] <;> norm_num at hab ⊢
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> simp [expReward_X2M, X2M_cost] <;> norm_num
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [expReward_X2M, X2M_cost] at h1; norm_num at h1
      · rfl
  · exact ⟨0, by simp [X2M_cost]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [X2M_reward] <;> norm_num
  · intro j; exact ⟨j, by simp [X2M]⟩

lemma X2M_mlrp : MLRP X2M := by
  intro a a' hc j j' hjj'
  fin_cases a <;> fin_cases a' <;> fin_cases j <;> fin_cases j' <;> simp_all [X2M] <;> norm_num at hc

theorem port_lemma7_b_false : ¬ port_lemma7_b := by
  intro h
  have hw : X2M.WeaklyImplementable 1 := by
    refine ⟨![0, 4/3], ?_, ?_⟩
    · intro o; fin_cases o <;> norm_num
    · intro j; fin_cases j <;>
        simp [Model.agentUtility, payment_X2M, X2M_cost]
  obtain ⟨α, lam, hα, hmin⟩ := h X2M X2M_ordered X2M_mlrp 1
    (by intro b; fin_cases b <;> simp [X2M_cost] <;> norm_num) hw
  -- best response against action 0
  have hbr := hmin.1.2.1 0
  -- minimality against the contract (0, 4/3)
  have hle := hmin.2 ![0, 4/3] (by intro o; fin_cases o <;> norm_num)
    (by intro j; fin_cases j <;> simp [Model.agentUtility, payment_X2M, X2M_cost])
    (by simp [Model.Participates, Model.agentUtility, payment_X2M, X2M_cost])
  simp only [Model.agentUtility, payment_X2M, curvedWage, X2M_reward, X2M_cost] at hbr hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hbr hle
  have h1 := curvedTransform_one_pos lam
  -- hbr : α φ(1) - 0 ≤ α φ(3) - 4/3 ;  hle : α φ(3) ≤ 4/3
  rcases hα.lt_or_eq with hpos | hzero
  · nlinarith [mul_pos hpos h1]
  · subst hzero; norm_num at hbr

#print axioms port_lemma7_b_false

end AuditC
