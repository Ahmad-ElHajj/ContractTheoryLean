import CurvedContracts.Showcase

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts
open Filter Topology Asymptotics

namespace AuditE2

/-- One action, one outcome, reward `0`, cost `0` (as in round 1). -/
noncomputable def M0 : Model (Fin 1) (Fin 1) where
  law := fun _ => StdSimplex.single 0
  cost := fun _ => 0
  cost_nonneg := fun _ => le_rfl
  reward := fun _ => 0

theorem M0_setting : IsSetting M0 := by
  refine ⟨fun _ => le_rfl, ⟨fun a b _ => Subsingleton.elim a b, fun a a' h => ?_⟩,
    ⟨0, fun a' => ?_, fun b _ => Subsingleton.elim b 0⟩, ⟨0, rfl⟩⟩
  · rw [Subsingleton.elim a a'] at h; exact absurd h (lt_irrefl _)
  · rw [Subsingleton.elim a' 0]

theorem M0_expTransfer (lam : ℝ) (a : Fin 1) : expTransfer M0 lam a = 0 := by
  simp [expTransfer, Model.payment, M0, expectedUtility_single, curvedTransform]

theorem M0_BR (α lam : ℝ) : M0.BestResponse (curvedWage M0 α lam) 0 := by
  intro j; rw [Subsingleton.elim j 0]

/-- F (round 2): `prop_carry_e` with the strict reading is false for an action with reward `0`
surely: `U_P ≡ 0` on the best-response interval `[0, ∞)`. -/
theorem not_prop_carry_e : ¬ prop_carry_e := by
  intro h
  have h1 := (h M0 M0_setting 0).1 0 ⟨0, le_rfl, M0_BR 0 0⟩
  have h2 := h1 (show (0:ℝ) ∈ {α | 0 ≤ α ∧ M0.BestResponse (curvedWage M0 α 0) 0} from
      ⟨le_rfl, M0_BR 0 0⟩)
    (show (1:ℝ) ∈ {α | 0 ≤ α ∧ M0.BestResponse (curvedWage M0 α 0) 0} from
      ⟨zero_le_one, M0_BR 1 0⟩) one_pos
  simp [M0_expTransfer] at h2

theorem curvedTransform_one_nonneg (lam : ℝ) : 0 ≤ curvedTransform lam 1 := by
  unfold curvedTransform
  split_ifs with h0
  · exact zero_le_one
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have : Real.exp (lam * 1) - 1 < 0 := by
        have := Real.exp_lt_one_iff.mpr (show lam * 1 < 0 by simpa using hneg); linarith
      exact (div_pos_of_neg_of_neg this hneg).le
    · have : 0 < Real.exp (lam * 1) - 1 := by
        have := Real.one_lt_exp_iff.mpr (show 0 < lam * 1 by simpa using hpos); linarith
      exact (div_pos this hpos).le

/-- The comparison class of `prop_small_m_strict_b` is **not** the class of main.tex Prop 5(b):
for `m = 2`, `0 < x_1 < x_2` (where Prop 5(b) says curved contracts are *everything*), the class
contains `t = (−1, 1)`, which is not curved. So Prop 5(b) is not a case of equality for this
encoding, and with all rewards positive the strict inclusion holds for a trivial reason. -/
theorem small_m_strict_b_class_ne_prop5b :
    curvedContractSet (![1, 2] : Fin 2 → ℝ) ≠
      {t | (∀ j, (![1, 2] : Fin 2 → ℝ) j = 0 → t j = 0) ∧
          ∀ j j', (![1, 2] : Fin 2 → ℝ) j < (![1, 2] : Fin 2 → ℝ) j' → t j < t j'} ∪ {0} := by
  intro h
  have hmem : (![-1, 1] : Fin 2 → ℝ) ∈
      {t : Fin 2 → ℝ | (∀ j, (![1, 2] : Fin 2 → ℝ) j = 0 → t j = 0) ∧
          ∀ j j', (![1, 2] : Fin 2 → ℝ) j < (![1, 2] : Fin 2 → ℝ) j' → t j < t j'} ∪ {0} := by
    left
    refine ⟨?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j j'; fin_cases j <;> fin_cases j' <;> simp
  rw [← h] at hmem
  obtain ⟨α, lam, hα, ht⟩ := hmem
  have h0 := congrFun ht 0
  simp at h0
  have := mul_nonneg hα (curvedTransform_one_nonneg lam)
  linarith

end AuditE2

#print axioms AuditE2.not_prop_carry_e
#print axioms AuditE2.small_m_strict_b_class_ne_prop5b
