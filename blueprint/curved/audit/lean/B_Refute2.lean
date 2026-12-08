import CurvedContracts.Showcase
import LinearContractTheory.Prelims

/-! Auditor B, round 2: the strict reading of Prop 13(e) is false; and the comparison class of
`prop_small_m_strict_b` contains non-limited-liability contracts. -/

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts
open Filter Topology Asymptotics

namespace AuditB2

/-- One action, one outcome, reward `0`, cost `0`. -/
noncomputable def unitModel : Model Unit Unit where
  law _ := StdSimplex.single ()
  cost _ := 0
  cost_nonneg _ := le_rfl
  reward _ := 0

theorem unitModel_setting : IsSetting unitModel := by
  refine ⟨fun _ => le_rfl, ⟨fun _ _ _ => Subsingleton.elim _ _, fun a a' h => ?_⟩,
    ⟨(), fun _ => le_rfl, fun _ _ => Subsingleton.elim _ _⟩, ⟨(), rfl⟩⟩
  exact absurd h (by rw [Subsingleton.elim a a']; exact lt_irrefl _)

theorem curvedTransform_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

theorem unit_payment (t : Unit → ℝ) : unitModel.payment t () = t () :=
  payment_eq_of_law_eq_single rfl t

theorem unit_expTransfer (lam : ℝ) : expTransfer unitModel lam () = 0 := by
  rw [expTransfer, unit_payment]; exact curvedTransform_zero_right lam

theorem unit_expReward : expReward unitModel () = 0 := unit_payment _

theorem unit_br (w : Unit → ℝ) : unitModel.BestResponse w () := fun j => by
  rw [Subsingleton.elim j ()]

/-- **Prop 13(e), strict reading, is false**: a reward-`0` action has `U_P ≡ 0` on its
best-response set `[0, ∞)`. -/
theorem not_prop_carry_e : ¬ prop_carry_e := by
  intro h
  have h1 := (h unitModel unitModel_setting 0).1 () ⟨0, le_rfl, unit_br _⟩
  have := h1 ⟨le_rfl, unit_br _⟩ ⟨zero_le_one, unit_br _⟩ zero_lt_one
  simp only [unit_expTransfer, unit_expReward, mul_zero, sub_zero] at this
  exact lt_irrefl _ this

theorem curvedTransform_nonneg (lam : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  rcases lt_trichotomy lam 0 with h | h | h
  · rw [curvedTransform, if_neg h.ne]
    apply div_nonneg_of_nonpos _ h.le
    have : Real.exp (lam * y) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg h.le hy)
    linarith
  · subst h; simpa [curvedTransform] using hy
  · rw [curvedTransform, if_neg h.ne']
    apply div_nonneg _ h.le
    have : 1 ≤ Real.exp (lam * y) := Real.one_le_exp (mul_nonneg h.le hy)
    linarith

/-- The comparison class of `prop_small_m_strict_b` (rewards `x = (1, 2, 3)`, `m = 3`, all
positive) contains `t = (−1, 0, 1)`, which violates limited liability, so it is not curved: the
strict inclusion is witnessed trivially, as in the literal reading. -/
theorem small_m_strict_b_trivial_witness :
    let x : Fin 3 → ℝ := ![1, 2, 3]
    let t : Fin 3 → ℝ := ![-1, 0, 1]
    t ∈ ({t | (∀ j, x j = 0 → t j = 0) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0} : Set (Fin 3 → ℝ))
      ∧ t ∉ curvedContractSet x := by
  intro x t
  refine ⟨Or.inl ⟨fun j hj => ?_, fun j j' hjj => ?_⟩, ?_⟩
  · fin_cases j <;> simp [x] at hj
  · fin_cases j <;> fin_cases j' <;> revert hjj <;> norm_num [x, t]
  · rintro ⟨α, lam, hα, h⟩
    have h0 := congrFun h 0
    simp only [t, x, Matrix.cons_val_zero] at h0
    have := mul_nonneg hα (curvedTransform_nonneg lam zero_le_one)
    linarith

end AuditB2

#print axioms AuditB2.not_prop_carry_e
#print axioms AuditB2.small_m_strict_b_trivial_witness
