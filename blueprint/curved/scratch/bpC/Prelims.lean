import CurvedContracts
import LinearContractTheory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts CurvedContracts.DefinitionTests
open Filter Topology

namespace BpC

/-- `φ_λ(y)` is the difference quotient of `l ↦ e^{l y}` at `0`. -/
theorem curvedTransform_eq_dslope (y lam : ℝ) :
    curvedTransform lam y = dslope (fun l => Real.exp (l * y)) 0 lam := by
  by_cases h : lam = 0
  · subst h
    rw [dslope_same, curvedTransform_zero_left]
    have : HasDerivAt (fun l => Real.exp (l * y)) (Real.exp (0 * y) * (1 * y)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const y).exp
    rw [this.deriv]; simp
  · rw [dslope_of_ne _ h, slope_def_field, curvedTransform_of_ne h]
    simp

theorem analyticAt_curvedTransform (y lam : ℝ) :
    AnalyticAt ℝ (fun l => curvedTransform l y) lam := by
  have : (fun l => curvedTransform l y) = dslope (fun l => Real.exp (l * y)) 0 := by
    funext l; exact curvedTransform_eq_dslope y l
  rw [this]
  exact AnalyticAt.dslope (by fun_prop) 0

theorem analyticAt_expTransfer {A O : Type*} [Fintype O] (M : Model A O) (a : A) (lam : ℝ) :
    AnalyticAt ℝ (fun l => expTransfer M l a) lam := by
  simp only [expTransfer, Model.payment, expectedUtility]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (analyticAt_curvedTransform _ _)

theorem continuous_expTransfer {A O : Type*} [Fintype O] (M : Model A O) (a : A) :
    Continuous (fun l => expTransfer M l a) :=
  continuous_iff_continuousAt.2 fun lam => (analyticAt_expTransfer M a lam).continuousAt

/-- `φ_λ(2y) = φ_λ(y)(1 + e^{λy})`. -/
theorem curvedTransform_two_mul (lam y : ℝ) :
    curvedTransform lam (2 * y) = curvedTransform lam y * (1 + Real.exp (lam * y)) := by
  by_cases h : lam = 0
  · subst h; simp [curvedTransform_zero_left]; ring
  · rw [curvedTransform_of_ne h, curvedTransform_of_ne h,
      show lam * (2 * y) = lam * y + lam * y by ring, Real.exp_add]
    field_simp; ring

/-- `φ_λ(3y) = φ_λ(y)(1 + e^{λy} + e^{2λy})`. -/
theorem curvedTransform_three_mul (lam y : ℝ) :
    curvedTransform lam (3 * y) =
      curvedTransform lam y * (1 + Real.exp (lam * y) + Real.exp (lam * y) ^ 2) := by
  by_cases h : lam = 0
  · subst h; simp [curvedTransform_zero_left]; ring
  · rw [curvedTransform_of_ne h, curvedTransform_of_ne h,
      show lam * (3 * y) = lam * y + lam * y + lam * y by ring, Real.exp_add, Real.exp_add]
    field_simp; ring

/-- Binet–Cauchy for `2 × 2` minors, sign form: TP₂ rows against a TP₂ kernel. -/
theorem binet_cauchy_two_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι] (p q g h : ι → ℝ)
    (hpq : ∀ j j', j < j' → 0 ≤ p j * q j' - p j' * q j)
    (hgh : ∀ j j', j < j' → 0 ≤ g j * h j' - g j' * h j) :
    0 ≤ (∑ j, p j * g j) * (∑ j, q j * h j) - (∑ j, p j * h j) * (∑ j, q j * g j) := by
  have hD : (∑ j, p j * g j) * (∑ j, q j * h j) - (∑ j, p j * h j) * (∑ j, q j * g j)
      = ∑ j, ∑ j', p j * q j' * (g j * h j' - g j' * h j) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j' _ => by ring
  have hswap : ∑ j, ∑ j', p j' * q j * (g j * h j' - g j' * h j)
      = - ∑ j, ∑ j', p j * q j' * (g j * h j' - g j' * h j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j' _ => by ring
  have hsplit : ∑ j, ∑ j', (p j * q j' - p j' * q j) * (g j * h j' - g j' * h j)
      = ∑ j, ∑ j', p j * q j' * (g j * h j' - g j' * h j)
        - ∑ j, ∑ j', p j' * q j * (g j * h j' - g j' * h j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j' _ => by ring
  have hnn : 0 ≤ ∑ j, ∑ j', (p j * q j' - p j' * q j) * (g j * h j' - g j' * h j) := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => ?_
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact mul_nonneg (hpq j j' hlt) (hgh j j' hlt)
    · subst heq; simp
    · have h1 := hpq j' j hgt
      have h2 := hgh j' j hgt
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  rw [hsplit, hswap] at hnn
  rw [hD]; linarith

/-- `max (⨆ k, g k) 0 ≤ a` for a finite family, with Lean's empty `⨆ = 0`. -/
theorem max_iSup_le_iff {ι : Type*} [Finite ι] (g : ι → ℝ) (a : ℝ) :
    max (⨆ k, g k) 0 ≤ a ↔ 0 ≤ a ∧ ∀ k, g k ≤ a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [max_le_iff, ciSup_le_iff (Finite.bddAbove_range g)]; tauto

/-- Shrinking `t` towards the reward vector: `u_a((1−ε)t + εx) = u_a(t) + ε π_a(t)`. -/
theorem agentUtility_shrink {A O : Type*} [Fintype O] (M : Model A O) (t : O → ℝ) (ε : ℝ)
    (a : A) :
    M.agentUtility ((1 - ε) • t + ε • M.reward) a = M.agentUtility t a + ε * M.profit t a := by
  simp only [Model.agentUtility, Model.profit, payment_add, payment_smul]; ring

theorem profit_shrink {A O : Type*} [Fintype O] (M : Model A O) (t : O → ℝ) (ε : ℝ) (a : A) :
    M.profit ((1 - ε) • t + ε • M.reward) a = (1 - ε) * M.profit t a := by
  simp only [Model.profit, payment_add, payment_smul]; ring

end BpC
