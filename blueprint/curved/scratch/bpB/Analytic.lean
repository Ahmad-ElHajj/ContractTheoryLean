import CurvedContracts.Definition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Domains.Economics.HiddenAction MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory

namespace CurvedContracts.BpB

/-- `φ_λ(y)` as a function of `λ` is the `dslope` of `t ↦ e^{t y}` at `0`. -/
theorem curvedTransform_eq_dslope (lam y : ℝ) :
    curvedTransform lam y = dslope (fun t => Real.exp (t * y)) 0 lam := by
  by_cases h : lam = 0
  · subst h
    rw [dslope_same]
    have : HasDerivAt (fun t => Real.exp (t * y)) (Real.exp (0 * y) * y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).exp
    rw [this.deriv]; simp [curvedTransform]
  · rw [dslope_of_ne _ h, slope_def_field]
    simp [curvedTransform, h]

theorem analyticAt_curvedTransform (y l₀ : ℝ) :
    AnalyticAt ℝ (fun l => curvedTransform l y) l₀ := by
  have : (fun l => curvedTransform l y) = dslope (fun t => Real.exp (t * y)) 0 := by
    funext l; exact curvedTransform_eq_dslope l y
  rw [this]
  exact AnalyticAt.dslope (by fun_prop) 0

theorem analyticAt_expTransfer {A O : Type*} [Fintype O] (M : Model A O) (a : A) (l₀ : ℝ) :
    AnalyticAt ℝ (fun l => expTransfer M l a) l₀ := by
  have : (fun l => expTransfer M l a) =
      fun l => ∑ j, (M.law a).weights j * curvedTransform l (M.reward j) := by
    funext l; rfl
  rw [this]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (analyticAt_curvedTransform _ _)

end CurvedContracts.BpB
