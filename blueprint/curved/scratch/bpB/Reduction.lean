import CurvedContracts.Results.Sec4Reduction
import CurvedContracts.Results.PropCarry
import LinearContractTheory.Prelims
import LinearContractTheory.Results.Proposition3

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory

namespace CurvedContracts.BpB

variable {A O : Type*}

section Transformed
variable (M : Model A O) (lam : ℝ)

theorem transformedModel_law : (transformedModel M lam).law = M.law := rfl
theorem transformedModel_cost : (transformedModel M lam).cost = M.cost := rfl
theorem transformedModel_reward (j : O) :
    (transformedModel M lam).reward j = curvedTransform lam (M.reward j) := rfl
theorem curvedWage_eq_linearWage (α : ℝ) :
    curvedWage M α lam = linearWage (transformedModel M lam) α := rfl

variable [Fintype O]

theorem payment_transformedModel (t : O → ℝ) (a : A) :
    (transformedModel M lam).payment t a = M.payment t a := rfl
theorem agentUtility_transformedModel (t : O → ℝ) (a : A) :
    (transformedModel M lam).agentUtility t a = M.agentUtility t a := rfl
theorem bestResponse_transformedModel_iff {t : O → ℝ} {a : A} :
    (transformedModel M lam).BestResponse t a ↔ M.BestResponse t a := Iff.rfl
theorem participates_transformedModel_iff {u : ℝ} {t : O → ℝ} {a : A} :
    (transformedModel M lam).Participates u t a ↔ M.Participates u t a := Iff.rfl
theorem strictlyImplements_transformedModel_iff {t : O → ℝ} {a : A} :
    (transformedModel M lam).StrictlyImplements t a ↔ M.StrictlyImplements t a := Iff.rfl
theorem expReward_transformedModel (a : A) :
    expReward (transformedModel M lam) a = expTransfer M lam a := rfl

theorem payment_curvedWage (α : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a := by
  rw [curvedWage_eq_linearWage, ← payment_transformedModel M lam, payment_linearWage]; rfl

theorem bestResponse_curvedWage_iff {α : ℝ} {a : A} :
    M.BestResponse (curvedWage M α lam) a ↔
      ∀ b, α * expTransfer M lam b - M.cost b ≤ α * expTransfer M lam a - M.cost a :=
  bestResponse_linearWage_iff (M := transformedModel M lam)

theorem mem_curvatureSet_iff_zero_mem_transformedModel {a : A} :
    lam ∈ curvatureSet M a ↔ (0 : ℝ) ∈ curvatureSet (transformedModel M lam) a := by
  simp only [curvatureSet, Set.mem_ofPred_eq]
  refine exists_congr fun α => and_congr_right fun _ => ?_
  have : curvedWage (transformedModel M lam) α 0 = curvedWage M α lam := by
    funext j; simp [curvedWage, curvedTransform, transformedModel]
  rw [this]; rfl

/-- `prop_carry_c`, first conjunct, by Stage B on `G_λ` (no hypothesis). -/
theorem expTransfer_le_of_bestResponse_curvedWage {α α' : ℝ} (h : α < α') {a a' : A}
    (ha : M.BestResponse (curvedWage M α lam) a) (ha' : M.BestResponse (curvedWage M α' lam) a') :
    expTransfer M lam a ≤ expTransfer M lam a' :=
  expReward_le_of_bestResponse_linearWage (M := transformedModel M lam) h ha ha'

end Transformed

theorem sec4 : sec4_reduction := by
  intro A O _ _ M _ α lam a
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Model.profit, payment_curvedWage, expReward]
  · rw [profit_linearWage]; rfl

/-- Translation identity for all reals (prop_phi_f without `0 ≤ y`). -/
theorem curvedTransform_add (lam y s : ℝ) :
    curvedTransform lam (y + s) =
      curvedTransform lam s + Real.exp (lam * s) * curvedTransform lam y := by
  by_cases h : lam = 0
  · simp [curvedTransform, h]; ring
  · simp only [curvedTransform, h, ite_false]
    rw [mul_add, Real.exp_add]
    field_simp
    ring

theorem curvedTransform_neg_right (lam y : ℝ) :
    curvedTransform lam (-y) = -curvedTransform (-lam) y := by
  by_cases h : lam = 0
  · simp [curvedTransform, h]
  · have h' : -lam ≠ 0 := neg_ne_zero.2 h
    simp only [curvedTransform, h, h', ite_false]
    rw [show lam * -y = -lam * y by ring]
    field_simp

/-- Convexity of a finite supremum of convex functions. -/
theorem convexOn_ciSup {ι : Type*} [Finite ι] [Nonempty ι] {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hs : Convex ℝ s) (hf : ∀ i, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x => ⨆ i, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ciSup_le fun i => ?_⟩
  calc f i (a • x + b • y) ≤ a • f i x + b • f i y := (hf i).2 hx hy ha hb hab
    _ ≤ a • (⨆ i, f i x) + b • (⨆ i, f i y) := by
      simp only [smul_eq_mul]
      gcongr
      · exact le_ciSup (f := fun i => f i x) (Finite.bddAbove_range _) i
      · exact le_ciSup (f := fun i => f i y) (Finite.bddAbove_range _) i

end CurvedContracts.BpB
