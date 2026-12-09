/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Reduction

/-!
# main.tex Prop 11: common additive noise (§3)

Source: main.tex §3, Proposition 11.
Blueprint: `blueprint/curved/PropNoise.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_noise`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 11 (common additive noise).** If the reward of each action `a` is `Y_a + Z`,
with `Z ≥ 0` independent of the action (`noisyModel M ν z`), then
`Φ_{Y_a+Z}(λ) = M_Z(λ) Φ_{Y_a}(λ) + Φ_Z(λ)`. Therefore the `λ`-implementable actions are the same
with and without the noise; the implementing `α` is divided by `M_Z(λ)`; and the expected payment
increases by the lump sum `α(1 − M_Z(λ)⁻¹)/λ` (for `λ ≠ 0`, where this formula is defined). -/
def prop_noise : Prop :=
  ∀ {A O K : Type} [Fintype A] [Fintype O] [Fintype K] (M : Model A O), IsSetting M →
    ∀ (ν : StdSimplex ℝ K) (z : K → ℝ), (∀ k, 0 ≤ z k) →
      (∀ (lam : ℝ) (a : A),
        expTransfer (noisyModel M ν z) lam a =
          expectedUtility (fun k => Real.exp (lam * z k)) ν * expTransfer M lam a +
            expectedUtility (fun k => curvedTransform lam (z k)) ν) ∧
      (∀ (lam : ℝ) (a : A), lam ∈ curvatureSet (noisyModel M ν z) a ↔ lam ∈ curvatureSet M a) ∧
      (∀ (α lam : ℝ) (a : A),
        M.BestResponse (curvedWage M α lam) a ↔
          (noisyModel M ν z).BestResponse
            (curvedWage (noisyModel M ν z) (α / expectedUtility (fun k => Real.exp (lam * z k)) ν)
              lam) a) ∧
      ∀ (α lam : ℝ) (a : A), lam ≠ 0 →
        (noisyModel M ν z).payment
            (curvedWage (noisyModel M ν z) (α / expectedUtility (fun k => Real.exp (lam * z k)) ν)
              lam) a =
          M.payment (curvedWage M α lam) a +
            α * (1 - (expectedUtility (fun k => Real.exp (lam * z k)) ν)⁻¹) / lam

namespace PropNoise

variable {A O K : Type*} [Fintype O] [Fintype K]

/-- The weights of the product law. -/
theorem prodLaw_weights (μ : StdSimplex ℝ O) (ν : StdSimplex ℝ K) (p : O × K) :
    (prodLaw μ ν).weights p = μ.weights p.1 * ν.weights p.2 := by
  simp [prodLaw]

/-- **The transfer identity** `Φ_{Y+Z}(λ) = M_Z(λ) Φ_Y(λ) + Φ_Z(λ)`. -/
theorem expTransfer_noisyModel (M : Model A O) (ν : StdSimplex ℝ K) (z : K → ℝ) (lam : ℝ)
    (a : A) :
    expTransfer (noisyModel M ν z) lam a =
      expectedUtility (fun k => Real.exp (lam * z k)) ν * expTransfer M lam a +
        expectedUtility (fun k => curvedTransform lam (z k)) ν := by
  have hμ := (M.law a).total_of_fintype
  simp only [expTransfer, Model.payment, expectedUtility, noisyModel, prodLaw_weights,
    Fintype.sum_prod_type, curvedTransform_add, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [Finset.sum_comm, ← one_mul (∑ k, ν.weights k * curvedTransform lam (z k)), ← hμ,
      Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring

end PropNoise

theorem prop_noise_verdict : prop_noise := by
  intro A O K _ _ _ M _ ν z _
  have hT := PropNoise.expTransfer_noisyModel M ν z
  have hm : ∀ lam : ℝ, 0 < expectedUtility (fun k => Real.exp (lam * z k)) ν := fun lam =>
    expectedUtility_exp_pos (fun k => lam * z k) ν
  refine ⟨hT, fun lam a => ?_, fun α lam a => ?_, fun α lam a hl => ?_⟩
  · exact mem_curvatureSet_iff_of_expTransfer_eq M (M' := noisyModel M ν z) (hm lam)
      (fun _ => rfl) (fun b => hT lam b) a
  · exact (bestResponse_curvedWage_iff_of_expTransfer_eq M (M' := noisyModel M ν z) (hm lam)
      (fun _ => rfl) (fun b => hT lam b) α a).symm
  · rw [payment_curvedWage, payment_curvedWage, hT, expectedUtility_curvedTransform hl]
    have h1 := hm lam
    field_simp

end CurvedContracts
