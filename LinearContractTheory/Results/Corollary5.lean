/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Observation5

/-!
# DRT Corollary 5: linear contracts beat affine ones in the worst case (§4)

Blueprint: `blueprint/Corollary5.md`.
The statement is identical to `corollary5` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- **Corollary 5.** For every affine contract with `α₀, α₁ ≥ 0` there is a linear contract with
(weakly) higher worst-case payoff. -/
theorem corollary5 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁) :
    ∃ α ≥ 0, S.worstCase (S.affineContract α₀ α₁) ≤ S.worstCase (S.linearContract α) := by
  refine ⟨α₁, h₁, (S.isGLB_worstCase hS (S.linearContract α₁)).2 ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  calc S.worstCase (S.affineContract α₀ α₁)
      ≤ payoff (S.toModel G) (S.affineContract α₀ α₁) :=
        (S.isGLB_worstCase hS (S.affineContract α₀ α₁)).1 ⟨G, hG, rfl⟩
    _ ≤ payoff (S.toModel G) (S.linearContract α₁) :=
        observation5 (S.toModel G) (AmbiguousSetting.isSetting_toModel hS hG) h₀ h₁

end

end LinearContractTheory
