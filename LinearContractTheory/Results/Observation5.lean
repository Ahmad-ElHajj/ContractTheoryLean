/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Observation 5: affine contracts are dominated by linear ones (§4)

Blueprint: `blueprint/Observation5.md`.
The statement is identical to `observation5` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- **Observation 5.** For `α₀, α₁ ≥ 0` and any distributions, the affine contract `(α₀, α₁)`
pays the principal at most what the linear contract `α₁` does. -/
theorem observation5 (M : Model A O) (hM : IsSetting M) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁) : payoff M (affineWage M α₀ α₁) ≤ payoff M (linearWage M α₁) := by
  sorry

end

end LinearContractTheory
