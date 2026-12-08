/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Observation 4: payments under two-point distributions (§4)

Blueprint: `blueprint/Observation4.md`.
The statement is identical to `observation4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- **Observation 4.** If a distribution is supported on two outcomes `x ≠ x'` and has mean `R`,
the expected payment of `t` is `l(R)`, where `l` is the line through `(x, t(x))` and
`(x', t(x'))`. -/
theorem observation4 (x t : O → ℝ) (F : StdSimplex ℝ O) {o₁ o₂ : O} (hx : x o₁ ≠ x o₂)
    (hF : ∀ o, o ≠ o₁ → o ≠ o₂ → F.weights o = 0) :
    expectedUtility t F =
      t o₁ + (t o₂ - t o₁) / (x o₂ - x o₁) * (expectedUtility x F - x o₁) := by
  sorry

end

end LinearContractTheory
