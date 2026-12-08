/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Observation 2: a linear contract implements at most one action (§3)

Blueprint: `blueprint/Observation2.md`.
The statement is identical to `observation2` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Observation 2.** Under A1–A3, a linear contract implements at most one action. -/
theorem observation2 (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α) {a b : A}
    (ha : Implements M (linearWage M α) a) (hb : Implements M (linearWage M α) b) : a = b := by
  sorry

end

end LinearContractTheory
