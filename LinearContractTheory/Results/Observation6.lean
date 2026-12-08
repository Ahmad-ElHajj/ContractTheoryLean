/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Observation 6: welfare increments (§5.1)

Blueprint: `blueprint/Observation6.md`.
The statement is identical to `observation6` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Observation 6.** If `R_a > R_{a'}` and `R_a − c_a ≥ R_{a'} − c_{a'}`, then
`(R_a − c_a) − (R_{a'} − c_{a'}) ≤ (1 − α_{a',a}) R_a`. -/
theorem observation6 (hM : IsSetting M) {a a' : A} (hR : expReward M a' < expReward M a)
    (hW : welfare M a' ≤ welfare M a) :
    welfare M a - welfare M a' ≤ (1 - indiffShare M a' a) * expReward M a := by
  sorry

end

end LinearContractTheory
