/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 7: two outcomes give a top-only optimal contract (App. C)

Blueprint: `blueprint/Proposition7.md`.
The statement is identical to `proposition7` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]
variable [LinearOrder O] (M : Model A O)

/-- **Proposition 7.** With `m = 2` outcomes, there is an optimal contract paying only for the
highest outcome. -/
theorem proposition7 (hM : IsOrderedSetting M) (hm : Fintype.card O = 2) :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  sorry

end

end LinearContractTheory
