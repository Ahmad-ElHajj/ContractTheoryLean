/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 6: MLRP and CDFP give a top-only optimal contract (App. C)

Blueprint: `blueprint/Proposition6.md`.
The statement is identical to `proposition6` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]
variable [LinearOrder O] (M : Model A O)

/-- **Proposition 6.** Under MLRP, if some action satisfying CDFP is implemented by an optimal
contract, there is an optimal contract paying only for the highest outcome. -/
theorem proposition6 (hM : IsOrderedSetting M) (hmlrp : MLRP M)
    (hcdfp : ∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  sorry

end

end LinearContractTheory
