/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 8: MLRP and increasing welfare give a top-only optimal contract (App. C)

Blueprint: `blueprint/Proposition8.md`.
The statement is identical to `proposition8` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]
variable [LinearOrder O] (M : Model A O)

/-- **Proposition 8.** Under MLRP, if welfare strictly increases with cost, there is an optimal
contract paying only for the highest outcome. -/
theorem proposition8 (hM : IsOrderedSetting M) (hmlrp : MLRP M)
    (hW : ∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  sorry

end

end LinearContractTheory
