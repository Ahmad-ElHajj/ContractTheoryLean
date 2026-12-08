/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 3: monotone implementability (App. A.2)

Blueprint: `blueprint/Proposition3.md`.
The statement is identical to `proposition3` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Proposition 3** (monotone implementability). An action is implementable by a monotone
contract (up to tie-breaking) iff no convex combination of the other actions has a first-order
stochastically dominating distribution at a lower cost. -/
theorem proposition3 [LinearOrder O] (a : A) :
    MonotonelyImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a := by
  sorry

end

end LinearContractTheory
