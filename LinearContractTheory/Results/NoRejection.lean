/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT §2: under A3 the agent never rejects a limited-liability contract

Blueprint: `blueprint/NoRejection.md`.
The statement is identical to `exists_implements_of_limitedLiability` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §2: under A3 the agent never rejects a limited-liability contract ("there is always an
individually rational choice of action"). -/
theorem exists_implements_of_limitedLiability (hM : IsSetting M) (t : O → ℝ)
    (ht : Model.LimitedLiability t) :
    ∃ a, Implements M t a := by
  exact exists_implements hM.2.2.2 ht

end

end LinearContractTheory
