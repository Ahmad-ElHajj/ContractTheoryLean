/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT §3: the linearly implementable actions can be indexed by expected reward

Blueprint: `blueprint/LinImplEnum.md`.
The statement is identical to `exists_linImplEnum` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §3: the linearly implementable actions can be indexed `a_1, …, a_N` by increasing
expected reward. -/
theorem exists_linImplEnum (hM : IsSetting M) : ∃ e, IsLinImplEnum M e := by
  sorry

end

end LinearContractTheory
