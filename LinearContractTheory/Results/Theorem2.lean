/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Theorem 2: linear contracts lose at most a factor N (§5.1)

Blueprint: `blueprint/Theorem2.md`.
The statements are identical to `theorem2`, `theorem2_welfare` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **DRT Theorem 2.** Linear contracts lose at most a factor `N ≤ n`: `OPT ≤ N · ALG`. -/
theorem theorem2 (hM : IsSetting M) : OPT M ≤ N M * ALG M ∧ N M ≤ Fintype.card A := by
  sorry

end

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **DRT Theorem 2, welfare version** (§1.1, §5): the bound holds even against the welfare
of every action. -/
theorem theorem2_welfare (hM : IsSetting M) (a : A) : welfare M a ≤ N M * ALG M := by
  sorry

end

end LinearContractTheory
