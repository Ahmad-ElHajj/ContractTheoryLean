/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Theorem 2: linear contracts lose at most a factor `N` (§5.1)

Blueprint: `blueprint/Theorem2.md`. The statements are identical to `theorem2` and
`theorem2_welfare` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

variable {A O : Type*} [Fintype A] [Fintype O]

/-- **DRT Theorem 2, welfare version** (§1.1, §5): the bound holds even against the welfare
`R_a − c_a` of every action. -/
theorem theorem2_welfare (M : Model A O) (hM : IsSetting M) (a : A) :
    expReward M a - M.cost a ≤ N M * ALG M := by
  sorry

/-- **DRT Theorem 2.** Linear contracts lose at most a factor `N`: `OPT ≤ N · ALG`. (Stated
without division, which is what DRT's chain of inequalities (5) proves.) -/
theorem theorem2 (M : Model A O) (hM : IsSetting M) :
    OPT M ≤ N M * ALG M := by
  sorry

end LinearContractTheory
