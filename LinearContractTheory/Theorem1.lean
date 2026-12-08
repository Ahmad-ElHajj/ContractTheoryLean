/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Theorem 1: robust optimality of linear contracts (§4)

Blueprint: `blueprint/Theorem1.md`. The statement is identical to `theorem1` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

variable {A O : Type*} [Fintype A] [Fintype O]

/-- **DRT Theorem 1** (robust optimality). In every ambiguous setting, an optimal linear contract
has maximum worst-case payoff among all limited-liability contracts. -/
theorem theorem1 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α : ℝ} (hα : S.IsOptimalLinear α)
    (t : O → ℝ) (ht : Model.LimitedLiability t) :
    S.worstCase t ≤ S.worstCase (S.linearContract α) := by
  sorry

end LinearContractTheory
