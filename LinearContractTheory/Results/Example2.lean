/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 2: linear contracts can be suboptimal (§1)

Blueprint: `blueprint/Example2.md`.
The statement is identical to `example2` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **Example 2.** The contract `t = (0, 4/3)` implements `a₂` and is optimal, with payoff `5/3`;
the best linear contract earns `1` "regardless of which action is incentivized": `α = 0`
implements `a₁` and `α = 2/3` implements `a₂`, both with payoff `1`. -/
theorem example2 (M : Model (Fin 2) (Fin 2)) (hM : IsExample2 M) :
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ ALG M = 1 ∧
      Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧
      Implements M (linearWage M (2/3)) 1 ∧ payoff M (linearWage M (2/3)) = 1 := by
  sorry

end

end LinearContractTheory
