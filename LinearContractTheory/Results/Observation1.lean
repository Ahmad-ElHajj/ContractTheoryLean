/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Observation 1: payoffs under a linear contract (§3)

Blueprint: `blueprint/Observation1.md`.
The statement is identical to `observation1` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Observation 1.** Under the linear contract `α`, the agent gets `α R_a − c_a` and the
principal gets `(1 − α) R_a`. -/
theorem observation1 (α : ℝ) (a : A) :
    M.agentUtility (linearWage M α) a = α * expReward M a - M.cost a ∧
      M.profit (linearWage M α) a = (1 - α) * expReward M a := by
  exact ⟨agentUtility_linearWage α a, profit_linearWage α a⟩

end

end LinearContractTheory
