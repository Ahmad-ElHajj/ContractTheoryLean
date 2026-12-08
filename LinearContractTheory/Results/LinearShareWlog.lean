/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT §3: the linear share α ≤ 1 is without loss of generality

Blueprint: `blueprint/LinearShareWlog.md`.
The statement is identical to `linearShare_le_one_wlog` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §3: "`α ≤ 1` is w.l.o.g. because the expected payoff to the principal would be negative
otherwise": `ALG` is the best payoff over `α ∈ [0, 1]`, and it is attained. -/
theorem linearShare_le_one_wlog (hM : IsSetting M) :
    ALG M = sSup {payoff M (linearWage M α) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, payoff M (linearWage M α) = ALG M := by
  sorry

end

end LinearContractTheory
