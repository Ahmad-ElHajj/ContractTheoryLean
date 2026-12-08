/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Corollary 4: linear contracts depend only on (R, c) (§3)

Blueprint: `blueprint/Corollary4.md`.
The statement is identical to `corollary4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **Corollary 4.** Two settings whose actions correspond by a bijection `b` preserving expected
rewards and costs have the same linear implementability (`b (a(α)) = a'(α)`) and the same
principal payoff from every linear contract `α ∈ [0, 1]`. -/
theorem corollary4 {A' O' : Type*} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O') (hM : IsSetting M) (hM' : IsSetting M') (b : A ≃ A')
    (hR : ∀ a, expReward M' (b a) = expReward M a) (hc : ∀ a, M'.cost (b a) = M.cost a)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ a, Implements M (linearWage M α) a ↔ Implements M' (linearWage M' α) (b a)) ∧
      payoff M (linearWage M α) = payoff M' (linearWage M' α) := by
  sorry

end

end LinearContractTheory
