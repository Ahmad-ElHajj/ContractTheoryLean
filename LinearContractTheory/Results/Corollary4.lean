/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT Corollary 4: linear contracts depend only on (R, c) (§3)

Blueprint: `blueprint/Corollary4.md`.
The statement is identical to `corollary4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Corollary4

variable {A O A' O' : Type*} [Fintype O] [Fintype O']

/-- Corollary 4 with no assumptions on the two models and any real `α`: if a bijection `b` of
actions preserves expected rewards and costs, then the linear contract `α` implements `a` in `M`
iff it implements `b a` in `M'`, and it gives the same payoff in both. -/
theorem linearWage_congr_equiv (M : Model A O) (M' : Model A' O') (b : A ≃ A')
    (hR : ∀ a, expReward M' (b a) = expReward M a) (hc : ∀ a, M'.cost (b a) = M.cost a)
    (α : ℝ) :
    (∀ a, Implements M (linearWage M α) a ↔ Implements M' (linearWage M' α) (b a)) ∧
      payoff M (linearWage M α) = payoff M' (linearWage M' α) := by
  have hc' : ∀ a, M.cost a = M'.cost (b a) := fun a => (hc a).symm
  have hR' : ∀ a, expReward M a = expReward M' (b a) := fun a => (hR a).symm
  have hp : ∀ a, M.payment (linearWage M α) a = M'.payment (linearWage M' α) (b a) := by
    intro a
    rw [payment_linearWage, payment_linearWage]
    exact congrArg (α * ·) (hR' a)
  exact ⟨implements_congr_equiv b hc' hR' hp, payoff_congr_equiv b hc' hR' hp⟩

end Corollary4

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
  exact Corollary4.linearWage_congr_equiv M M' b hR hc α

end

end LinearContractTheory
