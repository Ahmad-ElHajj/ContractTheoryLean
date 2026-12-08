/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT Observation 5: affine contracts are dominated by linear ones (§4)

Blueprint: `blueprint/Observation5.md`.
The statement is identical to `observation5` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- **Observation 5.** For `α₀, α₁ ≥ 0` and any distributions, the affine contract `(α₀, α₁)`
pays the principal at most what the linear contract `α₁` does. -/
theorem observation5 (M : Model A O) (hM : IsSetting M) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁) : payoff M (affineWage M α₀ α₁) ≤ payoff M (linearWage M α₁) := by
  obtain ⟨hr, -, -, hz⟩ := hM
  -- the affine contract pays the linear one plus the constant `α₀`
  have hpay : ∀ a, M.payment (affineWage M α₀ α₁) a = M.payment (linearWage M α₁) a + α₀ :=
    fun a => by rw [payment_affineWage, payment_linearWage, expReward]; ring
  -- the affine contract has limited liability, so it implements some `b`
  obtain ⟨b, hb⟩ := exists_implements (t := affineWage M α₀ α₁) hz
    (limitedLiability_affineWage M h₀ h₁ hr)
  -- `b` is also implemented by the linear contract `α₁`
  have hsel : M.Selected (linearWage M α₁) b := (selected_iff_of_payment_eq_add α₀ hpay).1 hb.1
  obtain ⟨z, hz⟩ := hz
  have hlin : Implements M (linearWage M α₁) b :=
    ⟨hsel, M.participates_of_zero_cost (limitedLiability_linearWage M h₁ hr) hz hsel.1⟩
  rw [payoff_eq hb, payoff_eq hlin, Model.profit, Model.profit, hpay]
  linarith

end

end LinearContractTheory
