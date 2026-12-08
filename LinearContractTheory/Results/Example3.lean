/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 3: two outcomes satisfy MLRP (App. B.1)

Blueprint: `blueprint/Example3.md`.
The statement is identical to `example3` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O] [LinearOrder O]

/-- **Example 3** (two outcomes). With outcomes `ℓ < h`, if a higher cost means a higher expected
outcome, MLRP holds. -/
theorem example3 (M : Model A (Fin 2)) (hx : M.reward 0 < M.reward 1)
    (hc : ∀ a a', M.cost a < M.cost a' → expReward M a < expReward M a') : MLRP M := by
  intro a a' hcost j j' hjj'
  have hR := hc a a' hcost
  simp only [expReward, payment_fin_two] at hR
  have hpq : (M.law a).weights 1 < (M.law a').weights 1 := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.2 hx.le)]
  have hj : j = 0 := by omega
  have hj' : j' = 1 := by omega
  subst hj hj'
  have e := (M.law a).total_fin_two
  have e' := (M.law a').total_fin_two
  rw [show (M.law a).weights 0 = 1 - (M.law a).weights 1 by linarith,
    show (M.law a').weights 0 = 1 - (M.law a').weights 1 by linarith]
  nlinarith

end

end LinearContractTheory
