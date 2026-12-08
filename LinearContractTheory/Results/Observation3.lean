/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Observation 3: indifference shares, and the example of App. D.1

Blueprint: `blueprint/Observation3.md`.
The statements are identical to `observation3`, `observation3_example` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Observation 3.** If `R_{a'} > R_a` and `c_{a'} > c_a`, the linear contract `α_{a,a'}` makes
the agent indifferent between `a` and `a'`. -/
theorem observation3 {a a' : A} (hR : expReward M a < expReward M a')
    (hc : M.cost a < M.cost a') :
    indiffShare M a a' * expReward M a - M.cost a =
      indiffShare M a a' * expReward M a' - M.cost a' := by
  sorry

end

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT App. D.1, example for **Observation 3**: the indifference share `α_{a',a₂}` need not
incentivize `a'` or `a₂`. Here only `a₁` and `a₂` are linearly implementable, and the linear
contract `α_{a',a₂}` implements `a₁`. -/
theorem observation3_example (M : Model (Fin 3) (Fin 3)) (hM : IsObservation3Example M) :
    linImpl M = {0, 2} ∧ Implements M (linearWage M (indiffShare M 1 2)) 0 := by
  sorry

end

end LinearContractTheory
