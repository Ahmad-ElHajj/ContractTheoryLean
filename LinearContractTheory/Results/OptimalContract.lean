/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT §2 and App. A.3: optimal contracts exist, with at most n − 1 positive payments

Blueprint: `blueprint/OptimalContract.md`.
The statements are identical to `optimalContract_exists`, `optimalContract_exists_sparse` in
`Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §2, "Optimal contracts and LPs": an optimal contract exists, and it can be taken to be a
minimum-payment contract (LP (11)) for the action it implements. -/
theorem optimalContract_exists (hM : IsSetting M) :
    ∃ a t, M.IsMinPay 0 t a ∧ Implements M t a ∧ IsOptimalContract M t := by
  sorry

end

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §2 and App. A.3: some optimal contract has at most `n − 1` positive payments. -/
theorem optimalContract_exists_sparse (hM : IsSetting M) :
    ∃ t, IsOptimalContract M t ∧ Set.ncard {o | 0 < t o} ≤ Fintype.card A - 1 := by
  sorry

end

end LinearContractTheory
