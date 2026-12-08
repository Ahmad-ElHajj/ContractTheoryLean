/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Lemma 6: at most n − 1 positive payments (App. A.3)

Blueprint: `blueprint/Lemma6.md`.
The statement is identical to `lemma6` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 6.** Every implementable action has a minimum-payment contract (up to tie-breaking,
as in LP (11)) with at most `n − 1` positive payments. -/
theorem lemma6 (hM : IsSetting M) (a : A) (ha : M.WeaklyImplementable a) :
    ∃ t, M.IsMinPay 0 t a ∧ Set.ncard {o | 0 < t o} ≤ Fintype.card A - 1 := by
  sorry

end

end LinearContractTheory
