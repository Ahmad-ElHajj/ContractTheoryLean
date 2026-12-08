/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Lemma 7: under MLRP the top action pays only for the top outcome (App. C)

Blueprint: `blueprint/Lemma7.md`.
The statement is identical to `lemma7` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]
variable [LinearOrder O] (M : Model A O)

/-- **Lemma 7.** Under MLRP, if the highest-cost action is implementable, some minimum-payment
contract implementing it pays only for the highest outcome. -/
theorem lemma7 (hM : IsOrderedSetting M) (hmlrp : MLRP M) {a : A}
    (htop : ∀ b, M.cost b ≤ M.cost a) (ha : M.WeaklyImplementable a) :
    ∃ t, M.IsMinPay 0 t a ∧ PaysOnlyTop t := by
  sorry

end

end LinearContractTheory
