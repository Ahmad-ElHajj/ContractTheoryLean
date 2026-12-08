/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Lemma 5: OPT is at most the top linearly implementable welfare (§5.1)

Blueprint: `blueprint/Lemma5.md`.
The statement is identical to `lemma5` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 5.** The top linearly implementable action `a_N` maximizes welfare, and
`OPT ≤ R_N − c_N`. -/
theorem lemma5 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) :
    (∀ a, welfare M a ≤ welfare M (e (N M - 1))) ∧ OPT M ≤ welfare M (e (N M - 1)) := by
  sorry

end

end LinearContractTheory
