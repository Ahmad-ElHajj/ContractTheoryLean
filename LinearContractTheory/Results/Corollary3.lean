/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Corollary 3: α_i = α_{i−1,i} (§3)

Blueprint: `blueprint/Corollary3.md`.
The statement is identical to `corollary3` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Corollary 3.** `α_i = α_{i−1,i}` for every `i` (and `α_1 = c_1 / R_1 = 0`). -/
theorem corollary3 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) : minShare M (e i) = chainShare M e i := by
  sorry

end

end LinearContractTheory
