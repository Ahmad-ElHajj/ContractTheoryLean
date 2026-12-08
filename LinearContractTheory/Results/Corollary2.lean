/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Corollary 2: welfare increases along I_N (§3)

Blueprint: `blueprint/Corollary2.md`.
The statement is identical to `corollary2` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Corollary 2.** Welfare increases along `I_N`: `R_i − c_i ≤ R_{i+1} − c_{i+1}`. -/
theorem corollary2 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i + 1 < N M) : welfare M (e i) ≤ welfare M (e (i + 1)) := by
  sorry

end

end LinearContractTheory
