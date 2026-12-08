/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Lemma 2: linear implementability is the upper envelope (§3)

Blueprint: `blueprint/Lemma2.md`.
The statement is identical to `lemma2` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 2.** For every `α ∈ [0, 1]`, the linear-implementability mapping and the
upper-envelope mapping agree: `a(α) = u(α)`. -/
theorem lemma2 (hM : IsSetting M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    Implements M (linearWage M α) a ↔ OnUpperEnvelope (expReward M) M.cost α a := by
  sorry

end

end LinearContractTheory
