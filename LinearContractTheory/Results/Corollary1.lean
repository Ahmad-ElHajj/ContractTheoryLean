/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Corollary 1: the intervals of α implementing each action (§3)

Blueprint: `blueprint/Corollary1.md`.
The statement is identical to `corollary1` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Corollary 1.** Along the enumeration `a_1, …, a_N` of `I_N`: for `i < N`, `a(α) = a_i` iff
`α_i ≤ α < α_{i+1}`, and `a(α) = a_N` iff `α_N ≤ α ≤ 1`. -/
theorem corollary1 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (i + 1 < N M → (Implements M (linearWage M α) (e i) ↔
      minShare M (e i) ≤ α ∧ α < minShare M (e (i + 1)))) ∧
    (i + 1 = N M → (Implements M (linearWage M α) (e i) ↔ minShare M (e i) ≤ α)) := by
  sorry

end

end LinearContractTheory
