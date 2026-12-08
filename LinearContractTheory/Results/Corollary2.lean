/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Lemma1
public import LinearContractTheory.Results.Lemma2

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
  obtain ⟨α, hα, ha⟩ := he.mem_linImpl (Nat.lt_of_succ_lt hi)
  obtain ⟨α', hα', ha'⟩ := he.mem_linImpl hi
  -- `e i` is implemented at a strictly smaller share than `e (i + 1)`.
  have hlt : α < α' := by
    by_contra h
    have := expReward_le_of_implements_linearWage hM (not_lt.1 h) hα.2 ha' ha
    linarith [he.expReward_lt (Nat.lt_succ_self i) hi]
  -- Both are on the upper envelope (Lemma 2), so Lemma 1 compares their welfare.
  rcases (lemma1 M hM hα.1 hlt hα'.2 ((lemma2 M hM hα _).1 ha)).2 _
      ((lemma2 M hM hα' _).1 ha') with h | h
  · rw [h]
  · exact h.2.2

end

end LinearContractTheory
