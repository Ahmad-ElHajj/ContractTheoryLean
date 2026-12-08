/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Corollary1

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
  have hN := N_pos hM
  have hlast : N M - 1 < N M := by omega
  -- By Corollary 1, `a(1) = a_N`: the linear contract with `α = 1` implements `e (N − 1)`.
  have h1 : Implements M (linearWage M 1) (e (N M - 1)) :=
    ((corollary1 M hM he hlast ⟨zero_le_one, le_rfl⟩).2 (by omega)).2
      (minShare_mem_Icc (he.mem_linImpl hlast)).2
  -- At `α = 1` the agent's utility is the welfare, so `a_N` maximizes welfare.
  have hW : ∀ a, welfare M a ≤ welfare M (e (N M - 1)) := (implements_linearWage_one_iff.1 h1).1
  exact ⟨hW, OPT_le_of_welfare_le hM.hasZeroCostAction hW⟩

end

end LinearContractTheory
