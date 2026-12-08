/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT Lemma 2: linear implementability is the upper envelope (§3)

Blueprint: `blueprint/Lemma2.md`.
The statement is identical to `lemma2` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Lemma2

variable {A O : Type*} [Fintype O] {M : Model A O}

/-- Lemma 2 under A2 only, for every `α ≤ 1` (no nonnegativity, A1 or A3): the linear contract
`α` implements `a` iff `a` is on the upper envelope at `α`. -/
theorem implements_linearWage_iff_onUpperEnvelope_of_le_one
    (h2 : UniqueWelfareMaximizer (expReward M) M.cost) {α : ℝ} (hα : α ≤ 1) (a : A) :
    Implements M (linearWage M α) a ↔ OnUpperEnvelope (expReward M) M.cost α a := by
  rcases hα.lt_or_eq with hα | rfl
  · exact implements_linearWage_iff_onUpperEnvelope hα
  · rw [implements_linearWage_one_iff]
    simp only [OnUpperEnvelope, one_mul, welfare]
    refine ⟨fun ⟨hmax, hnn⟩ => ⟨hnn, hmax, fun b hb => ?_⟩, fun ⟨hnn, hmax, _⟩ => ⟨hmax, hnn⟩⟩
    have hba : b = a := h2.unique (fun c => hb ▸ hmax c) hmax
    rw [hba]

end Lemma2

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 2.** For every `α ∈ [0, 1]`, the linear-implementability mapping and the
upper-envelope mapping agree: `a(α) = u(α)`. -/
theorem lemma2 (hM : IsSetting M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    Implements M (linearWage M α) a ↔ OnUpperEnvelope (expReward M) M.cost α a := by
  exact Lemma2.implements_linearWage_iff_onUpperEnvelope_of_le_one hM.2.2.1 hα.2 a

end

end LinearContractTheory
