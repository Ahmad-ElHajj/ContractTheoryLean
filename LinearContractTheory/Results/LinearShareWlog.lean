/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT §3: the linear share α ≤ 1 is without loss of generality

Blueprint: `blueprint/LinearShareWlog.md`.
The statement is identical to `linearShare_le_one_wlog` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §3: "`α ≤ 1` is w.l.o.g. because the expected payoff to the principal would be negative
otherwise": `ALG` is the best payoff over `α ∈ [0, 1]`, and it is attained. -/
theorem linearShare_le_one_wlog (hM : IsSetting M) :
    ALG M = sSup {payoff M (linearWage M α) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, payoff M (linearWage M α) = ALG M := by
  obtain ⟨hr, -, -, ⟨z, hz⟩⟩ := hM
  have : Nonempty A := ⟨z⟩
  -- a best share `α₀ ∈ [0, 1]` against every best response at every `β ∈ [0, 1]`
  obtain ⟨α₀, hα₀, a, ha, hmax⟩ := exists_optimal_bounded_share M
  have hai : Implements M (linearWage M α₀) a :=
    ⟨ha, M.participates_of_zero_cost (limitedLiability_linearWage M hα₀.1 hr) hz ha.1⟩
  have hle : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      payoff M (linearWage M β) ≤ payoff M (linearWage M α₀) := by
    intro β hβ
    obtain ⟨b, hb⟩ := exists_implements ⟨z, hz⟩ (limitedLiability_linearWage M hβ.1 hr)
    rw [payoff_eq hb, payoff_eq hai]
    exact hmax β hβ b hb.1.1
  -- shares `β > 1` give a nonpositive payoff, below the payoff of `β = 0`
  have hle' : ∀ β, 0 ≤ β → payoff M (linearWage M β) ≤ payoff M (linearWage M α₀) := by
    intro β hβ
    rcases le_or_gt β 1 with h | h
    · exact hle β ⟨hβ, h⟩
    · calc payoff M (linearWage M β) ≤ 0 := payoff_linearWage_nonpos hr h.le
        _ ≤ payoff M (linearWage M 0) := payoff_linearWage_nonneg hr zero_le_one
        _ ≤ payoff M (linearWage M α₀) := hle 0 ⟨le_rfl, zero_le_one⟩
  have h₁ : IsGreatest {payoff M (linearWage M β) | (β : ℝ) (_ : 0 ≤ β)}
      (payoff M (linearWage M α₀)) :=
    ⟨⟨α₀, hα₀.1, rfl⟩, by rintro _ ⟨β, hβ, rfl⟩; exact hle' β hβ⟩
  have h₂ : IsGreatest {payoff M (linearWage M β) | (β : ℝ) (_ : β ∈ Set.Icc 0 1)}
      (payoff M (linearWage M α₀)) :=
    ⟨⟨α₀, hα₀, rfl⟩, by rintro _ ⟨β, hβ, rfl⟩; exact hle β hβ⟩
  have hALG : ALG M = payoff M (linearWage M α₀) := h₁.csSup_eq
  exact ⟨hALG.trans h₂.csSup_eq.symm, α₀, hα₀, hALG.symm⟩

end

end LinearContractTheory
