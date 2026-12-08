/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT Observation 2: a linear contract implements at most one action (§3)

Blueprint: `blueprint/Observation2.md`.
The statement is identical to `observation2` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Observation2

variable {A O : Type*} [Fintype O] {M : Model A O}

/-- Observation 2 under A1 and A2 only (no nonnegativity, no A3, any real `α`): a linear contract
implements at most one action. -/
theorem eq_of_implements_linearWage (h1 : NoDominatedActions (expReward M) M.cost)
    (h2 : UniqueWelfareMaximizer (expReward M) M.cost) {α : ℝ} {a b : A}
    (ha : Implements M (linearWage M α) a) (hb : Implements M (linearWage M α) b) : a = b := by
  by_cases hα : α = 1
  · subst hα
    rw [implements_linearWage_one_iff] at ha hb
    exact h2.unique (fun c => by simpa [welfare] using ha.1 c)
      (fun c => by simpa [welfare] using hb.1 c)
  · have h := profit_eq_of_implements ha hb
    rw [profit_linearWage, profit_linearWage] at h
    exact h1.1 (mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hα)) h)

end Observation2

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Observation 2.** Under A1–A3, a linear contract implements at most one action. -/
theorem observation2 (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α) {a b : A}
    (ha : Implements M (linearWage M α) a) (hb : Implements M (linearWage M α) b) : a = b := by
  exact Observation2.eq_of_implements_linearWage hM.2.1 hM.2.2.1 ha hb

end

namespace Observation2

variable {A O : Type*} [Fintype A] [Fintype O] {M : Model A O}

/-- Under A1–A3, every linear contract with `α ≥ 0` implements exactly one action. -/
theorem existsUnique_implements_linearWage (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α) :
    ∃! a, Implements M (linearWage M α) a := by
  obtain ⟨a, ha⟩ := exists_implements hM.2.2.2 (limitedLiability_linearWage M hα hM.1)
  exact ⟨a, ha, fun b hb => observation2 M hM hα hb ha⟩

/-- Under A1–A3, every linear contract with `α ≥ 0` implements some action. -/
theorem exists_implements_linearWage (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α) :
    ∃ a, Implements M (linearWage M α) a :=
  exists_implements hM.2.2.2 (limitedLiability_linearWage M hα hM.1)

end Observation2

end LinearContractTheory
