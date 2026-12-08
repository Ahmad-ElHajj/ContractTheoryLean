/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT Observation 3: indifference shares, and the example of App. D.1

Blueprint: `blueprint/Observation3.md`.
The statements are identical to `observation3`, `observation3_example` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Observation 3.** If `R_{a'} > R_a` and `c_{a'} > c_a`, the linear contract `α_{a,a'}` makes
the agent indifferent between `a` and `a'`. -/
theorem observation3 {a a' : A} (hR : expReward M a < expReward M a')
    (hc : M.cost a < M.cost a') :
    indiffShare M a a' * expReward M a - M.cost a =
      indiffShare M a a' * expReward M a' - M.cost a' := by
  have h : expReward M a' - expReward M a ≠ 0 := (sub_pos.2 hR).ne'
  unfold indiffShare
  field_simp
  ring

end

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT App. D.1, example for **Observation 3**: the indifference share `α_{a',a₂}` need not
incentivize `a'` or `a₂`. Here only `a₁` and `a₂` are linearly implementable, and the linear
contract `α_{a',a₂}` implements `a₁`. -/
theorem observation3_example (M : Model (Fin 3) (Fin 3)) (hM : IsObservation3Example M) :
    linImpl M = {0, 2} ∧ Implements M (linearWage M (indiffShare M 1 2)) 0 := by
  obtain ⟨hx, hlaw, hc⟩ := hM
  have hR : ∀ i, expReward M i = ![1, 3, 6] i := fun i => by
    rw [expReward_eq_of_law_eq_single (hlaw i), hx]
  have hind : indiffShare M 1 2 = 1 / 3 := by
    simp only [indiffShare, hR, hc]
    norm_num
  refine ⟨?_, ?_⟩
  · ext a
    simp only [linImpl, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases a
    · -- `a₁` is implemented by `α = 0`
      simp only [Fin.zero_eta, true_or, iff_true]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [implements_linearWage_iff]
      refine ⟨⟨fun b => ?_, fun b hb => ?_⟩, ?_⟩
      · fin_cases b <;> simp [hR, hc]
      · have h0 := hb 0
        fin_cases b <;> simp [hR, hc] at h0 ⊢ <;> linarith
      · simp [hR, hc]
    · -- `a'` is never a best response: it needs `α ≥ 1/2` against `a₁` and `α ≤ 1/3` against `a₂`
      refine ⟨fun ⟨α, hα, ha⟩ => ?_, fun h => ?_⟩
      · exfalso
        rw [implements_linearWage_iff] at ha
        have h0 := ha.1.1 0
        have h2 := ha.1.1 2
        simp [hR, hc] at h0 h2
        linarith
      · simp at h
    · -- `a₂` is implemented by `α = 1`
      simp only [Fin.reduceFinMk, Fin.isValue, or_true, iff_true]
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [implements_linearWage_iff]
      refine ⟨⟨fun b => ?_, fun b hb => ?_⟩, ?_⟩
      · fin_cases b <;> norm_num [hR, hc]
      · simp
      · norm_num [hR, hc]
  · -- at `α_{a',a₂} = 1/3` the agent's utilities are `(1/3, 0, 0)`
    rw [hind, implements_linearWage_iff]
    refine ⟨⟨fun b => ?_, fun b hb => ?_⟩, ?_⟩
    · fin_cases b <;> norm_num [hR, hc]
    · have h0 := hb 0
      fin_cases b <;> simp [hR, hc] at h0 ⊢ <;> linarith
    · simp [hR, hc]

end

end LinearContractTheory
