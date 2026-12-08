/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 1: MLR implies FOSD, not conversely (§2)

Blueprint: `blueprint/Proposition1.md`.
The statements are identical to `proposition1`, `proposition1_converse_fails` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O]
variable [LinearOrder O]

/-- **Proposition 1** (MLR ⟹ FOSD). -/
theorem proposition1 (F G : StdSimplex ℝ O)
    (h : LikelihoodRatioMonotone F.weights G.weights) :
    FirstOrderDominates F.weights G.weights := by
  intro k
  classical
  have hF := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => k ≤ j) F.weights
  have hG := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => k ≤ j) G.weights
  rw [StdSimplex.total_of_fintype] at hF hG
  -- Cross-multiplied MLR summed over (lower tail) × (upper tail): `F(L) G(U) ≤ F(U) G(L)`.
  have key : (∑ j ∈ Finset.univ.filter (fun j => ¬ k ≤ j), F.weights j) *
      (∑ j ∈ Finset.univ.filter (fun j => k ≤ j), G.weights j) ≤
      (∑ j ∈ Finset.univ.filter (fun j => k ≤ j), F.weights j) *
      (∑ j ∈ Finset.univ.filter (fun j => ¬ k ≤ j), G.weights j) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun j' hj' => Finset.sum_le_sum fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj hj'
    have := h j j' (lt_of_lt_of_le hj hj')
    linarith
  set FU := ∑ j ∈ Finset.univ.filter (fun j => k ≤ j), F.weights j
  set GU := ∑ j ∈ Finset.univ.filter (fun j => k ≤ j), G.weights j
  have e1 : ∑ j ∈ Finset.univ.filter (fun j => ¬ k ≤ j), F.weights j = 1 - FU := by linarith
  have e2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ k ≤ j), G.weights j = 1 - GU := by linarith
  rw [e1, e2] at key
  nlinarith

end

section

variable {A O : Type*}

/-- **Proposition 1**, second part: the converse does not hold. -/
theorem proposition1_converse_fails :
    ∃ F G : StdSimplex ℝ (Fin 3),
      FirstOrderDominates F.weights G.weights ∧ ¬ LikelihoodRatioMonotone F.weights G.weights := by
  -- `F = (1/2, 0, 1/2)` dominates `G = (1/2, 1/2, 0)`, but `F₀ G₁ = 1/4 > 0 = F₁ G₀`.
  refine ⟨StdSimplex.duple 0 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
    StdSimplex.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [Finset.sum_filter, Fin.sum_univ_three, Finsupp.single_apply]
  · intro h
    have := h 0 1 (by decide)
    simp at this
    norm_num at this

end

end LinearContractTheory
