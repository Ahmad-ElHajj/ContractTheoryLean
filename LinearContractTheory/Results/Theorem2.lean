/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.LinImplEnum
public import LinearContractTheory.Results.Corollary1
public import LinearContractTheory.Results.Corollary3
public import LinearContractTheory.Results.Lemma4
public import LinearContractTheory.Results.Lemma5

/-!
# DRT Theorem 2: linear contracts lose at most a factor N (§5.1)

Blueprint: `blueprint/Theorem2.md`.
The statements are identical to `theorem2`, `theorem2_welfare` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Theorem2

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §3: `α_i` implements `a_i`, i.e. the minimal share of `e i` is attained. This follows
from Corollary 1 at `α := α_i`. -/
theorem implements_minShare (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) : Implements M (linearWage M (minShare M (e i))) (e i) := by
  have hmem := he.mem_linImpl hi
  have hI := minShare_mem_Icc hmem
  obtain ⟨α₀, hα₀, h₀⟩ := hmem
  have c := corollary1 M hM he hi hI
  rcases Nat.lt_or_ge (i + 1) (N M) with h | h
  · -- `α_i ≤ α₀ < α_{i+1}` for any share `α₀` implementing `a_i`.
    have c₀ := ((corollary1 M hM he hi hα₀).1 h).1 h₀
    exact (c.1 h).2 ⟨le_rfl, c₀.1.trans_lt c₀.2⟩
  · exact (c.2 (by omega)).2 le_rfl

/-- DRT chain (5) from the second step on: `R_N − c_N ≤ ∑_{i ≤ N} (1 − α_i) R_i ≤ N · ALG`. -/
theorem welfare_top_le (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) :
    welfare M (e (N M - 1)) ≤ N M * ALG M := by
  have hN := N_pos hM
  have h4 := lemma4 M hM he (show N M - 1 < N M by omega)
  rw [show N M - 1 + 1 = N M by omega] at h4
  refine h4.trans ?_
  calc ∑ i ∈ Finset.range (N M), (1 - chainShare M e i) * expReward M (e i)
      ≤ ∑ _i ∈ Finset.range (N M), ALG M := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        -- `(1 − α_{i−1,i}) R_i = (1 − α_i) R_i` is the payoff of `α_i`, which is at most `ALG`.
        rw [← corollary3 M hM he hi, ← profit_linearWage,
          ← payoff_eq (implements_minShare M hM he hi)]
        exact payoff_le_ALG (minShare_mem_Icc (he.mem_linImpl hi)).1
    _ = N M * ALG M := by simp

end Theorem2

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **DRT Theorem 2.** Linear contracts lose at most a factor `N ≤ n`: `OPT ≤ N · ALG`. -/
theorem theorem2 (hM : IsSetting M) : OPT M ≤ N M * ALG M ∧ N M ≤ Fintype.card A := by
  obtain ⟨e, he⟩ := exists_linImplEnum M hM
  exact ⟨(lemma5 M hM he).2.trans (Theorem2.welfare_top_le M hM he), N_le_card M⟩

end

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **DRT Theorem 2, welfare version** (§1.1, §5): the bound holds even against the welfare
of every action. -/
theorem theorem2_welfare (hM : IsSetting M) (a : A) : welfare M a ≤ N M * ALG M := by
  obtain ⟨e, he⟩ := exists_linImplEnum M hM
  exact ((lemma5 M hM he).1 a).trans (Theorem2.welfare_top_le M hM he)

end

end LinearContractTheory
