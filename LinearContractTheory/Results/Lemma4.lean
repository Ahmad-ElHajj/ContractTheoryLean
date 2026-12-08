/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Observation6
public import LinearContractTheory.Results.Corollary2

/-!
# DRT Lemma 4: the telescoping welfare bound (§5.1)

Blueprint: `blueprint/Lemma4.md`.
The statement is identical to `lemma4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 4.** For every `k ≤ N`: `R_k − c_k ≤ ∑_{i ≤ k} (1 − α_{i−1,i}) R_i`. -/
theorem lemma4 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {k : ℕ} (hk : k < N M) :
    welfare M (e k) ≤
      ∑ i ∈ Finset.range (k + 1), (1 - chainShare M e i) * expReward M (e i) := by
  induction k with
  | zero =>
    -- `R₀ − c₀ ≤ (1 − c₀ / R₀) R₀`: equality if `R₀ > 0`, and `−c₀ ≤ 0` if `R₀ = 0`.
    simp only [zero_add, Finset.sum_range_one, chainShare, ↓reduceIte, welfare]
    rcases (hM.expReward_nonneg (e 0)).eq_or_lt with h | h
    · rw [← h]; simp [M.cost_nonneg]
    · rw [sub_mul, one_mul, div_mul_cancel₀ _ h.ne']
  | succ k ih =>
    -- Add Observation 6 for `a_{k+1}, a_k` (inequality (4)) to the induction hypothesis (3).
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have hR : expReward M (e k) < expReward M (e (k + 1)) :=
      he.1 (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hk) (by omega)
    have h2 := observation6 M hM hR (corollary2 M hM he hk)
    have hc : chainShare M e (k + 1) = indiffShare M (e k) (e (k + 1)) := by
      simp [chainShare]
    rw [hc]
    linarith

end

end LinearContractTheory
