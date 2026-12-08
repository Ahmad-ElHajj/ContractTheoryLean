/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 5: binomial distributions satisfy MLRP (App. B.1)

Blueprint: `blueprint/Example5.md`.
The statement is identical to `example5` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O] [LinearOrder O]

/-- **Example 5** (binomial distributions). If outcome `j` is the number of successes in `m − 1`
Bernoulli trials with success probability `p_a`, and costlier actions have higher `p_a`, MLRP
holds. -/
theorem example5 {m : ℕ} (M : Model A (Fin m)) (p : A → ℝ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hlaw : ∀ a (j : Fin m), (M.law a).weights j =
      (m - 1).choose j * p a ^ (j : ℕ) * (1 - p a) ^ (m - 1 - j))
    (hc : ∀ a a', M.cost a < M.cost a' → p a < p a') : MLRP M := by
  intro a a' hcost j j' hjj'
  have hpq := hc a a' hcost
  obtain ⟨hp0, hp1⟩ := hp a
  obtain ⟨hq0, hq1⟩ := hp a'
  rw [hlaw a, hlaw a, hlaw a', hlaw a']
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hjj')
  have hj'm := j'.isLt
  set e := m - 1 - (j' : ℕ) with he
  have h1 : m - 1 - (j : ℕ) = e + (d + 1) := by omega
  have h2 : (j' : ℕ) = j + (d + 1) := by omega
  rw [h1, h2]
  set P := p a
  set Q := p a'
  set K : ℝ := ((m - 1).choose j : ℝ) * ((m - 1).choose (j + (d + 1)) : ℝ) * Q ^ (j : ℕ) *
    P ^ (j : ℕ) * (1 - Q) ^ e * (1 - P) ^ e with hK
  have hL : ((m - 1).choose j : ℝ) * Q ^ (j : ℕ) * (1 - Q) ^ (e + (d + 1)) *
      (((m - 1).choose (j + (d + 1)) : ℝ) * P ^ ((j : ℕ) + (d + 1)) * (1 - P) ^ e) =
      K * ((1 - Q) * P) ^ (d + 1) := by
    rw [hK, pow_add, pow_add, mul_pow]; ring
  have hR : ((m - 1).choose (j + (d + 1)) : ℝ) * Q ^ ((j : ℕ) + (d + 1)) * (1 - Q) ^ e *
      (((m - 1).choose j : ℝ) * P ^ (j : ℕ) * (1 - P) ^ (e + (d + 1))) =
      K * (Q * (1 - P)) ^ (d + 1) := by
    rw [hK, pow_add, pow_add, mul_pow]; ring
  rw [hL, hR]
  have hK0 : 0 ≤ K := by
    have := sub_nonneg.2 hp1
    have := sub_nonneg.2 hq1
    positivity
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) hK0
  · exact mul_nonneg (sub_nonneg.2 hq1) hp0
  · nlinarith

end

end LinearContractTheory
