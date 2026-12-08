/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Results.Theorem3

/-!
# DRT Corollary 7: the Ω(log C) lower bound (§5.3, App. F.3)

Blueprint: `blueprint/Corollary7.md`.
The statement is identical to `corollary7` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

open Theorem3

section

variable {A O : Type*}

/-- **DRT Corollary 7.** For every range `[1, C)` with `log₂(2C) ≥ 3`, there is a setting with
`n = ⌊log₂(2C)⌋` actions and `n` outcomes, satisfying MLRP, with all costs in `[1, C)`, where
linear contracts lose a factor of at least `(n − 1)/2 = Ω(log C)`. (`1 < C` is part of "the range
`[1, C)`"; without it, Mathlib's `Real.logb` of a negative number would satisfy `hC`.)

DRT claim the factor `n/2`, but their construction (Theorem 3's with `ε = 1/2`) has costs
`c_1 = 0` and `c_2 = 1/2`, outside `[1, C)`. Shifting every cost up by `1` puts the costs in
`[1, C)` and lowers the bound to `(n − 1)/2`, which keeps the `Ω(log C)` claim. As in Theorem 5,
the settings satisfy A1–A2 but not A3. -/
theorem corollary7 (C : ℝ) (hC₁ : 1 < C) (hC : 3 ≤ Real.logb 2 (2 * C)) (n : ℕ)
    (hn : n = ⌊Real.logb 2 (2 * C)⌋₊) :
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < ALG M ∧ ((n - 1) / 2) * ALG M ≤ OPT M := by
  have hn3 : 3 ≤ n := hn ▸ Nat.le_floor (by exact_mod_cast hC)
  have hnle : (n : ℝ) ≤ Real.logb 2 (2 * C) := hn ▸ Nat.floor_le (by linarith)
  have h2n : (2 : ℝ) ^ n ≤ 2 * C := by
    have := (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mp hnle
    rwa [Real.rpow_natCast] at this
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2k : (2 : ℝ) ^ k ≤ C := by
    rw [pow_succ] at h2n
    linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  -- The ladder of Theorem 3 with `δ = 1/2` and every cost shifted up by `1`.
  have hALG := ALG_ladderModel_eq_one (k + 1) 1 hδ zero_le_one ⟨2, by omega⟩ (by norm_num)
  obtain ⟨-, hpay⟩ := implements_top_ladderModel (k + 1) 1 hδ zero_le_one (Fin.le_last (n := k))
  obtain ⟨hLL, -⟩ := single_top_limitedLiability_monotone (Fin.le_last (n := k))
    (ladderCost_nonneg hδ.1 hδ.2 zero_le_one (Fin.last k : ℕ))
  have hOPT := hpay ▸ payoff_le_OPT (M := ladderModel (k + 1) 1 hδ zero_le_one) hLL
  rw [Fin.val_last] at hOPT
  refine ⟨ladderModel (k + 1) 1 hδ zero_le_one,
    ⟨reward_nonneg_ladderModel (k + 1) 1 hδ zero_le_one,
      noDominatedActions_ladderModel (k + 1) 1 hδ zero_le_one,
      uniqueWelfareMaximizer_ladderModel (k + 1) 1 hδ zero_le_one (by omega), fun a => ?_⟩,
    strictMono_reward_ladderModel (k + 1) 1 hδ zero_le_one,
    everyOutcomeReachable_ladderModel (k + 1) 1 hδ zero_le_one,
    mlrp_ladderModel (k + 1) 1 hδ zero_le_one, by rw [hALG]; exact one_pos, ?_⟩
  · rw [cost_ladderModel]
    have hmono := (ladderCost_strictMono hδ.1 hδ.2 1).monotone
    refine ⟨?_, ?_⟩
    · have := hmono (Nat.zero_le a)
      rwa [ladderCost_zero] at this
    · have hle := hmono (Nat.lt_succ_iff.mp a.isLt)
      have htop : ladderCost (1 / 2) 1 k = 2 ^ k - k / 2 := by
        simp only [ladderCost, hinv]
        ring
      linarith
  · rw [hALG, mul_one]
    push_cast
    linarith

end

end LinearContractTheory
