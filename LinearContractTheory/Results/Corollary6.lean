/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Results.Theorem3

/-!
# DRT Corollary 6: the Ω(log H) lower bound (§5.2)

Blueprint: `blueprint/Corollary6.md`.
The statement is identical to `corollary6` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

open Theorem3

section

variable {A O : Type*}

/-- **DRT Corollary 6.** For every range `[1, H)` there is a setting with `n = ⌈log₂ H⌉` actions
and `n` outcomes, satisfying MLRP, with all expected rewards in `[1, H)`, where linear contracts
lose a factor of at least `n / 2 = Ω(log H)`. (DRT write `n = log H`; the ceiling matches their
`⌈log H⌉` buckets, one action per bucket.) -/
theorem corollary6 (H : ℝ) (hH : 1 < H) (n : ℕ) (hn : n = ⌈Real.logb 2 H⌉₊) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧
        (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < ALG M ∧ (n / 2) * ALG M ≤ OPT M := by
  have hlog : 0 < Real.logb 2 H := Real.logb_pos (by norm_num) hH
  have hn0 : 0 < n := hn ▸ Nat.ceil_pos.mpr hlog
  have hnlt : (n : ℝ) < Real.logb 2 H + 1 := hn ▸ Nat.ceil_lt_add_one hlog.le
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  push_cast at hnlt
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  have hALG := ALG_ladderModel_eq_one (k + 1) 0 hδ le_rfl 0 (by simp)
  obtain ⟨-, hpay⟩ := implements_top_ladderModel (k + 1) 0 hδ le_rfl (Fin.le_last (n := k))
  obtain ⟨hLL, -⟩ := single_top_limitedLiability_monotone (Fin.le_last (n := k))
    (ladderCost_nonneg hδ.1 hδ.2 le_rfl (Fin.last k : ℕ))
  have hOPT := hpay ▸ payoff_le_OPT (M := ladderModel (k + 1) 0 hδ le_rfl) hLL
  rw [Fin.val_last] at hOPT
  refine ⟨ladderModel (k + 1) 0 hδ le_rfl, isMLRPSetting_ladderModel (k + 1) hδ hn0,
    fun a => ?_, by rw [hALG]; exact one_pos, ?_⟩
  · rw [expReward_ladderModel, hinv]
    refine ⟨one_le_pow₀ (by norm_num), ?_⟩
    have ha : ((a : ℕ) : ℝ) < Real.logb 2 H := by
      have : ((a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
      linarith
    have := (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).mp ha
    rwa [Real.rpow_natCast] at this
  · rw [hALG, mul_one]
    push_cast
    linarith

end

end LinearContractTheory
