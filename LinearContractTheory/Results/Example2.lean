/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 2: linear contracts can be suboptimal (§1)

Blueprint: `blueprint/Example2.md`.
The statement is identical to `example2` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **Example 2.** The contract `t = (0, 4/3)` implements `a₂` and is optimal, with payoff `5/3`;
the best linear contract earns `1` "regardless of which action is incentivized": `α = 0`
implements `a₁` and `α = 2/3` implements `a₂`, both with payoff `1`. -/
theorem example2 (M : Model (Fin 2) (Fin 2)) (hM : IsExample2 M) :
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ ALG M = 1 ∧
      Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧
      Implements M (linearWage M (2/3)) 1 ∧ payoff M (linearWage M (2/3)) = 1 := by
  obtain ⟨hx, h0, h1, hc⟩ := hM
  have pay : ∀ t : Fin 2 → ℝ, M.payment t 0 = t 0 ∧ M.payment t 1 = t 1 := fun t => by
    simp only [Model.payment, h0, h1, expectedUtility_single]; exact ⟨trivial, trivial⟩
  have hR0 : expReward M 0 = 1 := by simp [expReward, (pay _).1, hx]
  have hR1 : expReward M 1 = 3 := by simp [expReward, (pay _).2, hx]
  have hc0 : M.cost 0 = 0 := by simp [hc]
  have hc1 : M.cost 1 = 4/3 := by simp [hc]
  have hz : HasZeroCostAction M.cost := ⟨0, hc0⟩
  have hr : ∀ j, 0 ≤ M.reward j := by intro j; fin_cases j <;> simp [hx]
  -- generic: on Fin 2, BR/Selected reduce to two comparisons
  have U : ∀ t a, M.agentUtility t a = M.payment t a - M.cost a := fun _ _ => rfl
  have P : ∀ t a, M.profit t a = expReward M a - M.payment t a := fun _ _ => rfl
  have impl : ∀ t a, (∀ j, M.agentUtility t j ≤ M.agentUtility t a) →
      (∀ j, M.agentUtility t j = M.agentUtility t a → M.profit t j ≤ M.profit t a) →
      0 ≤ M.agentUtility t a → Implements M t a :=
    fun t a hbr hsel hir => ⟨⟨hbr, fun j hj => hsel j (le_antisymm (hbr j) (hj a))⟩, hir⟩
  -- (1),(2)
  have hT : Implements M ![0, 4/3] 1 := by
    apply impl <;> [intro j; intro j _; skip] <;> (try fin_cases j) <;>
      norm_num [U, P, (pay _).1, (pay _).2, hc0, hc1, hR0, hR1]
  have hTp : payoff M ![0, 4/3] = 5/3 := by
    rw [payoff_eq hT, P, hR1, (pay _).2]; norm_num
  -- (5),(6)
  have hL0 : Implements M (linearWage M 0) 0 := by
    refine impl _ _ (fun j => ?_) (fun j hj => ?_) ?_ <;> (try fin_cases j) <;>
      simp only [agentUtility_linearWage, profit_linearWage] at * <;>
      norm_num [hR0, hR1, hc0, hc1] at *
  have hL0p : payoff M (linearWage M 0) = 1 := by
    rw [payoff_eq hL0, profit_linearWage, hR0]; norm_num
  have hL1 : Implements M (linearWage M (2/3)) 1 := by
    refine impl _ _ (fun j => ?_) (fun j hj => ?_) ?_ <;> (try fin_cases j) <;>
      simp only [agentUtility_linearWage, profit_linearWage] at * <;>
      norm_num [hR0, hR1, hc0, hc1] at *
  have hL1p : payoff M (linearWage M (2/3)) = 1 := by
    rw [payoff_eq hL1, profit_linearWage, hR1]; norm_num
  -- (3) OPT
  have hOPT : OPT M = 5/3 := by
    refine (isLUB_OPT (M := M)).unique (IsGreatest.isLUB ⟨⟨_, ?_, hTp⟩, ?_⟩)
    · intro o; fin_cases o <;> norm_num
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha⟩ := exists_implements hz ht
    rw [payoff_eq ha]
    have := profit_le_welfare ha
    fin_cases a <;> simp_all [welfare] <;> linarith
  -- (4) ALG
  have hALG : ALG M = 1 := by
    refine (isLUB_ALG (M := M)).unique (IsGreatest.isLUB ⟨⟨0, le_rfl, hL0p⟩, ?_⟩)
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨a, ha⟩ := exists_implements hz (limitedLiability_linearWage M hα hr)
    rw [payoff_eq ha, profit_linearWage]
    have hbr := ha.1.1 0
    rw [agentUtility_linearWage, agentUtility_linearWage] at hbr
    fin_cases a
    · simp_all
    · simp_all; nlinarith
  exact ⟨hT, hTp, hOPT, hALG, hL0, hL0p, hL1, hL1p⟩

end

end LinearContractTheory
