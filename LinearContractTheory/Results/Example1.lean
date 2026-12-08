/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 1: a non-monotone optimal contract (§1, App. A.1)

Blueprint: `blueprint/Example1.md`.
The statement is identical to `example1` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

private theorem ex1_payment (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) (t : Fin 6 → ℝ) :
    M.payment t 0 = 3/8 * t 0 + 3/8 * t 1 + 1/4 * t 2 ∧
    M.payment t 1 = 3/8 * t 1 + 3/8 * t 2 + 1/4 * t 3 ∧
    M.payment t 2 = 3/8 * t 2 + 3/8 * t 3 + 1/4 * t 4 ∧
    M.payment t 3 = 3/8 * t 3 + 3/8 * t 4 + 1/4 * t 5 := by
  obtain ⟨-, -, hw⟩ := hM
  simp only [Model.payment, expectedUtility, Fin.sum_univ_six, hw]
  norm_num

private theorem ex1_cert (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) (t : Fin 6 → ℝ)
    (ht : Model.LimitedLiability t) (hb : M.BestResponse t 2) :
    112/55 ≤ M.payment t 2 ∧
      (M.payment t 2 = 112/55 → t = ![0, 0, 8/55, 216/55, 112/55, 0]) := by
  obtain ⟨p0, p1, p2, p3⟩ := ex1_payment M hM t
  have hc := hM.2.1
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  simp only [Model.agentUtility, hc, p0, p1, p2, p3] at h0 h1 h3
  norm_num at h0 h1 h3
  have := ht 0; have := ht 1; have := ht 2; have := ht 3; have := ht 4; have := ht 5
  refine ⟨by rw [p2]; linarith, fun heq => ?_⟩
  rw [p2] at heq
  funext j
  fin_cases j <;> simp <;> linarith

private theorem ex1_R (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) :
    expReward M 0 = 161/80 ∧ expReward M 1 = 7/2 ∧ expReward M 2 = 399/80 ∧
      expReward M 3 = 407/80 := by
  obtain ⟨p0, p1, p2, p3⟩ := ex1_payment M hM M.reward
  simp only [expReward, p0, p1, p2, p3]
  simp only [hM.1]
  norm_num

private theorem ex1_U (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) (a : Fin 4) :
    M.agentUtility ![0, 0, 8/55, 216/55, 112/55, 0] a = 2/55 := by
  obtain ⟨p0, p1, p2, p3⟩ := ex1_payment M hM ![0, 0, 8/55, 216/55, 112/55, 0]
  fin_cases a <;> simp [Model.agentUtility, p0, p1, p2, p3, hM.2.1] <;> norm_num

private theorem ex1_impl (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) (a : Fin 4) :
    Implements M ![0, 0, 8/55, 216/55, 112/55, 0] a ↔ a = 2 := by
  have hU := ex1_U M hM
  have hbr : ∀ b, M.BestResponse ![0, 0, 8/55, 216/55, 112/55, 0] b := fun b j => by
    rw [hU, hU]
  obtain ⟨R0, R1, R2, R3⟩ := ex1_R M hM
  have hP : ∀ b, M.profit ![0, 0, 8/55, 216/55, 112/55, 0] b = welfare M b - 2/55 := by
    intro b; have := hU b; simp only [Model.agentUtility] at this
    simp only [Model.profit, welfare, expReward]; linarith
  have hW : ∀ b, welfare M b ≤ welfare M 2 ∧ (welfare M b = welfare M 2 → b = 2) := by
    intro b; fin_cases b <;> simp [welfare, R0, R1, R2, R3, hM.2.1] <;> norm_num
  constructor
  · rintro ⟨⟨-, hsel⟩, -⟩
    have := hsel 2 (hbr 2); rw [hP, hP] at this
    exact (hW a).2 (le_antisymm (hW a).1 (by linarith))
  · rintro rfl
    refine ⟨⟨hbr 2, fun j _ => ?_⟩, ?_⟩
    · rw [hP, hP]; linarith [(hW j).1]
    · show (0:ℝ) ≤ _; rw [hU]; norm_num

/-- **Example 1** (DRT §1 and App. A.1). The unique optimal contract is
`t = (0, 0, 8/55, 216/55, 112/55, 0)`, DRT's `t ≈ (0, 0, 0.15, 3.93, 2.04, 0)`; it implements
`a₃` and only `a₃`, with expected payment `112/55 ≈ 2.04` and payoff `2597/880 ≈ 2.95`, and
"all IC constraints in the LP are tight" (every action gives the agent `2/55`). "If the
payments are constrained to be monotone, or if the number of positive payments is constrained to
be `< 3`, then `a₃` can no longer be implemented for expected payment of merely `2.04`."

The exact values were computed by solving DRT's LP for each action in rational arithmetic. -/
theorem example1 (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) :
    OPT M = 2597 / 880 ∧
      (∀ t, IsOptimalContract M t ↔ t = ![0, 0, 8/55, 216/55, 112/55, 0]) ∧
      (∀ a, Implements M ![0, 0, 8/55, 216/55, 112/55, 0] a ↔ a = 2) ∧
      (∀ a, M.agentUtility ![0, 0, 8/55, 216/55, 112/55, 0] a = 2/55) ∧
      ∀ t, Model.LimitedLiability t → M.BestResponse t 2 →
        (Monotone t ∨ Set.ncard {o | 0 < t o} < 3) → 112 / 55 < M.payment t 2 := by
  obtain ⟨R0, R1, R2, R3⟩ := ex1_R M hM
  have hc := hM.2.1
  have hz : HasZeroCostAction M.cost := ⟨0, by simp [hc]⟩
  -- payoff of any LL contract, by implemented action
  have hpay : ∀ t, Model.LimitedLiability t → ∀ a, Implements M t a →
      payoff M t ≤ 2597/880 ∧ (payoff M t = 2597/880 → a = 2 ∧ M.payment t 2 = 112/55) := by
    intro t ht a ha
    rw [payoff_eq ha]
    by_cases h2 : a = 2
    · subst h2
      have := (ex1_cert M hM t ht ha.1.1).1
      have e : M.profit t 2 = expReward M 2 - M.payment t 2 := rfl
      rw [e, R2]
      exact ⟨by linarith, fun h => ⟨rfl, by linarith⟩⟩
    · have hw := profit_le_welfare ha
      have hW : welfare M a ≤ 2541/880 := by
        fin_cases a <;> simp_all [welfare] <;> norm_num
      exact ⟨by linarith, fun h => by linarith⟩
  have hstar : payoff M ![0, 0, 8/55, 216/55, 112/55, 0] = 2597/880 := by
    rw [payoff_eq ((ex1_impl M hM 2).2 rfl)]
    have := ex1_U M hM 2
    simp only [Model.agentUtility, hc] at this
    have e : M.profit ![0, 0, 8/55, 216/55, 112/55, 0] 2
        = expReward M 2 - M.payment ![0, 0, 8/55, 216/55, 112/55, 0] 2 := rfl
    rw [e, R2]; norm_num at this ⊢; linarith
  have hLL : Model.LimitedLiability ![(0:ℝ), 0, 8/55, 216/55, 112/55, 0] := by
    intro o; fin_cases o <;> simp <;> norm_num
  have hOPT : OPT M = 2597/880 := by
    refine (isLUB_OPT (M := M)).unique (IsGreatest.isLUB ⟨⟨_, hLL, hstar⟩, ?_⟩)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha⟩ := exists_implements hz ht
    exact (hpay t ht a ha).1
  refine ⟨hOPT, fun t => ⟨fun ⟨ht, hp⟩ => ?_, ?_⟩, ex1_impl M hM, ex1_U M hM, ?_⟩
  · obtain ⟨a, ha⟩ := exists_implements hz ht
    rw [hOPT] at hp
    obtain ⟨rfl, h2⟩ := (hpay t ht a ha).2 hp
    exact (ex1_cert M hM t ht ha.1.1).2 h2
  · rintro rfl; exact ⟨hLL, hstar.trans hOPT.symm⟩
  · intro t ht hb hshape
    obtain ⟨hle, heq⟩ := ex1_cert M hM t ht hb
    refine lt_of_le_of_ne hle fun h => ?_
    have := heq h.symm
    subst this
    rcases hshape with hmono | hcard
    · have := hmono (show (4 : Fin 6) ≤ 5 by decide)
      norm_num at this
    · have hsub : ((({2, 3, 4} : Finset (Fin 6)) : Set (Fin 6))) ⊆
          {o | 0 < (![0, 0, 8/55, 216/55, 112/55, 0] : Fin 6 → ℝ) o} := by
        intro o ho
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ho
        rcases ho with rfl | rfl | rfl <;> simp
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_coe_finset] at this
      have h3 : ({2, 3, 4} : Finset (Fin 6)).card = 3 := by decide
      omega

end

end LinearContractTheory
