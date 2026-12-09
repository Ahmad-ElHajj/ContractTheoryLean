/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Results.PortLemma7
public import LinearContractTheory.Results.Example2
public import LinearContractTheory.Results.OptimalContract

/-!
# Port of DRT Proposition 5

Source: DRT Prop 5 (PORTING #43, group G2).
Blueprint: `blueprint/curved/PortProposition5.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition5_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_proposition5_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortProposition5

/-! ### Witness E5 (PAPER_ERRATA §5; not MLRP)

Outcomes `x = (0, 1, 2)`; action `0` is `½δ₀ + ½δ₂` with cost `0`, action `1` is `½δ₁ + ½δ₂` with
cost `1/4`. So `R = (1, 3/2)` and `W = (1, 5/4)`. The bonus `1/2` on the middle outcome extracts
the whole welfare of action `1`, so `OPT ≥ 5/4`. A curved contract pays `(0, αφ_λ(1), αφ_λ(2))`
with `φ_λ(1) < φ_λ(2)`: making action `1` a best response needs `αφ_λ(1) ≥ 1/2`, and then the
expected payment `α(φ_λ(1) + φ_λ(2))/2` is at least `1/2`, so `CUR ≤ 1`. -/

/-- Witness E5: `x = (0, 1, 2)`; action `0` is `½δ₀ + ½δ₂` (cost `0`), action `1` is `½δ₁ + ½δ₂`
(cost `1/4`). -/
noncomputable def E5 : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then
      mix (1 / 2) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)
    else mix (1 / 2) (by norm_num) (by norm_num) (StdSimplex.single 1) (StdSimplex.single 2)
  cost := ![0, 1 / 4]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 1, 2]

theorem E5_reward : E5.reward = ![0, 1, 2] := rfl
theorem E5_cost : E5.cost = ![0, 1 / 4] := rfl

theorem pay_E5 (w : Fin 3 → ℝ) :
    E5.payment w 0 = 1 / 2 * w 0 + 1 / 2 * w 2 ∧ E5.payment w 1 = 1 / 2 * w 1 + 1 / 2 * w 2 := by
  constructor
  · simp only [Model.payment, E5, ite_true, expectedUtility_mix, expectedUtility_single]
    norm_num
  · simp only [Model.payment, E5, one_ne_zero, ite_false, expectedUtility_mix,
      expectedUtility_single]
    norm_num

theorem expReward_E5 (a : Fin 2) : expReward E5 a = ![1, 3 / 2] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_E5 _).1, E5_reward]; norm_num
  · simp only [expReward]; rw [(pay_E5 _).2, E5_reward]; norm_num

theorem E5_setting : IsSetting E5 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [E5_reward]
  · intro a b hab
    rw [expReward_E5, expReward_E5] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num
  · intro a b hab
    rw [expReward_E5, expReward_E5] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num [E5_cost]
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> norm_num [expReward_E5, E5_cost]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [expReward_E5, E5_cost] at h1; norm_num at h1
      · rfl
  · exact ⟨0, by simp [E5_cost]⟩

/-- On E5, the bonus `1/2` on the middle outcome implements action `1` with profit `5/4`. -/
theorem OPT_E5_ge : 5 / 4 ≤ OPT E5 := by
  have hLL : Model.LimitedLiability (![0, 1 / 2, 0] : Fin 3 → ℝ) := by
    intro o; fin_cases o <;> norm_num
  have hBR : E5.BestResponse ![0, 1 / 2, 0] 1 := by
    intro j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Model.agentUtility, (pay_E5 _).1, (pay_E5 _).2, E5_cost]
      norm_num
    · exact le_rfl
  have h := profit_le_payoff ⟨0, by simp [E5_cost]⟩ hLL hBR
  have hp : E5.profit ![0, 1 / 2, 0] 1 = 5 / 4 := by
    simp only [Model.profit, (pay_E5 _).2, E5_reward]
    norm_num
  linarith [payoff_le_OPT (M := E5) hLL]

/-- On E5, every curved contract earns at most `1`. -/
theorem CUR_E5_le : CUR E5 ≤ 1 := by
  refine (isLUB_CUR E5).2 ?_
  rintro _ ⟨α, lam, hα, rfl⟩
  refine payoff_le_of_forall_implements zero_le_one fun a ha => ?_
  have h0 : curvedTransform lam 0 = 0 := curvedTransform_zero_right lam
  have h12 : curvedTransform lam 1 < curvedTransform lam 2 :=
    curvedTransform_strictMono lam (by norm_num)
  have h1 : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
  have hT0 : expTransfer E5 lam 0 = 1 / 2 * curvedTransform lam 2 := by
    rw [expTransfer, (pay_E5 _).1, E5_reward]; simp [h0]
  have hT1 : expTransfer E5 lam 1 =
      1 / 2 * curvedTransform lam 1 + 1 / 2 * curvedTransform lam 2 := by
    rw [expTransfer, (pay_E5 _).2, E5_reward]; simp
  rw [profit_curvedWage]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [expReward_E5, hT0]
    simp only [Matrix.cons_val_zero]
    nlinarith [mul_nonneg hα (h1.trans h12).le]
  · have hbr := ha.1.1 0
    rw [agentUtility_curvedWage, agentUtility_curvedWage, hT0, hT1, E5_cost] at hbr
    rw [expReward_E5, hT1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbr ⊢
    nlinarith [mul_le_mul_of_nonneg_left h12.le hα]

/-! ### Witness X2 (DRT Example 2): no curved contract is optimal

`PortLemma7.X2M`: `x = (1, 3)`, action `i` gives outcome `i` surely, `c = (0, 4/3)`. A curved
contract that makes action `1` a best response has `α > 0`, so it also pays `α φ_λ(1) > 0` at
`x = 1`; it earns strictly less than `OPT = 5/3`. -/

/-- On X2, every curved contract (`α ≥ 0`) earns strictly less than `5/3`. -/
theorem payoff_curvedWage_X2M_lt {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    payoff PortLemma7.X2M (curvedWage PortLemma7.X2M α lam) < 5 / 3 := by
  obtain ⟨a, ha⟩ := exists_implements_curvedWage PortLemma7.X2M_ordered.1 hα lam
  rw [payoff_eq ha, profit_curvedWage]
  have h1 := PortLemma7.curvedTransform_one_pos lam
  have hbr := ha.1.1 0
  rw [agentUtility_curvedWage, agentUtility_curvedWage] at hbr
  have hT : ∀ b : Fin 2, expTransfer PortLemma7.X2M lam b =
      curvedTransform lam (![1, 3] b) := fun b => by
    simp [expTransfer, PortLemma7.payment_X2M, PortLemma7.X2M_reward]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [hT, PortLemma7.expReward_X2M]
    simp only [Matrix.cons_val_zero]
    nlinarith [mul_nonneg hα h1.le]
  · rw [hT, hT, PortLemma7.X2M_cost] at hbr
    rw [hT, PortLemma7.expReward_X2M]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbr ⊢
    rcases hα.lt_or_eq with hpos | rfl
    · nlinarith [mul_pos hpos h1]
    · norm_num at hbr

theorem isExample2_X2M : IsExample2 PortLemma7.X2M := ⟨rfl, rfl, rfl, rfl⟩

theorem OPT_X2M : OPT PortLemma7.X2M = 5 / 3 := (example2 _ isExample2_X2M).2.2.1

/-- On X2, the contract `(0, 4/3)` is optimal and implements action `1`. -/
theorem isOptimalContract_X2M :
    IsOptimalContract PortLemma7.X2M ![0, 4 / 3] ∧ Implements PortLemma7.X2M ![0, 4 / 3] 1 := by
  obtain ⟨himp, hpay, hopt, -⟩ := example2 _ isExample2_X2M
  refine ⟨⟨fun o => ?_, hpay.trans hopt.symm⟩, himp⟩
  fin_cases o <;> norm_num

/-- On X2, no curved contract (`α ≥ 0`) is optimal. -/
theorem not_isOptimalContract_curvedWage_X2M {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    ¬ IsOptimalContract PortLemma7.X2M (curvedWage PortLemma7.X2M α lam) := by
  intro h
  have := payoff_curvedWage_X2M_lt hα lam
  rw [h.2, OPT_X2M] at this
  exact lt_irrefl _ this

end PortProposition5

-- EXPECTED FALSE: witness E5 (PORTING §4; the PAPER_ERRATA §5 instance, not MLRP): `OPT = 5/4`,
-- while `CUR ≤ MON = 1`.
/-- **Port of DRT Prop 5 (sup over λ; `CUR = OPT`).** (PORTING #43(a); orchestrator decision 5.)
With two actions, if an optimal contract implements the costly action `a₂`, curved contracts are
optimal in the limit: `CUR = OPT`. (DRT's optimal contract pays on one outcome only; curved
contracts approach paying on the top outcome only as `λ → ∞`.) -/
def port_proposition5_a : Prop :=
  ∀ {O : Type} [Fintype O] (M : Model (Fin 2) O), IsSetting M → M.cost 0 = 0 →
    (∃ t, IsOptimalContract M t ∧ Implements M t 1) → CUR M = OPT M

theorem port_proposition5_a_verdict : ¬ port_proposition5_a := by
  -- Witness E5: `CUR ≤ 1 < 5/4 ≤ OPT`, and every optimal contract implements action `1`.
  intro h
  have hset := PortProposition5.E5_setting
  obtain ⟨a, t, -, hta, htopt⟩ := optimalContract_exists PortProposition5.E5 hset
  have hOPT := PortProposition5.OPT_E5_ge
  have hCUR := PortProposition5.CUR_E5_le
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · -- an optimal contract implementing action `0` would earn at most `R_0 = 1`
    have hp := htopt.2
    rw [payoff_eq hta] at hp
    have hpay := PortProposition5.E5.payment_nonneg htopt.1 0
    have hR : expReward PortProposition5.E5 0 = 1 := by
      rw [PortProposition5.expReward_E5]; rfl
    have : PortProposition5.E5.profit t 0 = expReward PortProposition5.E5 0 -
        PortProposition5.E5.payment t 0 := rfl
    linarith
  · have := h PortProposition5.E5 hset (by simp [PortProposition5.E5_cost]) ⟨t, htopt, hta⟩
    linarith

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): `CUR = OPT = 5/3` is not attained.
/-- **Port of DRT Prop 5 (sup over λ; attained).** (PORTING #43(b); orchestrator decision 5.) With
two actions, if an optimal contract implements the costly action `a₂`, some curved contract
(`α ≥ 0`) is optimal and implements `a₂`. -/
def port_proposition5_b : Prop :=
  ∀ {O : Type} [Fintype O] (M : Model (Fin 2) O), IsSetting M → M.cost 0 = 0 →
    (∃ t, IsOptimalContract M t ∧ Implements M t 1) →
      ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam) ∧
        Implements M (curvedWage M α lam) 1

theorem port_proposition5_b_verdict : ¬ port_proposition5_b := by
  -- Witness X2: `(0, 4/3)` is optimal and implements action `1`, but every curved contract earns
  -- `< 5/3 = OPT`.
  intro h
  obtain ⟨α, lam, hα, hopt, -⟩ := h PortLemma7.X2M PortLemma7.X2M_ordered.1
    (by simp [PortLemma7.X2M_cost])
    ⟨_, PortProposition5.isOptimalContract_X2M.1, PortProposition5.isOptimalContract_X2M.2⟩
  exact PortProposition5.not_isOptimalContract_curvedWage_X2M hα lam hopt

end CurvedContracts
