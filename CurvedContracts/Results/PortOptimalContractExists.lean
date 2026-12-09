/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Results.MlrpGap
public import CurvedContracts.Results.PortLemma7
public import LinearContractTheory.Results.Example2

/-!
# Port of DRT §2, "an optimal contract exists"

Source: DRT §2 and App. A.3, "an optimal contract exists, and it is a min-pay contract" (PORTING #4,
group G2).
Blueprint: `blueprint/curved/PortOptimalContractExists.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_optimalContract_exists_a`: true (PORTING).
* `port_optimalContract_exists_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortOptimalContractExists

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

theorem isMLRPSetting_X2M : IsMLRPSetting PortLemma7.X2M := by
  refine ⟨PortLemma7.X2M_ordered, fun i j hij => ?_, PortLemma7.X2M_mlrp⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · exact absurd hij (lt_irrefl _)
    · simp [PortLemma7.X2M_reward]
  · exact absurd hij (not_lt.2 (Fin.le_last j))

/-- On X2, `CUR ≥ 5/3`: curved contracts approach the bonus `(0, 4/3)` as `λ → ∞`
(`MlrpGap.profit_le_CUR_of_bestResponse_top`). -/
theorem le_CUR_X2M : 5 / 3 ≤ CUR PortLemma7.X2M := by
  obtain ⟨himp, hpay, -⟩ := example2 _ isExample2_X2M
  have h := MlrpGap.profit_le_CUR_of_bestResponse_top isMLRPSetting_X2M (top := 1)
    (fun b => by fin_cases b <;> norm_num [PortLemma7.X2M_cost])
    (fun o => by fin_cases o <;> norm_num) himp.1.1
  rw [← payoff_eq himp, hpay] at h
  exact h

end PortOptimalContractExists

/-- **Port of DRT §2, "an optimal contract exists, and it is a min-pay contract" (fixed λ;
attained).** (PORTING #4(a); orchestrator decision 5.) For every curvature `λ`, some curved
contract `(α, λ)`, `α ≥ 0`, implements an action `a` at the minimal payment `P_a(λ)`
(`minCurvedPayment`) and attains the best payoff `CURat λ` of curvature `λ`. Both ports of this
row are attainment claims: this one at a fixed curvature, `port_optimalContract_exists_b` over
all curvatures (neither is a supremum reading). -/
def port_optimalContract_exists_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    ∃ (a : A) (α : ℝ), 0 ≤ α ∧ Implements M (curvedWage M α lam) a ∧
      α * expTransfer M lam a = minCurvedPayment M lam a ∧
      payoff M (curvedWage M α lam) = CURat M lam

theorem port_optimalContract_exists_a_verdict : port_optimalContract_exists_a := by
  -- Take a maximizer `α` of the payoff at curvature `λ` (`exists_isGreatest_payoff_curvedWage`)
  -- and an action `a` it implements. If `a`'s least share `ℓ` were below `α` with `Φ_a > 0`, the
  -- contract `(ℓ, λ)` would earn at least `R_a − ℓ Φ_a > R_a − α Φ_a`, contradicting maximality.
  intro A O _ _ M hM lam
  have hr := hM.1
  obtain ⟨α, hα, hmax⟩ := exists_isGreatest_payoff_curvedWage hr hM.hasZeroCostAction lam
  obtain ⟨a, ha⟩ := exists_implements_curvedWage hM hα lam
  have hpay : payoff M (curvedWage M α lam) = expReward M a - α * expTransfer M lam a :=
    payoff_curvedWage_of_implements ha
  have hmem : lam ∈ curvatureSet M a := ⟨α, hα, ha.1.1⟩
  obtain ⟨⟨hℓ0, hℓbr⟩, hℓle⟩ := isLeast_minCurvedShare M hmem
  have hℓα : minCurvedShare M lam a ≤ α := hℓle ⟨hα, ha.1.1⟩
  refine ⟨a, α, hα, ha, ?_, ?_⟩
  · rw [minCurvedPayment_eq M hr hmem]
    rcases (expTransfer_nonneg M hr lam a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have h1 := profit_le_payoff_curvedWage M lam hM hℓ0 hℓbr
      have h2 := hmax _ hℓ0
      rw [hpay] at h2
      have h3 : α * expTransfer M lam a ≤ minCurvedShare M lam a * expTransfer M lam a := by
        linarith
      rw [le_antisymm hℓα (le_of_mul_le_mul_right h3 hpos)]
  · refine le_antisymm (payoff_le_CURat M lam hα) ((isLUB_CURat M lam).2 ?_)
    rintro _ ⟨β, hβ, rfl⟩
    exact hmax β hβ

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): `CUR = 5/3` is not attained.
/-- **Port of DRT §2, "an optimal contract exists, and it is a min-pay contract" (sup over λ;
attained).** (PORTING #4(b); orchestrator decision 5.) Some curved contract `(α, λ)`, `α ≥ 0`,
implements an action `a` at the least payment of all curved contracts making `a` a best
response, and attains `CUR`. -/
def port_optimalContract_exists_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∃ (a : A) (α lam : ℝ), 0 ≤ α ∧ Implements M (curvedWage M α lam) a ∧
      M.payment (curvedWage M α lam) a =
        sInf {M.payment (curvedWage M β l) a |
          (β : ℝ) (l : ℝ) (_ : 0 ≤ β ∧ M.BestResponse (curvedWage M β l) a)} ∧
      payoff M (curvedWage M α lam) = CUR M

theorem port_optimalContract_exists_b_verdict : ¬ port_optimalContract_exists_b := by
  -- Witness X2: every curved contract earns `< 5/3 ≤ CUR`, so `CUR` is not attained.
  intro h
  obtain ⟨a, α, lam, hα, -, -, hpay⟩ := h PortLemma7.X2M PortLemma7.X2M_ordered.1
  have h1 := PortOptimalContractExists.payoff_curvedWage_X2M_lt hα lam
  have h2 := PortOptimalContractExists.le_CUR_X2M
  linarith

end CurvedContracts
