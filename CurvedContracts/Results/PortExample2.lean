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

/-!
# Port of DRT Example 2

Source: DRT Ex 2 (PORTING #49, group G1).
Blueprint: `blueprint/curved/PortExample2.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_example2`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortExample2

open PortLemma7

/-! ### Witness X2 (DRT Example 2)

Every model satisfying `IsExample2` is `PortLemma7.X2M` (`x = (1, 3)`, action `i` gives outcome
`i` surely, `c = (0, 4/3)`). Write `φ_k = φ_λ(k)`. Curved contracts pay `α φ_1 > 0` at `x = 1`;
the agent's lines cross at `α_λ = (4/3)/(φ_3 − φ_1)`, and `φ_3 − φ_1 = φ_1 (e^{2λ} + e^λ)`. -/

theorem isExample2_X2M : IsExample2 X2M := ⟨rfl, rfl, rfl, rfl⟩

theorem eq_X2M {M : Model (Fin 2) (Fin 2)} (hM : IsExample2 M) : M = X2M := by
  obtain ⟨hx, h0, h1, hc⟩ := hM
  obtain ⟨law, cost, hcost, reward⟩ := M
  simp only at hx h0 h1 hc
  subst hx hc
  have hlaw : law = fun i => StdSimplex.single i := by
    funext i; fin_cases i
    · exact h0
    · exact h1
  subst hlaw
  rfl

theorem X2M_setting : IsSetting X2M := X2M_ordered.1

theorem expTransfer_X2M_zero (lam : ℝ) : expTransfer X2M lam 0 = curvedTransform lam 1 := by
  simp [expTransfer, payment_X2M, X2M_reward]

theorem expTransfer_X2M_one (lam : ℝ) : expTransfer X2M lam 1 = curvedTransform lam 3 := by
  simp [expTransfer, payment_X2M, X2M_reward]

theorem expReward_X2M_zero : expReward X2M 0 = 1 := by simp [expReward_X2M]
theorem expReward_X2M_one : expReward X2M 1 = 3 := by simp [expReward_X2M]

/-- `φ_λ(3) − φ_λ(1) = φ_λ(1) (e^{2λ} + e^λ)`. -/
theorem transfer_gap (lam : ℝ) :
    curvedTransform lam 3 - curvedTransform lam 1 =
      curvedTransform lam 1 * (Real.exp (2 * lam) + Real.exp lam) := by
  have h := curvedTransform_three_mul lam 1
  rw [mul_one, mul_one] at h
  rw [h, show 2 * lam = lam + lam by ring, Real.exp_add]
  ring

theorem transfer_gap_pos (lam : ℝ) : 0 < curvedTransform lam 3 - curvedTransform lam 1 := by
  rw [transfer_gap]
  exact mul_pos (curvedTransform_one_pos lam) (by positivity)

/-- The agent's utilities under the curved contract `(α, λ)`: `α φ_1` and `α φ_3 − 4/3`. -/
theorem agentUtility_X2M (α lam : ℝ) :
    X2M.agentUtility (curvedWage X2M α lam) 0 = α * curvedTransform lam 1 ∧
      X2M.agentUtility (curvedWage X2M α lam) 1 = α * curvedTransform lam 3 - 4 / 3 := by
  simp [agentUtility_curvedWage, expTransfer_X2M_zero, expTransfer_X2M_one, X2M_cost]

/-- The principal's profits under the curved contract `(α, λ)`: `1 − α φ_1` and `3 − α φ_3`. -/
theorem profit_X2M (α lam : ℝ) :
    X2M.profit (curvedWage X2M α lam) 0 = 1 - α * curvedTransform lam 1 ∧
      X2M.profit (curvedWage X2M α lam) 1 = 3 - α * curvedTransform lam 3 := by
  simp [profit_curvedWage, expTransfer_X2M_zero, expTransfer_X2M_one, expReward_X2M]

/-- Making action `1` a best response needs `α (φ_3 − φ_1) ≥ 4/3`. -/
theorem le_of_bestResponse_one {α lam : ℝ}
    (h : X2M.BestResponse (curvedWage X2M α lam) 1) :
    4 / 3 ≤ α * (curvedTransform lam 3 - curvedTransform lam 1) := by
  have := h 0
  rw [(agentUtility_X2M α lam).1, (agentUtility_X2M α lam).2] at this
  linarith

/-- **Every curved contract earns strictly less than `5/3` on X2.** -/
theorem payoff_curvedWage_lt {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    payoff X2M (curvedWage X2M α lam) < 5 / 3 := by
  obtain ⟨a, ha⟩ := exists_implements_curvedWage X2M_setting hα lam
  rw [payoff_eq ha]
  have h1 := curvedTransform_one_pos lam
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [(profit_X2M α lam).1]
    nlinarith [mul_nonneg hα h1.le]
  · rw [(profit_X2M α lam).2]
    have hbr := le_of_bestResponse_one ha.1.1
    rcases hα.lt_or_eq with hpos | rfl
    · nlinarith [mul_pos hpos h1]
    · norm_num at hbr

theorem OPT_X2M : OPT X2M = 5 / 3 := (example2 X2M isExample2_X2M).2.2.1

/-- On X2, no curved contract (`α ≥ 0`) is optimal. -/
theorem not_isOptimalContract_curvedWage {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    ¬ IsOptimalContract X2M (curvedWage X2M α lam) := by
  intro h
  have := payoff_curvedWage_lt hα lam
  rw [h.2, OPT_X2M] at this
  exact lt_irrefl _ this

/-- The zero contract implements action `0`, with payoff `1`. -/
theorem implements_zero (lam : ℝ) :
    Implements X2M (curvedWage X2M 0 lam) 0 ∧ payoff X2M (curvedWage X2M 0 lam) = 1 := by
  have h : Implements X2M (curvedWage X2M 0 lam) 0 := by
    refine implements_of_strict_of_zero_cost (z := 0)
      (limitedLiability_curvedWage X2M _ le_rfl X2M_setting.1) (by simp [X2M_cost]) ?_
    intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · exact absurd rfl hj
    · rw [(agentUtility_X2M 0 lam).1, (agentUtility_X2M 0 lam).2]; norm_num
  refine ⟨h, ?_⟩
  rw [payoff_eq h, (profit_X2M 0 lam).1]
  ring

/-- `α_λ = (4/3)/(φ_3 − φ_1)` implements action `1`, with payoff
`U(λ) = 5/3 − (4/3)/(e^{2λ} + e^λ)`. -/
theorem implements_share (lam : ℝ) :
    Implements X2M (curvedWage X2M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam)
        1 ∧
      payoff X2M (curvedWage X2M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) =
        5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam) := by
  set D := curvedTransform lam 3 - curvedTransform lam 1 with hDdef
  set s := Real.exp (2 * lam) + Real.exp lam with hsdef
  have hD : 0 < D := transfer_gap_pos lam
  have h1 := curvedTransform_one_pos lam
  have hs : 0 < s := by positivity
  have hDs : D = curvedTransform lam 1 * s := transfer_gap lam
  have h3 : curvedTransform lam 3 = curvedTransform lam 1 + D := by rw [hDdef]; ring
  -- `α_λ φ_1 = (4/3)/s` and `α_λ φ_3 = (4/3)/s + 4/3`
  have hq : 4 / 3 / D * curvedTransform lam 1 = 4 / 3 / s := by
    rw [hDs]; field_simp
  have hq3 : 4 / 3 / D * curvedTransform lam 3 = 4 / 3 / s + 4 / 3 := by
    rw [h3, mul_add, hq]; field_simp
  have hU := agentUtility_X2M (4 / 3 / D) lam
  have hP := profit_X2M (4 / 3 / D) lam
  rw [hq] at hU hP
  rw [hq3] at hU hP
  have hbr : X2M.BestResponse (curvedWage X2M (4 / 3 / D) lam) 1 := by
    intro j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [hU.1, hU.2]; linarith
    · exact le_rfl
  have himp : Implements X2M (curvedWage X2M (4 / 3 / D) lam) 1 := by
    refine ⟨⟨hbr, fun j _ => ?_⟩, ?_⟩
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [hP.1, hP.2]
        have : 0 < 4 / 3 / s := by positivity
        linarith
      · exact le_rfl
    · show 0 ≤ X2M.agentUtility _ 1
      rw [hU.2]
      have : 0 < 4 / 3 / s := by positivity
      linarith
  refine ⟨himp, ?_⟩
  rw [payoff_eq himp, hP.2]
  ring

/-- Upper bound: every curved contract of curvature `λ` earns at most `max 1 U(λ)`. -/
theorem payoff_le_max (lam : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    payoff X2M (curvedWage X2M α lam) ≤
      max 1 (5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam)) := by
  set D := curvedTransform lam 3 - curvedTransform lam 1 with hDdef
  set s := Real.exp (2 * lam) + Real.exp lam with hsdef
  have hD : 0 < D := transfer_gap_pos lam
  have h1 := curvedTransform_one_pos lam
  have hs : 0 < s := by positivity
  have hDs : D = curvedTransform lam 1 * s := transfer_gap lam
  refine payoff_le_of_forall_implements (zero_le_one.trans (le_max_left _ _)) fun a ha => ?_
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [(profit_X2M α lam).1]
    exact le_trans (by nlinarith [mul_nonneg hα h1.le]) (le_max_left _ _)
  · rw [(profit_X2M α lam).2]
    refine le_trans ?_ (le_max_right _ _)
    have hbr : 4 / 3 ≤ α * D := le_of_bestResponse_one ha.1.1
    -- `α φ_3 = α φ_1 + α D ≥ α φ_1 + 4/3`, and `α φ_1 = α D / s ≥ (4/3)/s`
    have h3 : curvedTransform lam 3 = curvedTransform lam 1 + D := by rw [hDdef]; ring
    have hφ : 4 / 3 / s ≤ α * curvedTransform lam 1 := by
      rw [div_le_iff₀ hs]
      calc 4 / 3 ≤ α * D := hbr
        _ = α * curvedTransform lam 1 * s := by rw [hDs]; ring
    rw [h3]
    nlinarith

theorem CURat_X2M (lam : ℝ) :
    CURat X2M lam = max 1 (5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam)) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total 1 (5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam)) with h | h
    · rw [max_eq_right h]
      exact ⟨_, (div_pos (by norm_num) (transfer_gap_pos lam)).le, (implements_share lam).2⟩
    · rw [max_eq_left h]
      exact ⟨0, le_rfl, (implements_zero lam).2⟩
  · rintro _ ⟨α, hα, rfl⟩
    exact payoff_le_max lam hα

theorem CUR_X2M : CUR X2M = 5 / 3 := by
  refine (isLUB_CUR X2M).unique ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨α, lam, hα, rfl⟩
    exact (payoff_curvedWage_lt hα lam).le
  · refine le_of_forall_pos_lt_add fun η hη => ?_
    -- at `e^λ = 4/(3η) + 1`, `U(λ) > 5/3 − η`
    set s : ℝ := 4 / (3 * η) + 1 with hsdef
    have hs : 0 < s := by positivity
    have hmem := hb ⟨_, Real.log s, (div_pos (by norm_num) (transfer_gap_pos _)).le,
      (implements_share (Real.log s)).2⟩
    have he1 : Real.exp (Real.log s) = s := Real.exp_log hs
    have he2 : Real.exp (2 * Real.log s) = s ^ 2 := by
      rw [show 2 * Real.log s = Real.log s + Real.log s by ring, Real.exp_add, he1]; ring
    rw [he1, he2] at hmem
    have hlt : 4 / 3 / (s ^ 2 + s) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 : 4 / 3 < η * s := by
        rw [hsdef, mul_add, mul_div_assoc', mul_one]
        rw [show η * 4 / (3 * η) = 4 / 3 by field_simp]
        linarith
      nlinarith [sq_nonneg s]
    linarith

end PortExample2

/-- **Port of DRT Ex 2 (fixed λ and sup over λ).** (PORTING #49; it is also PORTING's witness
X2.) In DRT's Example 2 (`x = (1, 3)`, deterministic, `c = (0, 4/3)`), the contract `(0, 4/3)`
implements `a₂` with payoff `5/3 = OPT`. Curved contracts approach but never attain it:
`CUR = 5/3`, and every curved contract earns less. For every curvature `λ`, the best payoff of
curvature `λ` is `max(1, U(λ))` with `U(λ) = 5/3 − (4/3)/(e^{2λ} + e^λ)`: `α = 0` implements `a₁`
with payoff `1`, and the share `α_λ = (4/3)/(φ_λ(3) − φ_λ(1))` (DRT's `2/3` at `λ = 0`)
implements `a₂` with payoff `U(λ)`. -/
def port_example2 : Prop :=
  ∀ M : Model (Fin 2) (Fin 2), IsExample2 M →
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ CUR M = 5/3 ∧
    (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) < 5/3) ∧
    (∀ lam : ℝ, CURat M lam = max 1 (5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam))) ∧
    (∀ lam : ℝ, Implements M (curvedWage M 0 lam) 0 ∧ payoff M (curvedWage M 0 lam) = 1) ∧
    ∀ lam : ℝ,
      Implements M (curvedWage M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) 1 ∧
        payoff M (curvedWage M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) =
          5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam)

theorem port_example2_verdict : port_example2 := by
  intro M hM
  obtain ⟨h1, h2, h3, -⟩ := example2 M hM
  obtain rfl := PortExample2.eq_X2M hM
  exact ⟨h1, h2, h3, PortExample2.CUR_X2M,
    fun α lam hα => PortExample2.payoff_curvedWage_lt hα lam, PortExample2.CURat_X2M,
    PortExample2.implements_zero, PortExample2.implements_share⟩

end CurvedContracts
