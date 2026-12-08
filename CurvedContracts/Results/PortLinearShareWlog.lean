/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Port of DRT §3, "`α ≤ 1` is w.l.o.g."

Source: DRT §3, "`α ≤ 1` is without loss" (PORTING #7, group G1).
Blueprint: `blueprint/curved/PortLinearShareWlog.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_linearShare_le_one_wlog_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_linearShare_le_one_wlog_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortLinearShareWlog

/-! ### Witness CC (main.tex Example 36; PORTING §4)

`x = (0, 2, 4)`; action `0` (`G`) has law `(3/4, 0, 1/4)` and cost `0`, action `1` (`A`) has law
`δ_{x=2}` and cost `1/2`. So `R = (1, 2)`, welfare `(1, 3/2)`, `Φ_G(λ) = φ_λ(4)/4`,
`Φ_A(λ) = φ_λ(2)`. (A copy of `DefinitionTests.concaveModel`, which Results files must not
import.) -/

/-- The gamble `G`: reward `4` w.p. `1/4`, else `0`. -/
noncomputable def ccGamble : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![3/4, 0, 1/4] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- Witness CC (main.tex Example 36). -/
noncomputable def ccM : Model (Fin 2) (Fin 3) where
  law := ![ccGamble, StdSimplex.single 1]
  cost := ![0, 1/2]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 2, 4]

theorem ccM_cost : ccM.cost = ![0, 1/2] := rfl
theorem ccM_reward : ccM.reward = ![0, 2, 4] := rfl

theorem payment_ccM (t : Fin 3 → ℝ) :
    ccM.payment t 0 = 3/4 * t 0 + 1/4 * t 2 ∧ ccM.payment t 1 = t 1 := by
  refine ⟨?_, payment_eq_of_law_eq_single (M := ccM) (a := 1) rfl t⟩
  rw [Model.payment, show ccM.law 0 = ccGamble from rfl, ccGamble, expectedUtility_simplexOfFun,
    Fin.sum_univ_three]
  norm_num

theorem expReward_ccM : expReward ccM 0 = 1 ∧ expReward ccM 1 = 2 := by
  obtain ⟨h0, h1⟩ := payment_ccM ccM.reward
  rw [expReward, expReward, h0, h1, ccM_reward]
  norm_num

theorem ccM_setting : IsSetting ccM := by
  obtain ⟨h0, h1⟩ := expReward_ccM
  refine ⟨fun j => by fin_cases j <;> norm_num [ccM_reward],
    ⟨fun i j h => ?_, fun i j h => ?_⟩, ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [h0, h1]
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [h0, h1, ccM_cost]
  · fin_cases a <;> norm_num [h0, h1, ccM_cost]
  · have := ha 1; revert this; fin_cases a <;> norm_num [h0, h1, ccM_cost]

/-- `Φ_G(λ) = φ_λ(4)/4` and `Φ_A(λ) = φ_λ(2)`. -/
theorem expTransfer_ccM (lam : ℝ) :
    expTransfer ccM lam 0 = curvedTransform lam 4 / 4 ∧
      expTransfer ccM lam 1 = curvedTransform lam 2 := by
  obtain ⟨h0, h1⟩ := payment_ccM (fun j => curvedTransform lam (ccM.reward j))
  rw [expTransfer, expTransfer, h0, h1]
  simp [ccM_reward, curvedTransform_zero_right]
  ring

/-- `Φ_G(λ) = Φ_A(λ) (1 + e^{2λ})/4`, from `φ_λ(4) = φ_λ(2)(1 + e^{2λ})`. -/
theorem expTransfer_ccM_zero (lam : ℝ) :
    expTransfer ccM lam 0 = expTransfer ccM lam 1 * (1 + Real.exp (lam * 2)) / 4 := by
  obtain ⟨h0, h1⟩ := expTransfer_ccM lam
  rw [h0, h1, show (4 : ℝ) = 2 * 2 by norm_num, curvedTransform_two_mul]

theorem exp_log_two_mul (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

/-- `e^{2λ₀} = 1/64` at `λ₀ = −3 ln 2`. -/
theorem exp_lam0_two : Real.exp (-3 * Real.log 2 * 2) = 1 / 64 := by
  rw [show -3 * Real.log 2 * 2 = -(Real.log 2 * (6 : ℕ)) by push_cast; ring, Real.exp_neg,
    exp_log_two_mul]
  norm_num

/-- `e^{4λ₀} = 1/4096` at `λ₀ = −3 ln 2`. -/
theorem exp_lam0_four : Real.exp (-3 * Real.log 2 * 4) = 1 / 4096 := by
  rw [show -3 * Real.log 2 * 4 = -(Real.log 2 * (12 : ℕ)) by push_cast; ring, Real.exp_neg,
    exp_log_two_mul]
  norm_num

/-- **Key bound.** On CC, every curved contract with `α ∈ [0, 1]` (any `λ`) earns strictly less
than `254/191`. If `A` is implemented, the agent's comparison with `G` gives
`α Φ_A (3 − e^{2λ}) ≥ 2`; for `λ ≤ −3 ln 2` this contradicts `α Φ_A ≤ φ_λ(2) ≤ 1/(3 ln 2) < 1/2`,
and for `λ > −3 ln 2` (so `e^{2λ} > 1/64`) it gives `α Φ_A > 128/191`. -/
theorem payoff_lt (lam : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    payoff ccM (curvedWage ccM α lam) < 254 / 191 := by
  obtain ⟨b, hb⟩ := exists_implements_curvedWage ccM_setting hα.1 lam
  rw [payoff_curvedWage_of_implements hb]
  have hΦ0 : 0 ≤ expTransfer ccM lam 0 := expTransfer_nonneg ccM ccM_setting.1 lam 0
  have hΦ1 : 0 ≤ expTransfer ccM lam 1 := expTransfer_nonneg ccM ccM_setting.1 lam 1
  obtain ⟨hR0, hR1⟩ := expReward_ccM
  have hP0 : 0 ≤ α * expTransfer ccM lam 0 := mul_nonneg hα.1 hΦ0
  have hP1 : 0 ≤ α * expTransfer ccM lam 1 := mul_nonneg hα.1 hΦ1
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
  · rw [hR0]
    linarith
  · rw [hR1]
    have hbr := hb.1.1 0
    rw [agentUtility_curvedWage, agentUtility_curvedWage] at hbr
    simp only [ccM_cost, Matrix.cons_val_zero, Matrix.cons_val_one] at hbr
    have hL := Real.log_two_gt_d9
    rcases le_or_gt lam (-3 * Real.log 2) with hlam | hlam
    · exfalso
      have hneg : lam < 0 := by linarith
      have hcap : expTransfer ccM lam 1 ≤ 1 / (-lam) := by
        rw [(expTransfer_ccM lam).2]; exact curvedTransform_neg_le hneg 2
      have hinv : 1 / (-lam) ≤ 1 / (3 * Real.log 2) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h3 : 1 / (3 * Real.log 2) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      have : α * expTransfer ccM lam 1 ≤ expTransfer ccM lam 1 := by
        nlinarith [hα.2]
      linarith
    · have hu : 1 / 64 < Real.exp (lam * 2) := by
        rw [← exp_lam0_two]; exact Real.exp_lt_exp.2 (by linarith)
      rw [expTransfer_ccM_zero] at hbr
      set P := α * expTransfer ccM lam 1 with hP
      set u := Real.exp (lam * 2) with hu_def
      have key : 2 ≤ P * (3 - u) := by
        have : α * (expTransfer ccM lam 1 * (1 + u) / 4) = P * (1 + u) / 4 := by
          rw [hP]; ring
        rw [this] at hbr
        nlinarith
      have hPpos : 0 < P := by
        by_contra hcon
        have : P = 0 := le_antisymm (not_lt.1 hcon) hP1
        rw [this] at key; norm_num at key
      nlinarith [mul_pos hPpos (sub_pos.2 hu)]

/-- `λ₀ = −3 ln 2`, `α* = 8192 ln 2/4011`: the agent is indifferent between `G` and `A`, and the
profit at `A` is `254/191`, so the payoff is at least `254/191`. -/
theorem le_payoff_star :
    (254 / 191 : ℝ) ≤
      payoff ccM (curvedWage ccM (8192 * Real.log 2 / 4011) (-3 * Real.log 2)) := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL0 : L ≠ 0 := hL.ne'
  have hlam0 : -3 * L ≠ 0 := by intro h; apply hL0; linarith
  have hΦ1 : expTransfer ccM (-3 * L) 1 = 21 / (64 * L) := by
    rw [(expTransfer_ccM _).2, curvedTransform_of_ne hlam0, exp_lam0_two]
    field_simp; ring
  have hΦ0 : expTransfer ccM (-3 * L) 0 = 1365 / (16384 * L) := by
    rw [(expTransfer_ccM _).1, curvedTransform_of_ne hlam0, exp_lam0_four]
    field_simp; ring
  have hα : (0 : ℝ) ≤ 8192 * L / 4011 := by positivity
  have hbr : ccM.BestResponse (curvedWage ccM (8192 * L / 4011) (-3 * L)) 1 := by
    rw [bestResponse_curvedWage_iff]
    intro b
    fin_cases b
    · simp only [Fin.zero_eta, hΦ0, hΦ1, ccM_cost, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; norm_num
    · exact le_rfl
  have := profit_le_payoff_curvedWage ccM (-3 * L) ccM_setting hα hbr
  rw [expReward_ccM.2, hΦ1] at this
  have e : (2 : ℝ) - 8192 * L / 4011 * (21 / (64 * L)) = 254 / 191 := by
    field_simp; norm_num
  linarith

end PortLinearShareWlog

-- EXPECTED FALSE: witness CC (PORTING §4; main.tex Example 36) at `λ = −3 ln 2`:
-- `CURat = 254/191` is attained only at `α = 24576 ln 2/12033 ≈ 1.416`, while `α ≤ 1` gives `1`.
/-- **Port of DRT §3, "`α ≤ 1` is w.l.o.g." (fixed λ).** (PORTING #7(a).) For every curvature
`λ`, the best payoff of curvature `λ` is the supremum over `α ∈ [0, 1]`, and some `α ∈ [0, 1]`
attains it. -/
def port_linearShare_le_one_wlog_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    CURat M lam = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, payoff M (curvedWage M α lam) = CURat M lam

theorem port_linearShare_le_one_wlog_a_verdict : ¬ port_linearShare_le_one_wlog_a := by
  -- Witness CC at `λ₀ = −3 ln 2`: `CURat ≥ 254/191` (share `8192 ln 2/4011 > 1`), while every
  -- share `α ∈ [0, 1]` earns `< 254/191`.
  intro h
  obtain ⟨α, hα, heq⟩ :=
    (h PortLinearShareWlog.ccM PortLinearShareWlog.ccM_setting (-3 * Real.log 2)).2
  have h1 := PortLinearShareWlog.le_payoff_star
  have h2 := payoff_le_CURat PortLinearShareWlog.ccM (-3 * Real.log 2)
    (show (0 : ℝ) ≤ 8192 * Real.log 2 / 4011 by positivity)
  have h3 := PortLinearShareWlog.payoff_lt (-3 * Real.log 2) hα
  linarith

-- EXPECTED FALSE: witness CC (PORTING §4): `CUR = 4/3` (approached as `λ → −∞`, `α → ∞`), while
-- the supremum over `α ∈ [0, 1]` is `≈ 1.3188` (attained at `α = 1`, `λ ≈ −1.374`).
/-- **Port of DRT §3, "`α ≤ 1` is w.l.o.g." (sup over λ).** (PORTING #7(b).) `CUR` is the
supremum over the curved contracts with `α ∈ [0, 1]` (and any `λ`), and one of them attains it. -/
def port_linearShare_le_one_wlog_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    CUR M = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (lam : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ lam : ℝ, payoff M (curvedWage M α lam) = CUR M

theorem port_linearShare_le_one_wlog_b_verdict : ¬ port_linearShare_le_one_wlog_b := by
  -- Witness CC: `CUR ≥ 254/191` (at `λ₀ = −3 ln 2`, share `8192 ln 2/4011 > 1`), while every
  -- curved contract with `α ∈ [0, 1]` (any `λ`) earns `< 254/191`.
  intro h
  obtain ⟨α, hα, lam, heq⟩ := (h PortLinearShareWlog.ccM PortLinearShareWlog.ccM_setting).2
  have h1 := PortLinearShareWlog.le_payoff_star
  have h2 := payoff_le_CUR PortLinearShareWlog.ccM (-3 * Real.log 2)
    (show (0 : ℝ) ≤ 8192 * Real.log 2 / 4011 by positivity)
  have h3 := PortLinearShareWlog.payoff_lt lam hα
  linarith

end CurvedContracts
