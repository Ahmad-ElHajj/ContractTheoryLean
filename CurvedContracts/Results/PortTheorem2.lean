/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Theorem2

/-!
# Port of DRT Theorem 2

Source: DRT Thm 2 (PORTING #27, group G1).
Blueprint: `blueprint/curved/PortTheorem2.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem2_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem2_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortTheorem2

/-! ### Witness S₄ (PORTING's S, with middle reward `7` and `c₁ = 1/2`)

Outcomes `x = (0, 7, 16)`; action `0` is `(15/16)δ₀ + (1/16)δ₁₆` with cost `0`, action `1` is `δ₇`
with cost `1/2`. So `R = (1, 7)` and `W = (1, 13/2)`. At `λ = ln 2`,
`Φ(ln 2) = (65535/16, 127)/ln 2`: action `1` has the larger revenue but the smaller transfer, so it
is never a curved best response at `λ = ln 2`, and `curvedImpl = {0}`. -/

private theorem exp_log_two_mul (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

/-- Witness S₄: `x = (0, 7, 16)`; action `0` is `(15/16)δ₀ + (1/16)δ₁₆` (cost `0`), action `1` is
`δ₇` (cost `1/2`). -/
noncomputable def S4 : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then
      mix (15 / 16) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)
    else StdSimplex.single 1
  cost := ![0, 1 / 2]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 7, 16]

theorem S4_reward : S4.reward = ![0, 7, 16] := rfl
theorem S4_cost : S4.cost = ![0, 1 / 2] := rfl

theorem pay_S4 (w : Fin 3 → ℝ) :
    S4.payment w 0 = 15 / 16 * w 0 + 1 / 16 * w 2 ∧ S4.payment w 1 = w 1 := by
  refine ⟨?_, by simp [Model.payment, S4, expectedUtility_single]⟩
  simp only [Model.payment, S4, ite_true, expectedUtility_mix, expectedUtility_single]
  norm_num

theorem expReward_S4 (a : Fin 2) : expReward S4 a = ![1, 7] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_S4 _).1, S4_reward]; norm_num
  · simp only [expReward]; rw [(pay_S4 _).2, S4_reward]; simp

theorem welfare_S4_one : welfare S4 1 = 13 / 2 := by
  rw [welfare, expReward_S4, S4_cost]; norm_num

theorem S4_setting : IsSetting S4 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [S4_reward]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [expReward_S4]
  · intro a b hab
    rw [expReward_S4, expReward_S4] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num [S4_cost]
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> norm_num [expReward_S4, S4_cost]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [expReward_S4, S4_cost] at h1; norm_num at h1
      · rfl
  · exact ⟨0, by simp [S4_cost]⟩

theorem expTransfer_S4 :
    expTransfer S4 (Real.log 2) 0 = 65535 / 16 / Real.log 2 ∧
      expTransfer S4 (Real.log 2) 1 = 127 / Real.log 2 := by
  have hL0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e0 : Real.exp (Real.log 2 * 0) = 1 := by simp
  have e7 : Real.exp (Real.log 2 * 7) = 128 := by
    have := exp_log_two_mul 7; norm_num at this; exact this
  have e16 : Real.exp (Real.log 2 * 16) = 65536 := by
    have := exp_log_two_mul 16; norm_num at this; exact this
  constructor
  · rw [expTransfer, (pay_S4 _).1]
    simp only [curvedTransform, hL0, ite_false, S4_reward, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [e0, e16]; field_simp; norm_num
  · rw [expTransfer, (pay_S4 _).2]
    simp only [curvedTransform, hL0, ite_false, S4_reward, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [e7]; norm_num

/-- At `λ = ln 2`, action `1` is never a best response to a curved contract (`α ≥ 0`). -/
theorem not_bestResponse_S4 {α : ℝ} (hα : 0 ≤ α) :
    ¬ S4.BestResponse (curvedWage S4 α (Real.log 2)) 1 := by
  intro h
  have h0 := h 0
  rw [agentUtility_curvedWage, agentUtility_curvedWage, expTransfer_S4.1, expTransfer_S4.2,
    S4_cost] at h0
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : 127 / Real.log 2 ≤ 65535 / 16 / Real.log 2 :=
    div_le_div_of_nonneg_right (by norm_num) hL.le
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  nlinarith [mul_le_mul_of_nonneg_left hle hα]

theorem curvedImpl_S4 : curvedImpl S4 (Real.log 2) = {0} := by
  ext b
  simp only [curvedImpl, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, hα, himp⟩
    fin_cases b
    · rfl
    · exact absurd himp.1.1 (not_bestResponse_S4 hα.1)
  · rintro rfl
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    refine implements_of_strict_of_zero_cost (z := 0)
      (limitedLiability_curvedWage S4 _ le_rfl S4_setting.1) (by simp [S4_cost]) ?_
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp [agentUtility_curvedWage, S4_cost]

theorem Ncurved_S4 : Ncurved S4 (Real.log 2) = 1 := by
  rw [Ncurved, curvedImpl_S4, Set.ncard_singleton]

/-- At `λ = ln 2` every curved contract implements action `0` (or nothing), so its payoff is at
most `R_0 = 1`. -/
theorem CURat_S4_le : CURat S4 (Real.log 2) ≤ 1 := by
  refine (isLUB_CURat S4 (Real.log 2)).2 ?_
  rintro _ ⟨α, hα, rfl⟩
  refine payoff_le_of_forall_implements zero_le_one fun a ha => ?_
  fin_cases a
  · rw [profit_curvedWage, expReward_S4]
    have := expTransfer_nonneg S4 S4_setting.1 (Real.log 2) 0
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    nlinarith [mul_nonneg hα this]
  · exact absurd ha.1.1 (not_bestResponse_S4 hα)

/-- The zero curved contract implements action `0`, with payoff `1`. -/
theorem payoff_S4_zero : payoff S4 (curvedWage S4 0 (Real.log 2)) = 1 := by
  have h : Implements S4 (curvedWage S4 0 (Real.log 2)) 0 := by
    refine implements_of_strict_of_zero_cost (z := 0)
      (limitedLiability_curvedWage S4 _ le_rfl S4_setting.1) (by simp [S4_cost]) ?_
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp [agentUtility_curvedWage, S4_cost]
  rw [payoff_curvedWage_of_implements h, expReward_S4]; simp

theorem CURat_S4_nonneg : 0 ≤ CURat S4 (Real.log 2) := by
  have := (isLUB_CURat S4 (Real.log 2)).1 ⟨0, le_rfl, rfl⟩
  rw [payoff_S4_zero] at this
  linarith

/-- The bonus `1/2` on the outcome `x = 7` implements action `1` with full extraction, so
`OPT ≥ W_1 = 13/2`. -/
theorem OPT_S4_ge : 13 / 2 ≤ OPT S4 := by
  have hLL : Model.LimitedLiability (![0, 1 / 2, 0] : Fin 3 → ℝ) := by
    intro o; fin_cases o <;> norm_num
  have hbr : S4.BestResponse ![0, 1 / 2, 0] 1 := by
    intro j
    fin_cases j
    · simp [Model.agentUtility, pay_S4, S4_cost]
    · exact le_rfl
  have h0 : S4.agentUtility ![0, 1 / 2, 0] 1 = 0 := by
    simp [Model.agentUtility, pay_S4, S4_cost]
  have hW : ∀ b, welfare S4 b ≤ welfare S4 1 := by
    intro b; fin_cases b <;> norm_num [welfare, expReward_S4, S4_cost]
  have := (implements_of_full_extraction hbr h0 hW).2
  rw [← welfare_S4_one, ← this]
  exact payoff_le_OPT hLL

end PortTheorem2

-- EXPECTED FALSE: PORTING §4 instance S at `λ = ln 2`: `OPT = 7`, `N_λ = 1` and `CURat = 1`.
/-- **Port of DRT Thm 2 (fixed λ).** (PORTING #27(a).) For every curvature `λ`, curved contracts
of curvature `λ` lose at most a factor `N_λ ≤ n`: `OPT ≤ N_λ · CURat λ`. -/
def port_theorem2_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    OPT M ≤ Ncurved M lam * CURat M lam ∧ Ncurved M lam ≤ Fintype.card A

theorem port_theorem2_a_verdict : ¬ port_theorem2_a := by
  intro h
  have h1 := (h PortTheorem2.S4 PortTheorem2.S4_setting (Real.log 2)).1
  rw [PortTheorem2.Ncurved_S4] at h1
  have := PortTheorem2.CURat_S4_le
  have := PortTheorem2.OPT_S4_ge
  push_cast at h1
  linarith

/-- **Port of DRT Thm 2 (sup over λ).** (PORTING #27(b); orchestrator decision 7.) Curved
contracts lose at most a factor `N_cur ≤ n`: `OPT ≤ N_cur · CUR`, where `N_cur` counts the actions
implemented by some curved contract with `α ∈ [0, 1]` and any curvature. -/
def port_theorem2_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    OPT M ≤ NcurvedAny M * CUR M ∧ NcurvedAny M ≤ Fintype.card A

theorem port_theorem2_b_verdict : port_theorem2_b := by
  intro A O _ _ M hM
  have h2 := (theorem2 M hM).1
  have hN : (N M : ℝ) ≤ NcurvedAny M := by exact_mod_cast N_le_NcurvedAny M
  refine ⟨h2.trans (mul_le_mul hN (ALG_le_CUR M) (ALG_nonneg hM.1) (Nat.cast_nonneg _)), ?_⟩
  exact NcurvedAny_le_card M

end CurvedContracts
