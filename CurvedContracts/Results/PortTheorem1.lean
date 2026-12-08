/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction

/-!
# Port of DRT Theorem 1

Source: DRT Thm 1 (PORTING #23, group G1; readings A and B).
Blueprint: `blueprint/curved/PortTheorem1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem1_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem1_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortTheorem1

/-! ### Witness E (auditor E; `blueprint/curved/PortOptimalLinearExists.md`)

`x = (0, 1, 2)`, `R = (1/2, 1)`, `c = (0, 1/10)` (welfare `(1/2, 9/10)`), at `λ = log 4`, where
`φ = (0, 3, 15)/log 4`. Under `F^A` (`F_0 = (3/4, 0, 1/4)`, `F_1 = δ_1`) the transfers are
`T = (15/4, 3)/log 4`: action 0 has the larger transfer and the smaller cost, so it is the unique
best response to every curved contract of curvature `log 4` (and to every affine-curved one).
-/

/-- Witness E: rewards `(0, 1, 2)`, expected rewards `(1/2, 1)`, costs `(0, 1/10)`. -/
noncomputable def eAmb : AmbiguousSetting (Fin 2) (Fin 3) where
  cost := ![0, 1/10]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  expReward := ![1/2, 1]
  expReward_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 1, 2]

theorem eAmb_cost : eAmb.cost = ![0, 1/10] := rfl
theorem eAmb_expReward : eAmb.expReward = ![1/2, 1] := rfl
theorem eAmb_reward : eAmb.reward = ![0, 1, 2] := rfl

/-- `F^A`: action 0 has law `(3/4, 0, 1/4)`, action 1 is `δ_{x=1}`. -/
noncomputable def eLawA : Fin 2 → StdSimplex ℝ (Fin 3) :=
  ![mix (1/4) (by norm_num) (by norm_num) (StdSimplex.single 2) (StdSimplex.single 0),
    StdSimplex.single 1]

theorem eu_eLawA (u : Fin 3 → ℝ) :
    expectedUtility u (eLawA 0) = 1/4 * u 2 + 3/4 * u 0 ∧ expectedUtility u (eLawA 1) = u 1 := by
  refine ⟨?_, by simp [eLawA, expectedUtility_single]⟩
  simp only [eLawA, Matrix.cons_val_zero, expectedUtility_mix, expectedUtility_single]
  norm_num

theorem compatible_eLawA : eAmb.Compatible eLawA := by
  intro a
  fin_cases a
  · simp only [Fin.zero_eta, (eu_eLawA _).1, eAmb_reward, eAmb_expReward]; norm_num
  · simp only [Fin.mk_one, (eu_eLawA _).2, eAmb_reward, eAmb_expReward]; norm_num

theorem isAmbiguous_eAmb : eAmb.IsAmbiguous := by
  refine ⟨by simp, fun j => by fin_cases j <;> norm_num [eAmb_reward], fun i j h => ?_,
    ⟨eLawA, compatible_eLawA⟩, ⟨⟨fun i j h => ?_, fun i j h => ?_⟩, ⟨1, fun a => ?_, fun a ha => ?_⟩,
    ⟨0, rfl⟩⟩, ⟨0, rfl⟩⟩
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [eAmb_reward]
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [eAmb_expReward]
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [eAmb_expReward, eAmb_cost]
  · fin_cases a <;> norm_num [eAmb_expReward, eAmb_cost]
  · have := ha 1; revert this; fin_cases a <;> norm_num [eAmb_expReward, eAmb_cost]

theorem log4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

/-- `φ_{log 4}(x) = (0, 3, 15)/log 4`. -/
theorem phi_eAmb (j : Fin 3) :
    curvedTransform (Real.log 4) (eAmb.reward j) = ![0, 3, 15] j / Real.log 4 := by
  obtain ⟨h1, h2, -⟩ := phi_log 4 (by norm_num) (by norm_num)
  fin_cases j
  · simp [eAmb_reward, curvedTransform_zero_right]
  · simp only [eAmb_reward, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, h1]; norm_num
  · simp only [eAmb_reward, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, h2]; norm_num

/-- The transfers `T = Φ(log 4)` under `F^A`. -/
noncomputable def eT (a : Fin 2) : ℝ :=
  expectedUtility (fun j => curvedTransform (Real.log 4) (eAmb.reward j)) (eLawA a)

theorem eT_zero : eT 0 = 15 / (4 * Real.log 4) := by
  rw [eT, (eu_eLawA _).1, phi_eAmb, phi_eAmb]
  have := log4_pos.ne'
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
  field_simp
  norm_num

theorem eT_one : eT 1 = 3 / Real.log 4 := by
  rw [eT, (eu_eLawA _).2, phi_eAmb]
  simp

theorem compatibleAt_eLawA : eAmb.CompatibleAt (Real.log 4) eT eLawA :=
  ⟨compatible_eLawA, fun _ => rfl⟩

theorem isAmbiguousAt_eAmb : eAmb.IsAmbiguousAt (Real.log 4) eT :=
  ⟨isAmbiguous_eAmb, eLawA, compatibleAt_eLawA⟩

/-- The linear contract `1/5` earns at least `4/5` under every compatible `F`: it pays `R/5`, the
agent's utilities tie at `1/10`, and action 1 gives the principal `1 − 1/5`. -/
theorem le_payoff_linearContract {F : Fin 2 → StdSimplex ℝ (Fin 3)} (hF : eAmb.Compatible F) :
    4 / 5 ≤ payoff (eAmb.toModel F) (eAmb.linearContract (1 / 5)) := by
  have hU : ∀ a, (eAmb.toModel F).agentUtility (eAmb.linearContract (1 / 5)) a =
      1 / 5 * ![1/2, 1] a - ![0, 1/10] a := fun a => by
    rw [Model.agentUtility, AmbiguousSetting.payment_linearContract hF,
      AmbiguousSetting.cost_toModel, eAmb_expReward, eAmb_cost]
  have hbr : (eAmb.toModel F).BestResponse (eAmb.linearContract (1 / 5)) 1 := fun j => by
    rw [hU, hU]; fin_cases j <;> norm_num
  have hp : (eAmb.toModel F).Participates 0 (eAmb.linearContract (1 / 5)) 1 := by
    show 0 ≤ _; rw [hU]; norm_num
  have := profit_le_payoff_of_bestResponse_participates hbr hp
  rw [Model.profit, show (eAmb.toModel F).payment (eAmb.toModel F).reward 1 =
      expReward (eAmb.toModel F) 1 from rfl, AmbiguousSetting.expReward_toModel hF,
    AmbiguousSetting.payment_linearContract hF, eAmb_expReward] at this
  norm_num at this
  linarith

/-- Under every `F` compatible with `S` and `T`, the curved contract `(β, log 4)`, `β ≥ 0`,
implements action 0 only, and earns `1/2 − β T_0`. -/
theorem payoff_curvedContract_eq {F : Fin 2 → StdSimplex ℝ (Fin 3)}
    (hF : eAmb.CompatibleAt (Real.log 4) eT F) {β : ℝ} (hβ : 0 ≤ β) :
    payoff (eAmb.toModel F) (eAmb.curvedContract β (Real.log 4)) = 1 / 2 - β * eT 0 := by
  have hset := AmbiguousSetting.isSetting_toModel isAmbiguous_eAmb hF.1
  have hΦ : ∀ a, expTransfer (eAmb.toModel F) (Real.log 4) a = eT a := hF.2
  obtain ⟨b, hb⟩ := exists_implements_curvedWage hset hβ (Real.log 4)
  have hb0 : b = 0 := by
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
    · rfl
    · exfalso
      have h := hb.1.1 0
      rw [agentUtility_curvedWage, agentUtility_curvedWage, hΦ, hΦ, eT_zero, eT_one,
        AmbiguousSetting.cost_toModel, eAmb_cost] at h
      have hL := log4_pos
      have : β * (3 / Real.log 4) ≤ β * (15 / (4 * Real.log 4)) :=
        mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ hL (by positivity)]; nlinarith) hβ
      simp at h
      linarith
  subst hb0
  change payoff (eAmb.toModel F) (curvedWage (eAmb.toModel F) β (Real.log 4)) = _
  rw [payoff_curvedWage_of_implements hb, AmbiguousSetting.expReward_toModel hF.1, hΦ,
    eAmb_expReward]
  simp

theorem eT_zero_pos : 0 < eT 0 := by
  rw [eT_zero]; have := log4_pos; positivity

end PortTheorem1

-- EXPECTED FALSE: exact witnesses (audit round 1).
-- * Auditor C, witness RA (PORTING §4) at `λ = 1`, data as for `port_optimalLinear_exists_a`:
--   the linear contract `1/2` has worst-case payoff `3/4`. For `α < 2/((e − 1)(e + 3))`, the
--   laws `F_B` (`z = (3/4, 0, 1/4)`, `i* = (0, 1/2, 1/2)`) give payoff `≤ 1/2`; for larger `α`,
--   the laws `F_A = F1` (`z = (3/4, 0, 1/4)`, `i* = (1/4, 0, 3/4)`) give payoff `< 3/4`.
--   (`max_α min_F payoff ≈ 0.5246`.)
-- * Auditor E, at `λ = log 4`, data as for `port_optimalLinear_exists_a`: the linear contract
--   `1/5` ties the agent under every compatible `F` and earns `4/5`, so its worst case is `4/5`;
--   under `F^A` every curved contract of curvature `log 4` earns `≤ 1/2`.
/-- **Port of DRT Thm 1 (reading A).** (PORTING #23(A).) DRT's ambiguity set: for every curvature
`λ`, some curved contract `(α, λ)`, `α ≥ 0`, has maximum worst-case payoff among all
limited-liability contracts. Stated in `∃`-form, not DRT's "an optimal `α` is robustly optimal":
`IsOptimalCurved` can be unsatisfiable (see `port_optimalLinear_exists_a`), which would make the
implication form vacuously true. -/
def port_theorem1_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∃ α ≥ 0, ∀ t : O → ℝ, Model.LimitedLiability t →
      S.worstCase t ≤ S.worstCase (S.curvedContract α lam)

theorem port_theorem1_a_verdict : ¬ port_theorem1_a := by
  -- Witness E (auditor E) at `λ = log 4`: the linear contract `1/5` earns `≥ 4/5` under every
  -- compatible `F`, so its worst case is `≥ 4/5`; under `F^A` every curved contract of curvature
  -- `log 4` earns `1/2 − β T_0 ≤ 1/2`.
  intro h
  have hS := PortTheorem1.isAmbiguous_eAmb
  obtain ⟨α, hα, hmax⟩ := h PortTheorem1.eAmb (Real.log 4) hS
  have h1 := hmax (PortTheorem1.eAmb.linearContract (1 / 5))
    (fun j => mul_nonneg (by norm_num) (hS.2.1 j))
  have hlow : 4 / 5 ≤ PortTheorem1.eAmb.worstCase (PortTheorem1.eAmb.linearContract (1 / 5)) :=
    (PortTheorem1.eAmb.isGLB_worstCase hS _).2
      (by rintro _ ⟨F, hF, rfl⟩; exact PortTheorem1.le_payoff_linearContract hF)
  have hup := (PortTheorem1.eAmb.isGLB_worstCase hS
    (PortTheorem1.eAmb.curvedContract α (Real.log 4))).1 ⟨_, PortTheorem1.compatible_eLawA, rfl⟩
  rw [PortTheorem1.payoff_curvedContract_eq PortTheorem1.compatibleAt_eLawA hα] at hup
  have := PortTheorem1.eT_zero_pos
  nlinarith

-- EXPECTED FALSE: PORTING §4 instance S, as an ambiguous setting with `T = Φ(ln 2)`: the linear
-- contract `1/7` has worst-case payoff `48/7`, every curved contract of curvature `ln 2` at most
-- `1`.
/-- **Port of DRT Thm 1 (reading B).** (PORTING #23(B).) The principal knows `R_a` and
`T_a = Φ_a(λ)`: an optimal curved contract of curvature `λ` (`IsOptimalCurvedAt`) has maximum
worst-case payoff, over the `F` compatible with `S` and `T`, among all limited-liability
contracts. Hypothesis ported: `IsAmbiguous` becomes `IsAmbiguousAt lam T`, and `IsOptimalLinear`
becomes `IsOptimalCurvedAt lam T`. -/
def port_theorem1_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ α : ℝ, S.IsOptimalCurvedAt lam T α →
      ∀ t : O → ℝ, Model.LimitedLiability t →
        S.worstCaseAt lam T t ≤ S.worstCaseAt lam T (S.curvedContract α lam)

theorem port_theorem1_b_verdict : ¬ port_theorem1_b := by
  -- Witness E (auditor E) at `λ = log 4`, `T = Φ(log 4)` under `F^A`: every curved contract of
  -- curvature `log 4` earns `1/2 − β T_0` under every `F` compatible with `S` and `T`, so `α = 0`
  -- is `IsOptimalCurvedAt`, with worst case `≤ 1/2`; the linear contract `1/5` has worst case
  -- `≥ 4/5`.
  intro h
  have hS := PortTheorem1.isAmbiguousAt_eAmb
  have hopt : PortTheorem1.eAmb.IsOptimalCurvedAt (Real.log 4) PortTheorem1.eT 0 := by
    refine ⟨le_rfl, fun F hF β hβ => ?_⟩
    rw [PortTheorem1.payoff_curvedContract_eq hF hβ, PortTheorem1.payoff_curvedContract_eq hF le_rfl]
    nlinarith [PortTheorem1.eT_zero_pos]
  have h1 := h PortTheorem1.eAmb (Real.log 4) PortTheorem1.eT hS 0 hopt
    (PortTheorem1.eAmb.linearContract (1 / 5)) (fun j => mul_nonneg (by norm_num) (hS.1.2.1 j))
  have hlow : 4 / 5 ≤ PortTheorem1.eAmb.worstCaseAt (Real.log 4) PortTheorem1.eT
      (PortTheorem1.eAmb.linearContract (1 / 5)) :=
    (isGLB_worstCaseAt hS _).2
      (by rintro _ ⟨F, hF, rfl⟩; exact PortTheorem1.le_payoff_linearContract hF.1)
  have hup := (isGLB_worstCaseAt hS (PortTheorem1.eAmb.curvedContract 0 (Real.log 4))).1
    ⟨_, PortTheorem1.compatibleAt_eLawA, rfl⟩
  rw [PortTheorem1.payoff_curvedContract_eq PortTheorem1.compatibleAt_eLawA le_rfl] at hup
  linarith

end CurvedContracts
