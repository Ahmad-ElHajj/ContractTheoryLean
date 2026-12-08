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
# Port of DRT §4, "an optimal linear contract is well defined"

Source: DRT §4, "an optimal linear contract is well defined" (PORTING #22, group G1; readings A and
B).
Blueprint: `blueprint/curved/PortOptimalLinearExists.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_optimalLinear_exists_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_optimalLinear_exists_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortOptimalLinearExists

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

/-- `F^B`: action 0 has law `(1/2, 1/2, 0)`, action 1 is `δ_{x=1}`. -/
noncomputable def eLawB : Fin 2 → StdSimplex ℝ (Fin 3) :=
  ![mix (1/2) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 1),
    StdSimplex.single 1]

theorem eu_eLawB (u : Fin 3 → ℝ) :
    expectedUtility u (eLawB 0) = 1/2 * u 0 + 1/2 * u 1 ∧ expectedUtility u (eLawB 1) = u 1 := by
  refine ⟨?_, by simp [eLawB, expectedUtility_single]⟩
  simp only [eLawB, Matrix.cons_val_zero, expectedUtility_mix, expectedUtility_single]
  norm_num

theorem compatible_eLawB : eAmb.Compatible eLawB := by
  intro a
  fin_cases a
  · simp only [Fin.zero_eta, (eu_eLawB _).1, eAmb_reward, eAmb_expReward]; norm_num
  · simp only [Fin.mk_one, (eu_eLawB _).2, eAmb_reward, eAmb_expReward]; norm_num

/-- Under `F^B`, `Φ(log 4) = (3/2, 3)/log 4`. -/
theorem expTransfer_eLawB (a : Fin 2) :
    expTransfer (eAmb.toModel eLawB) (Real.log 4) a = ![3/2, 3] a / Real.log 4 := by
  rw [expTransfer, AmbiguousSetting.payment_toModel]
  fin_cases a
  · rw [Fin.zero_eta, (eu_eLawB _).1]
    simp only [AmbiguousSetting.reward_toModel, phi_eAmb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [Fin.mk_one, (eu_eLawB _).2]
    simp only [AmbiguousSetting.reward_toModel, phi_eAmb]
    simp

/-- Under `F^B`, at `β = log 4/15` the agent's utilities tie at `1/10`, so action 1 is a best
response and the payoff is at least `1 − 1/5 = 4/5`. -/
theorem le_payoff_eLawB :
    4 / 5 ≤ payoff (eAmb.toModel eLawB) (eAmb.curvedContract (Real.log 4 / 15) (Real.log 4)) := by
  have hset := AmbiguousSetting.isSetting_toModel isAmbiguous_eAmb compatible_eLawB
  have hL := log4_pos
  have hbr : (eAmb.toModel eLawB).BestResponse
      (curvedWage (eAmb.toModel eLawB) (Real.log 4 / 15) (Real.log 4)) 1 := by
    rw [bestResponse_curvedWage_iff]
    intro b
    rw [expTransfer_eLawB, expTransfer_eLawB, AmbiguousSetting.cost_toModel, eAmb_cost]
    fin_cases b
    · simp; field_simp; norm_num
    · simp
  have := profit_le_payoff_curvedWage (eAmb.toModel eLawB) (Real.log 4) hset (by positivity) hbr
  rw [AmbiguousSetting.expReward_toModel compatible_eLawB, expTransfer_eLawB, eAmb_expReward]
    at this
  have e : (![1/2, 1] : Fin 2 → ℝ) 1 - Real.log 4 / 15 * ((![3/2, 3] : Fin 2 → ℝ) 1 / Real.log 4)
      = 4 / 5 := by
    simp; field_simp; norm_num
  rw [e] at this
  exact this

/-- Under `F^B`, the zero contract `(0, log 4)` implements action 0 only, and earns `1/2`. -/
theorem payoff_eLawB_zero_le :
    payoff (eAmb.toModel eLawB) (eAmb.curvedContract 0 (Real.log 4)) ≤ 1 / 2 := by
  refine payoff_le_of_forall_implements (by norm_num) fun a ha => ?_
  change Implements (eAmb.toModel eLawB) (curvedWage (eAmb.toModel eLawB) 0 (Real.log 4)) a at ha
  have h := ha.1.1 0
  rw [agentUtility_curvedWage, agentUtility_curvedWage, AmbiguousSetting.cost_toModel] at h
  change (eAmb.toModel eLawB).profit (curvedWage (eAmb.toModel eLawB) 0 (Real.log 4)) a ≤ 1 / 2
  rw [profit_curvedWage, AmbiguousSetting.expReward_toModel compatible_eLawB]
  rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
  · simp [eAmb_expReward]
  · simp [eAmb_cost] at h
    norm_num at h

end PortOptimalLinearExists

-- EXPECTED FALSE: exact witnesses (audit round 1).
-- * Auditor C, witness RA (PORTING §4) at `λ = 1`: `x = (0, 1, 2)`; action `z` (mean `1/2`,
--   cost `0`), action `i*` (mean `3/2`, cost `1/2`). Laws `F1`: `z = (3/4, 0, 1/4)`,
--   `i* = (1/4, 0, 3/4)`; `F3`: `z = (1/2, 1/2, 0)`, same `i*`. Their unique optimal shares are
--   `1/(e² − 1)` (payoff `3/4`) and `2/((e − 1)(3e + 1))` (payoff `3e/(3e + 1)`), which differ.
-- * Auditor E, at `λ = log 4`: `x = (0, 1, 2)`, `R = (1/2, 1)`, `c = (0, 1/10)`. Under
--   `F^A` (`F_0 = (3/4, 0, 1/4)`, `F_1 = δ_1`) action 1 is never a best response, so `α = 0` is
--   the only optimal share; under `F^B` (`F_0 = (1/2, 1/2, 0)`, `F_1 = δ_1`) the share
--   `log 4/15` earns `4/5 > 1/2`. No share is optimal under both.
/-- **Port of DRT §4, "an optimal linear contract is well defined" (reading A).** (PORTING
#22(A).) DRT's ambiguity set: for every curvature `λ`, some `α ≥ 0` gives an optimal curved
contract of curvature `λ` under every compatible `F` (DRT's argument goes through Cor 4, whose
literal port `port_corollary4_b` is expected false). -/
def port_optimalLinear_exists_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∃ α, S.IsOptimalCurved lam α

theorem port_optimalLinear_exists_a_verdict : ¬ port_optimalLinear_exists_a := by
  -- Witness E (auditor E) at `λ = log 4`. Under `F^A` the payoff of `(β, log 4)` is
  -- `1/2 − β T_0` with `T_0 > 0`, so an optimal share must be `0`; under `F^B` the share
  -- `log 4/15` earns `≥ 4/5`, while the share `0` earns `≤ 1/2`.
  intro h
  obtain ⟨α, hα, hopt⟩ :=
    h PortOptimalLinearExists.eAmb (Real.log 4) PortOptimalLinearExists.isAmbiguous_eAmb
  have h1 := hopt _ PortOptimalLinearExists.compatible_eLawA 0 le_rfl
  rw [PortOptimalLinearExists.payoff_curvedContract_eq PortOptimalLinearExists.compatibleAt_eLawA
      le_rfl,
    PortOptimalLinearExists.payoff_curvedContract_eq PortOptimalLinearExists.compatibleAt_eLawA
      hα] at h1
  have hT := PortOptimalLinearExists.eT_zero_pos
  have hα0 : α = 0 := le_antisymm (by nlinarith) hα
  subst hα0
  have h2 := hopt _ PortOptimalLinearExists.compatible_eLawB (Real.log 4 / 15)
    (by have := PortOptimalLinearExists.log4_pos; positivity)
  linarith [PortOptimalLinearExists.le_payoff_eLawB, PortOptimalLinearExists.payoff_eLawB_zero_le]

/-- **Port of DRT §4, "an optimal linear contract is well defined" (reading B).** (PORTING
#22(B).) The principal knows `R_a` and `T_a = Φ_a(λ)`: some `α ≥ 0` gives an optimal curved
contract of curvature `λ` under every `F` compatible with `S` and `T`. Hypothesis ported:
`IsAmbiguous` becomes `IsAmbiguousAt lam T`. -/
def port_optimalLinear_exists_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∃ α, S.IsOptimalCurvedAt lam T α

theorem port_optimalLinear_exists_b_verdict : port_optimalLinear_exists_b := by
  -- `CURat` is attained on `S.toModel F₀` (`exists_isGreatest_payoff_curvedWage`), and the payoff
  -- of a curved contract is the same under every `F` compatible with `S` and `T`.
  intro A O _ _ S lam T hS
  obtain ⟨hSa, F₀, hF₀⟩ := hS
  have hset := AmbiguousSetting.isSetting_toModel hSa hF₀.1
  obtain ⟨α, hα, hmax⟩ := exists_isGreatest_payoff_curvedWage hset.1 hset.hasZeroCostAction lam
  refine ⟨α, hα, fun F hF β hβ => ?_⟩
  rw [payoff_curvedContract_congrAt hF hF₀, payoff_curvedContract_congrAt hF hF₀ α]
  exact hmax β hβ

end CurvedContracts
