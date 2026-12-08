/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Lemma3

/-!
# Port of DRT Lemma 3

Source: DRT Lemma 3 (PORTING #20, group G1; readings A and B).
Blueprint: `blueprint/curved/PortLemma3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma3_a`: true (PORTING).
* `port_lemma3_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortLemma3

/-! ### Witness E (auditor E; `blueprint/curved/PortOptimalLinearExists.md`)

`x = (0, 1, 2)`, `R = (1/2, 1)`, `c = (0, 1/10)` (welfare `(1/2, 9/10)`), at `λ = log 4`, where
`φ = (0, 3, 15)/log 4`. Under `F^A` (`F_0 = (3/4, 0, 1/4)`, `F_1 = δ_1`) the transfers are
`T = (15/4, 3)/log 4`: action 0 has the larger transfer and the smaller cost, so it is the unique
best response to every affine-curved contract of curvature `log 4`.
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

theorem eT_zero_pos : 0 < eT 0 := by
  rw [eT_zero]; have := log4_pos; positivity

/-- Under every `F` compatible with `S` and `T`, an affine-curved contract of curvature `log 4`
with `α₀, α₁ ≥ 0` pays `α₀ + α₁ T_a`; since `T_0 ≥ T_1` and `c_0 < c_1`, action 0 is the only best
response, and the payoff is at most `1/2`. -/
theorem payoff_affineCurvedContract_le {F : Fin 2 → StdSimplex ℝ (Fin 3)}
    (hF : eAmb.CompatibleAt (Real.log 4) eT F) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) :
    payoff (eAmb.toModel F) (eAmb.affineCurvedContract α₀ α₁ (Real.log 4)) ≤ 1 / 2 := by
  have hL := log4_pos
  have hT0 := eT_zero_pos
  have hT : eT 1 ≤ eT 0 := by
    rw [eT_zero, eT_one, div_le_div_iff₀ hL (by positivity)]; nlinarith
  refine payoff_le_of_forall_implements (by norm_num) fun a ha => ?_
  have hU : ∀ b, (eAmb.toModel F).agentUtility (eAmb.affineCurvedContract α₀ α₁ (Real.log 4)) b =
      α₀ + α₁ * eT b - eAmb.cost b := fun b => by
    rw [Model.agentUtility, payment_affineCurvedContract_of_compatibleAt hF,
      AmbiguousSetting.cost_toModel]
  rw [Model.profit, show (eAmb.toModel F).payment (eAmb.toModel F).reward a =
      expReward (eAmb.toModel F) a from rfl, AmbiguousSetting.expReward_toModel hF.1,
    payment_affineCurvedContract_of_compatibleAt hF]
  rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
  · simp only [eAmb_expReward, Matrix.cons_val_zero]
    nlinarith [mul_nonneg h₁ hT0.le]
  · exfalso
    have h := ha.1.1 0
    rw [hU, hU, eAmb_cost] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    nlinarith [mul_le_mul_of_nonneg_left hT h₁]

end PortLemma3

/-- **Port of DRT Lemma 3 (reading A).** (PORTING #20(A).) DRT's ambiguity set (the principal
knows only `R_a`) and curved contracts of a fixed curvature `λ`: for every limited-liability
contract `t` there are compatible distributions `F` and an affine-curved contract with
`α₀, α₁ ≥ 0` whose payoff under `F` is at least that of `t`. -/
def port_lemma3_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∀ t : O → ℝ, Model.LimitedLiability t →
      ∃ F, S.Compatible F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
        payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)

theorem port_lemma3_a_verdict : port_lemma3_a := by
  -- The two-point family `F'` on `{x = 0, x_max}` makes every contract payment-equivalent to the
  -- affine-curved contract through its two values (blueprint, compiled by bpD).
  intro A O _ _ S lam hS t ht
  classical
  obtain ⟨o₁, oₘ, hx₁, hxm, hmax, hRm⟩ := S.exists_extreme_outcomes hS
  have h1m : S.reward o₁ < S.reward oₘ := by rw [hx₁]; exact hxm
  have hR0 : ∀ a, S.reward o₁ ≤ S.expReward a := fun a => by
    rw [hx₁]; exact S.expReward_nonneg a
  set F' : A → StdSimplex ℝ O := fun a => twoPoint S.reward o₁ oₘ (S.expReward a) h1m (hR0 a)
    (hRm a)
  have hF' : S.Compatible F' := fun a => expectedUtility_twoPoint_mean _ _ _ _ _ _ _
  have hF'eu : ∀ (d : O → ℝ) a, expectedUtility d (F' a) =
      d o₁ + (d oₘ - d o₁) / S.reward oₘ * S.expReward a := fun d a =>
    Lemma3.expectedUtility_twoPoint_of_eq_zero _ _ _ _ _ hx₁
  have hφm : 0 < curvedTransform lam (S.reward oₘ) := curvedTransform_pos hxm
  have hφ1 : curvedTransform lam (S.reward o₁) = 0 := by
    rw [hx₁]; exact curvedTransform_zero_right lam
  rcases lt_or_ge (t oₘ) (t o₁) with hlt | hle
  · -- Claim 1 (copied from Stage B): the zero contract does at least as well under `F'`
    have h00 : S.affineCurvedContract 0 0 lam = S.affineContract 0 0 := by
      funext j; simp [AmbiguousSetting.affineCurvedContract, AmbiguousSetting.affineContract]
    refine ⟨F', hF', 0, 0, le_rfl, le_rfl, ?_⟩
    rw [h00]
    obtain ⟨i, hi⟩ := Lemma3.exists_implements_affineContract hS (le_refl (0 : ℝ)) le_rfl
    have hi' := hi F' hF'
    have hci : S.cost i = 0 := by
      obtain ⟨z, hz⟩ := hS.2.2.2.2.1.2.2
      have h := hi'.1.1 z
      simp only [Model.agentUtility, AmbiguousSetting.payment_affineContract hF',
        AmbiguousSetting.cost_toModel, hz] at h
      linarith [S.cost_nonneg i]
    have hRi : ∀ k, S.expReward i ≤ S.expReward k :=
      hS.2.2.2.2.1.1.reward_le_of_cost_eq_zero S.cost_nonneg hci
    have hd : ∀ o, (t - S.affineContract 0 0) o = t o := fun o => by
      simp [AmbiguousSetting.affineContract]
    refine Lemma3.payoff_le_affineContract hS hF' ht hi' (fun k => ?_) ?_
    · rw [hF'eu, hF'eu, hd, hd]
      have hs : (t oₘ - t o₁) / S.reward oₘ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hlt.le) hxm.le
      nlinarith [hRi k]
    · exact le_expectedUtility_of_forall_le (fun o => by rw [hd]; exact ht o) _
  · -- `t` and the affine-curved contract through `(0, t₁)`, `(x_m, t_m)` pay the same under `F'`
    set α₀ := t o₁
    set α₁ := (t oₘ - t o₁) / curvedTransform lam (S.reward oₘ) with hα₁def
    refine ⟨F', hF', α₀, α₁, ht o₁, div_nonneg (sub_nonneg.2 hle) hφm.le, le_of_eq ?_⟩
    refine payoff_congr (M := S.toModel F') (M' := S.toModel F') (fun _ => rfl) (fun _ => rfl)
      (fun a => ?_)
    rw [AmbiguousSetting.payment_toModel, AmbiguousSetting.payment_toModel, hF'eu, hF'eu]
    simp only [AmbiguousSetting.affineCurvedContract, hφ1, mul_zero, add_zero]
    rw [hα₁def]
    field_simp
    ring

-- EXPECTED FALSE: PORTING §4 instance S, as an ambiguous setting with `T = Φ(ln 2)` (`m = 3`, so
-- the compatible `F` is unique): `t = linearWage (1/7)` earns `48/7`, while every affine-curved
-- contract of curvature `ln 2` earns at most `CURat = 1`. The witness does not depend on
-- `m = 3`: with a fourth, unused outcome (e.g. `x = 20`) the refutation is unchanged, since strict
-- convexity of `2^x` still forces the second action's law (auditor C, round 1). So it is not an
-- artifact of `IsAmbiguous`'s `3 ≤ card O`.
/-- **Port of DRT Lemma 3 (reading B).** (PORTING #20(B).) The principal knows `R_a` and
`T_a = Φ_a(λ)` for a fixed curvature `λ`: for every limited-liability contract `t` there are
distributions `F` compatible with `S` and `T` and an affine-curved contract with `α₀, α₁ ≥ 0`
whose payoff under `F` is at least that of `t`. Hypothesis ported: `IsAmbiguous` becomes
`IsAmbiguousAt lam T` (PORTING §1.3). -/
def port_lemma3_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ t : O → ℝ, Model.LimitedLiability t →
      ∃ F, S.CompatibleAt lam T F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
        payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)

theorem port_lemma3_b_verdict : ¬ port_lemma3_b := by
  -- Witness E (auditor E; not the comment's witness S) at `λ = log 4`, `T = Φ(log 4)` under
  -- `F^A`: the linear contract `1/5` earns `≥ 4/5` under every compatible `F`, while every
  -- affine-curved contract of curvature `log 4` with `α₀, α₁ ≥ 0` earns `≤ 1/2` under every `F`
  -- compatible with `S` and `T`.
  intro h
  have hS := PortLemma3.isAmbiguousAt_eAmb
  obtain ⟨F, hF, α₀, α₁, h₀, h₁, hle⟩ := h PortLemma3.eAmb (Real.log 4) PortLemma3.eT hS
    (PortLemma3.eAmb.linearContract (1 / 5)) (fun j => mul_nonneg (by norm_num) (hS.1.2.1 j))
  have h1 := PortLemma3.le_payoff_linearContract hF.1
  have h2 := PortLemma3.payoff_affineCurvedContract_le hF h₀ h₁
  linarith

end CurvedContracts
