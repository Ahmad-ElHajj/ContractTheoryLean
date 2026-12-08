import CurvedContracts
import LinearContractTheory

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts

namespace BpD4

/-- Lemma 3, reading A: the two-point family `F'` on `{x = 0, x_max}` makes every contract
payment-equivalent to the affine-curved contract through its two values. -/
theorem port_lemma3_a_true : port_lemma3_a := by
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
  have hφm : 0 < curvedTransform lam (S.reward oₘ) := DefinitionTests.curvedTransform_pos hxm
  have hφ1 : curvedTransform lam (S.reward o₁) = 0 := by
    rw [hx₁]; exact DefinitionTests.curvedTransform_zero_right lam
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

end BpD4
