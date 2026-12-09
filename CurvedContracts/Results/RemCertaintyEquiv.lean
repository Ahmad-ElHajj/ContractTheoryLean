/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Transfer

/-!
# main.tex Remark 8: certainty equivalents (§3)

Source: main.tex §3, Remark 8 (both parts).
Blueprint: `blueprint/curved/RemCertaintyEquiv.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `rem_certainty_equiv`: not flagged (main.tex's claim).
* `rem_certainty_equiv_monotone`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Remark 8 (certainty equivalents), first part.** `Φ_a(λ) = φ_λ(κ_a(λ))`, so for fixed
`λ` the ranking of actions by expected transfer is the ranking by `κ_a(λ)`. -/
def rem_certainty_equiv : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    (∀ lam, expTransfer M lam a = curvedTransform lam (certaintyEquiv M lam a)) ∧
    ∀ (lam : ℝ) (b : A),
      expTransfer M lam a ≤ expTransfer M lam b ↔ certaintyEquiv M lam a ≤ certaintyEquiv M lam b

theorem rem_certainty_equiv_verdict : rem_certainty_equiv := by
  intro A O _ _ M _ a
  refine ⟨fun lam => expTransfer_eq_curvedTransform_certaintyEquiv M lam a, fun lam b => ?_⟩
  rw [expTransfer_eq_curvedTransform_certaintyEquiv M lam a,
    expTransfer_eq_curvedTransform_certaintyEquiv M lam b]
  exact (strictMono_curvedTransform lam).le_iff_le

/-- **main.tex Remark 8, second part.** `κ_a` is non-decreasing in `λ` and moves from `min supp`
(`λ → −∞`) through the mean (`λ = 0`, by definition) to `max supp` (`λ → +∞`) of the reward
distribution of `a`. -/
def rem_certainty_equiv_monotone : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    Monotone (fun l => certaintyEquiv M l a) ∧
      Tendsto (fun l => certaintyEquiv M l a) atBot (𝓝 (bottomReward M a)) ∧
      Tendsto (fun l => certaintyEquiv M l a) atTop (𝓝 (topReward M a))

namespace RemCertaintyEquiv

variable {A O : Type*} [Fintype O] (M : Model A O)

/-- For `λ ≠ 0`, `κ_a(λ)` is the secant slope of `log M_a` from `0`. -/
private theorem certaintyEquiv_eq_slope {lam : ℝ} (hl : lam ≠ 0) (a : A) :
    certaintyEquiv M lam a =
      (Real.log (mgf M lam a) - Real.log (mgf M 0 a)) / (lam - 0) := by
  rw [certaintyEquiv, ite_eq_right hl, mgf_zero, Real.log_one, sub_zero, sub_zero]

theorem monotone_certaintyEquiv (a : A) : Monotone fun l => certaintyEquiv M l a := by
  intro l l' hll'
  simp only
  rcases eq_or_ne l 0 with rfl | hl
  · rcases eq_or_ne l' 0 with rfl | hl'
    · exact le_rfl
    · rw [certaintyEquiv_zero]
      exact expReward_le_certaintyEquiv M (lt_of_le_of_ne hll' (Ne.symm hl')) a
  · rcases eq_or_ne l' 0 with rfl | hl'
    · rw [certaintyEquiv_zero]
      exact certaintyEquiv_le_expReward M (lt_of_le_of_ne hll' hl) a
    · rw [certaintyEquiv_eq_slope M hl, certaintyEquiv_eq_slope M hl']
      exact (convexOn_log_mgf M a).secant_mono (Set.mem_univ 0) (Set.mem_univ l)
        (Set.mem_univ l') hl hl' hll'

theorem tendsto_certaintyEquiv_atTop (a : A) :
    Tendsto (fun l => certaintyEquiv M l a) atTop (𝓝 (topReward M a)) := by
  have hp := topProb_pos M a
  have hlow : Tendsto (fun l : ℝ => topReward M a + Real.log (topProb M a) / l) atTop
      (𝓝 (topReward M a)) := by
    have h0 : Tendsto (fun l : ℝ => Real.log (topProb M a) / l) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := topReward M a)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    rw [certaintyEquiv, ite_eq_right hl.ne', le_div_iff₀ hl]
    have h1 := topProb_mul_exp_le_mgf M l a
    have h2 : Real.log (topProb M a * Real.exp (l * topReward M a)) ≤ Real.log (mgf M l a) :=
      Real.log_le_log (mul_pos hp (Real.exp_pos _)) h1
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have : (topReward M a + Real.log (topProb M a) / l) * l =
        Real.log (topProb M a) + l * topReward M a := by
      rw [add_mul, div_mul_cancel₀ _ hl.ne']
      ring
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    rw [certaintyEquiv, ite_eq_right hl.ne', div_le_iff₀ hl]
    have h1 := mgf_le_exp_topReward M hl.le a
    have h2 : Real.log (mgf M l a) ≤ Real.log (Real.exp (l * topReward M a)) :=
      Real.log_le_log (mgf_pos M l a) h1
    rw [Real.log_exp] at h2
    linarith

theorem tendsto_certaintyEquiv_atBot (a : A) :
    Tendsto (fun l => certaintyEquiv M l a) atBot (𝓝 (bottomReward M a)) := by
  have hp := bottomProb_pos M a
  have hup : Tendsto (fun l : ℝ => bottomReward M a + Real.log (bottomProb M a) / l) atBot
      (𝓝 (bottomReward M a)) := by
    have h0 : Tendsto (fun l : ℝ => Real.log (bottomProb M a) / l) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atBot tendsto_id
    simpa using (tendsto_const_nhds (x := bottomReward M a)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with l hl
    rw [certaintyEquiv, ite_eq_right hl.ne, le_div_iff_of_neg hl]
    have h1 := mgf_le_exp_bottomReward M hl.le a
    have h2 : Real.log (mgf M l a) ≤ Real.log (Real.exp (l * bottomReward M a)) :=
      Real.log_le_log (mgf_pos M l a) h1
    rw [Real.log_exp] at h2
    linarith
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with l hl
    rw [certaintyEquiv, ite_eq_right hl.ne, div_le_iff_of_neg hl]
    have h1 := bottomProb_mul_exp_le_mgf M l a
    have h2 : Real.log (bottomProb M a * Real.exp (l * bottomReward M a)) ≤
        Real.log (mgf M l a) :=
      Real.log_le_log (mul_pos hp (Real.exp_pos _)) h1
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have : (bottomReward M a + Real.log (bottomProb M a) / l) * l =
        Real.log (bottomProb M a) + l * bottomReward M a := by
      rw [add_mul, div_mul_cancel₀ _ hl.ne]
      ring
    linarith

end RemCertaintyEquiv

theorem rem_certainty_equiv_monotone_verdict : rem_certainty_equiv_monotone := by
  intro A O _ _ M _ a
  exact ⟨RemCertaintyEquiv.monotone_certaintyEquiv M a,
    RemCertaintyEquiv.tendsto_certaintyEquiv_atBot M a,
    RemCertaintyEquiv.tendsto_certaintyEquiv_atTop M a⟩

end CurvedContracts
