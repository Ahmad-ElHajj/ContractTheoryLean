/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction

/-!
# main.tex eq. (3): the minimal payment `P_i(λ)` (§6)

Source: main.tex §6, eq. (3) and the paragraph after it.
Blueprint: `blueprint/curved/EqPayment.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `eq_payment`: not flagged (main.tex's claim).
* `eq_payment_value`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex §6, eq. (3).** For `λ ∈ Λ_i`, the minimal expected payment implementing `i` with
curvature `λ` is `P_i(λ) = max_{k : Φ_k(λ) < Φ_i(λ)} (c_i − c_k)/(1 − ρ_{ki}(λ)) ∨ 0`. (An empty
maximum is Lean's `0`, which the `∨ 0` absorbs.) -/
def eq_payment : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (i : A) (lam : ℝ), lam ∈ curvatureSet M i →
      minCurvedPayment M lam i =
        max (⨆ k : {k : A // expTransfer M lam k < expTransfer M lam i},
          (M.cost i - M.cost k) / (1 - transferRatio M lam k i)) 0

theorem eq_payment_verdict : eq_payment := by
  intro A O _ _ M hM i lam h
  have hr := hM.1
  have hΦnn : ∀ k, 0 ≤ expTransfer M lam k := fun k => expTransfer_nonneg M hr lam k
  rw [minCurvedPayment_eq M hr h]
  obtain ⟨⟨h0, hbr⟩, hleast⟩ := isLeast_minCurvedShare M h
  rw [bestResponse_curvedWage_iff] at hbr
  rcases (hΦnn i).eq_or_lt with hzero | hpos
  · -- `Φ_i = 0`: no `k` has `Φ_k < Φ_i`, and both sides vanish.
    have : IsEmpty {k : A // expTransfer M lam k < expTransfer M lam i} :=
      ⟨fun ⟨k, hk⟩ => by linarith [hΦnn k]⟩
    rw [Real.iSup_of_isEmpty, ← hzero]
    simp
  · have hle : max (⨆ k : {k : A // expTransfer M lam k < expTransfer M lam i},
        (M.cost i - M.cost k) / (1 - transferRatio M lam k i)) 0 ≤
        minCurvedShare M lam i * expTransfer M lam i := by
      rw [max_iSup_le_iff]
      refine ⟨mul_nonneg h0 hpos.le, fun ⟨k, hk⟩ => ?_⟩
      have hden : 0 < 1 - transferRatio M lam k i := by
        rw [transferRatio, sub_pos, div_lt_one hpos]; exact hk
      rw [div_le_iff₀ hden, transferRatio]
      have := hbr k
      have e : minCurvedShare M lam i * expTransfer M lam i *
          (1 - expTransfer M lam k / expTransfer M lam i) =
          minCurvedShare M lam i * expTransfer M lam i -
            minCurvedShare M lam i * expTransfer M lam k := by
        field_simp
      rw [e]; linarith
    refine le_antisymm ?_ hle
    set V := max (⨆ k : {k : A // expTransfer M lam k < expTransfer M lam i},
        (M.cost i - M.cost k) / (1 - transferRatio M lam k i)) 0 with hV
    have hV0 : 0 ≤ V := le_max_right _ _
    have hα' : 0 ≤ V / expTransfer M lam i := div_nonneg hV0 hpos.le
    have hmem : V / expTransfer M lam i ∈
        {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) i} := by
      refine ⟨hα', (bestResponse_curvedWage_iff M lam).2 fun b => ?_⟩
      rcases lt_or_ge (expTransfer M lam b) (expTransfer M lam i) with hb | hb
      · have hden : 0 < 1 - transferRatio M lam b i := by
          rw [transferRatio, sub_pos, div_lt_one hpos]; exact hb
        have hg : (M.cost i - M.cost b) / (1 - transferRatio M lam b i) ≤ V :=
          (le_ciSup (f := fun k : {k : A // expTransfer M lam k < expTransfer M lam i} =>
            (M.cost i - M.cost k) / (1 - transferRatio M lam k i))
            (Finite.bddAbove_range _) ⟨b, hb⟩).trans (le_max_left _ _)
        rw [div_le_iff₀ hden, transferRatio] at hg
        have e : V * (1 - expTransfer M lam b / expTransfer M lam i) =
            V / expTransfer M lam i * expTransfer M lam i -
              V / expTransfer M lam i * expTransfer M lam b := by
          field_simp
        linarith
      · have hαle : V / expTransfer M lam i ≤ minCurvedShare M lam i := by
          rw [div_le_iff₀ hpos]; exact hle
        have := hbr b
        have : (V / expTransfer M lam i - minCurvedShare M lam i) *
            (expTransfer M lam b - expTransfer M lam i) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        nlinarith
    have := hleast hmem
    calc minCurvedShare M lam i * expTransfer M lam i
        ≤ V / expTransfer M lam i * expTransfer M lam i :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = V := div_mul_cancel₀ V hpos.ne'

/-- **main.tex §6, after eq. (3).** `U*(λ) = max_{i : λ ∈ Λ_i} U_i(λ)` is the value of the best
contract with curvature `λ`, and `CUR = sup_λ U*(λ)`. -/
def eq_payment_value : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    (∀ lam : ℝ, CURat M lam = bestCurvedValue M lam) ∧ CUR M = ⨆ lam : ℝ, bestCurvedValue M lam

theorem eq_payment_value_verdict : eq_payment_value := by
  intro A O _ _ M hM
  have key : ∀ lam : ℝ, CURat M lam = bestCurvedValue M lam := by
    intro lam
    have hfin : BddAbove {curvedUtility M lam a | (a) (_ : lam ∈ curvatureSet M a)} :=
      ⟨∑ a, |curvedUtility M lam a|, by
        rintro _ ⟨a, -, rfl⟩
        exact (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |curvedUtility M lam a|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ a))⟩
    obtain ⟨a₀, ha₀⟩ := exists_mem_curvatureSet hM lam
    refine le_antisymm ((isLUB_CURat M lam).2 ?_) (csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_)
    · rintro _ ⟨α, hα, rfl⟩
      obtain ⟨a, ha⟩ := exists_implements_curvedWage hM hα lam
      obtain ⟨hmem, hle⟩ := payoff_le_curvedUtility hM.1 hα ha
      exact hle.trans (le_csSup hfin ⟨a, hmem, rfl⟩)
    · rintro _ ⟨a, ha, rfl⟩
      exact curvedUtility_le_CURat hM ha
  refine ⟨key, ?_⟩
  rw [CUR_eq_iSup_CURat]
  simp only [key]

end CurvedContracts
