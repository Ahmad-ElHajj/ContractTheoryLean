/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# DRT Lemma 6: at most n − 1 positive payments (App. A.3)

Blueprint: `blueprint/Lemma6.md`.
The statement is identical to `lemma6` in `Showcase.lean`.

## Proof

DRT argue through basic feasible solutions of LP (11). Mathlib has no theory of vertices of
polyhedra, so we use a direct support-reduction argument instead.

* `Lemma6.exists_dir`: if the support `S` of a wage has more than `n − 1` outcomes, a dimension
  count gives a nonzero direction `d`, vanishing off `S`, that changes every expected payment by
  the same amount (`payment d j = payment d a` for all `j`). Moving along `d` therefore keeps
  every IC difference `payment · a − payment · j` fixed.
* `Lemma6.exists_minPay_supp_lt`: for a minimum-payment wage `w`, small steps `w ± s • d` stay
  feasible, so minimality forces `payment d a = 0`; stepping until the first positive payment
  hits zero gives another minimum-payment wage with strictly smaller support.
* `lemma6`: strong induction on the size of the support.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Lemma6

variable {A O : Type*} [Fintype A] [Fintype O] (M : Model A O)

omit [Fintype A] in
/-- Expected payment is linear in the contract. -/
theorem payment_add_smul (w d : O → ℝ) (s : ℝ) (j : A) :
    M.payment (w + s • d) j = M.payment w j + s * M.payment d j := by
  simp only [Model.payment, expectedUtility, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun o _ => by ring

/-- If `S` has more than `n − 1` outcomes, some nonzero direction `d`, vanishing off `S`, changes
the expected payment of every action by the same amount. It is a kernel vector of the `n − 1` IC
rows of LP (11) together with the coordinates outside `S`. -/
theorem exists_dir [DecidableEq A] [DecidableEq O] (a : A) (S : Finset O)
    (hcard : Fintype.card A - 1 < S.card) :
    ∃ d : O → ℝ, d ≠ 0 ∧ (∀ j, M.payment d j = M.payment d a) ∧ ∀ o, o ∉ S → d o = 0 := by
  let f : (O → ℝ) →ₗ[ℝ] ({j : A // j ≠ a} → ℝ) × ({o : O // o ∉ S} → ℝ) :=
    (M.minPayMatrix a).mulVecLin.prod (LinearMap.funLeft ℝ ℝ Subtype.val)
  have hlt : Module.finrank ℝ (({j : A // j ≠ a} → ℝ) × ({o : O // o ∉ S} → ℝ)) <
      Module.finrank ℝ (O → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_coe]
    have hS : S.card ≤ Fintype.card O := Finset.card_le_univ S
    omega
  obtain ⟨d, hd, hd0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  rw [LinearMap.mem_ker, Prod.ext_iff] at hd
  obtain ⟨h1, h2⟩ := hd
  refine ⟨d, hd0, fun j => ?_, fun o ho => congrFun h2 ⟨o, ho⟩⟩
  by_cases hj : j = a
  · rw [hj]
  · have h : (M.minPayMatrix a).mulVec d ⟨j, hj⟩ = 0 := congrFun h1 ⟨j, hj⟩
    rw [M.minPayMatrix_mulVec] at h
    linarith

/-- One support-reduction step: a minimum-payment wage with more than `n − 1` positive payments
can be replaced by one with strictly fewer positive payments. -/
theorem exists_minPay_supp_lt {z : A} (hz : M.cost z = 0) {a : A} {w : O → ℝ}
    (hw : M.IsMinPay 0 w a)
    (hcard : Fintype.card A - 1 < (Finset.univ.filter (fun o => 0 < w o)).card) :
    ∃ w', M.IsMinPay 0 w' a ∧
      (Finset.univ.filter (fun o => 0 < w' o)).card <
        (Finset.univ.filter (fun o => 0 < w o)).card := by
  classical
  set S := Finset.univ.filter (fun o => 0 < w o) with hS
  have memS : ∀ o, o ∈ S ↔ 0 < w o := fun o => by simp [hS]
  obtain ⟨⟨hLL, hBR, -⟩, hmin⟩ := hw
  obtain ⟨d, hd0, hdj, hdS⟩ := exists_dir M a S hcard
  -- The outcomes of `S` where `d` is nonzero; the first to hit zero along `d` is `o'`.
  have hT : (S.filter (fun o => d o ≠ 0)).Nonempty := by
    obtain ⟨o, ho⟩ := Function.ne_iff.mp hd0
    refine ⟨o, Finset.mem_filter.mpr ⟨?_, ho⟩⟩
    by_contra h
    exact ho (hdS o h)
  obtain ⟨o', ho'T, ho'min⟩ := Finset.exists_min_image _ (fun o => w o / |d o|) hT
  obtain ⟨ho'S, ho'd⟩ := Finset.mem_filter.mp ho'T
  have hwo' : 0 < w o' := (memS o').1 ho'S
  set ε := w o' / |d o'| with hε
  have hεpos : 0 < ε := div_pos hwo' (abs_pos.mpr ho'd)
  -- Every step of size at most `ε` along `d` keeps limited liability and weak IC.
  have hfeas : ∀ s : ℝ, |s| ≤ ε →
      Model.LimitedLiability (w + s • d) ∧ M.BestResponse (w + s • d) a := by
    intro s hs
    refine ⟨fun o => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hdo : d o = 0
      · rw [hdo, mul_zero, add_zero]
        exact hLL o
      · have hoS : o ∈ S := by
          by_contra h
          exact hdo (hdS o h)
        have hle : ε ≤ w o / |d o| := ho'min o (Finset.mem_filter.mpr ⟨hoS, hdo⟩)
        have h1 : ε * |d o| ≤ w o := (le_div_iff₀ (abs_pos.mpr hdo)).mp hle
        have h2 : |s * d o| ≤ ε * |d o| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        linarith [neg_abs_le (s * d o)]
    · rw [Model.bestResponse_iff] at hBR ⊢
      intro j
      rw [payment_add_smul, payment_add_smul, hdj j]
      linarith [hBR j]
  -- Minimality of `w` in both directions forces `payment d a = 0`.
  have hpay : ∀ s : ℝ, |s| ≤ ε → M.payment w a ≤ M.payment w a + s * M.payment d a := by
    intro s hs
    obtain ⟨h1, h2⟩ := hfeas s hs
    rw [← payment_add_smul]
    exact hmin _ h1 h2 (M.participates_of_zero_cost h1 hz h2)
  have hda : M.payment d a = 0 := by
    have h1 := hpay ε (by rw [abs_of_pos hεpos])
    have h2 := hpay (-ε) (by rw [abs_neg, abs_of_pos hεpos])
    have h3 : ε * M.payment d a = 0 := le_antisymm (by linarith) (by linarith)
    exact (mul_eq_zero.mp h3).resolve_left hεpos.ne'
  -- Step until the payment at `o'` hits zero.
  set s₀ := -(w o' / d o') with hs₀
  have hs₀ε : |s₀| ≤ ε := by rw [hs₀, abs_neg, abs_div, abs_of_pos hwo']
  obtain ⟨hLL', hBR'⟩ := hfeas s₀ hs₀ε
  refine ⟨w + s₀ • d, ⟨⟨hLL', hBR', M.participates_of_zero_cost hLL' hz hBR'⟩,
    fun v hv hbv hpv => ?_⟩, ?_⟩
  · rw [payment_add_smul, hda, mul_zero, add_zero]
    exact hmin v hv hbv hpv
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨o', ho'S, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, not_lt]
      rw [hs₀, neg_mul, div_mul_cancel₀ _ ho'd, add_neg_cancel]
    · intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at ho
      rw [memS]
      by_contra h
      rw [hdS o (by rwa [memS]), mul_zero, add_zero] at ho
      exact h ho

end Lemma6

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 6.** Every implementable action has a minimum-payment contract (up to tie-breaking,
as in LP (11)) with at most `n − 1` positive payments. -/
theorem lemma6 (hM : IsSetting M) (a : A) (ha : M.WeaklyImplementable a) :
    ∃ t, M.IsMinPay 0 t a ∧ Set.ncard {o | 0 < t o} ≤ Fintype.card A - 1 := by
  classical
  obtain ⟨z, hz⟩ := hM.2.2.2
  obtain ⟨w₀, hw₀⟩ := M.exists_minPay_of_zero_cost hz ha
  -- Strong induction on the number of positive payments.
  suffices h : ∀ (k : ℕ) (w : O → ℝ), M.IsMinPay 0 w a →
      (Finset.univ.filter (fun o => 0 < w o)).card = k →
      ∃ t, M.IsMinPay 0 t a ∧
        (Finset.univ.filter (fun o => 0 < t o)).card ≤ Fintype.card A - 1 by
    obtain ⟨t, ht, hcard⟩ := h _ w₀ hw₀ rfl
    refine ⟨t, ht, ?_⟩
    have hset : {o | 0 < t o} = ↑(Finset.univ.filter (fun o => 0 < t o)) := by
      ext o
      simp
    rw [hset, Set.ncard_coe_finset]
    exact hcard
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw hk
    by_cases hle : k ≤ Fintype.card A - 1
    · exact ⟨w, hw, hk ▸ hle⟩
    · obtain ⟨w', hw', hlt⟩ := Lemma6.exists_minPay_supp_lt M hz hw (by omega)
      exact ih _ (hk ▸ hlt) w' hw' rfl

end

end LinearContractTheory
