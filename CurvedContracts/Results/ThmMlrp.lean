/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Results.EqPayment

/-!
# main.tex Thm 26: under MLRP, convexity makes every action cheaper (§6)

Source: main.tex §6, Theorem 26.
Blueprint: `blueprint/curved/ThmMlrp.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_mlrp`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace ThmMlrp

/-- TP₂ gives index-ordered MLR (a copy of the private lemma of `Prelims.Transfer`). -/
theorem likelihoodRatioMonotone_of_isTP2 {A O : Type*} [LinearOrder A] [LinearOrder O]
    [Fintype O] {M : Model A O} (h : IsTP2 M) {a a' : A} (haa' : a < a') :
    LikelihoodRatioMonotone (M.law a').weights (M.law a).weights := by
  intro j j' hjj'
  have hr : StrictMono (![a, a'] : Fin 2 → A) := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using haa'
  have hs : StrictMono (![j, j'] : Fin 2 → O) := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using hjj'
  have := h (OrderEmbedding.ofStrictMono _ hr) (OrderEmbedding.ofStrictMono _ hs)
  rw [Matrix.det_fin_two] at this
  simp [lawMatrix] at this
  linarith

/-- `P-KER`: the kernel `(y, λ) ↦ φ_λ(y)` is TP₂ on `y ≥ 0`: for `0 ≤ a < b` and `λ ≤ λ'`,
`φ_λ'(a) φ_λ(b) ≤ φ_λ(a) φ_λ'(b)`. -/
theorem kernel_nonneg {a b l l' : ℝ} (ha : 0 ≤ a) (hab : a < b) (hll' : l ≤ l') :
    0 ≤ curvedTransform l a * curvedTransform l' b - curvedTransform l b * curvedTransform l' a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [curvedTransform_zero_right]
  have hb : 0 < b := ha.trans hab
  have h1 : curvedTransform l' a / curvedTransform l' b ≤ curvedTransform l a / curvedTransform l b :=
    (strictAnti_curvedTransform_ratio ha hab).antitone hll'
  have p1 : 0 < curvedTransform l b := curvedTransform_pos hb
  have p2 : 0 < curvedTransform l' b := curvedTransform_pos hb
  rw [div_le_div_iff₀ p2 p1] at h1
  linarith

/-- `P-KER`, strict: for `0 < a < b` and `λ < λ'`. -/
theorem kernel_pos {a b l l' : ℝ} (ha : 0 < a) (hab : a < b) (hll' : l < l') :
    0 < curvedTransform l a * curvedTransform l' b - curvedTransform l b * curvedTransform l' a := by
  have hb : 0 < b := ha.trans hab
  have h1 : curvedTransform l' a / curvedTransform l' b < curvedTransform l a / curvedTransform l b :=
    strictAnti_curvedTransform_ratio ha hab hll'
  have p1 : 0 < curvedTransform l b := curvedTransform_pos hb
  have p2 : 0 < curvedTransform l' b := curvedTransform_pos hb
  rw [div_lt_div_iff₀ p2 p1] at h1
  linarith

/-- Step 4, cross-multiplied: under TP₂ with `0 ≤ x` strictly increasing, `k < i` and `λ ≤ λ'`,
`Φ_k(λ') Φ_i(λ) ≤ Φ_k(λ) Φ_i(λ')`. -/
theorem expTransfer_cross_le {n m : ℕ} {M : Model (Fin n) (Fin m)} (hr : ∀ j, 0 ≤ M.reward j)
    (hx : StrictMono M.reward) (h2 : IsTP2 M) {k i : Fin n} (hki : k < i) {l l' : ℝ}
    (hll' : l ≤ l') :
    expTransfer M l' k * expTransfer M l i ≤ expTransfer M l k * expTransfer M l' i := by
  have hlr := likelihoodRatioMonotone_of_isTP2 h2 hki
  have := binet_cauchy_two_nonneg (fun j => (M.law k).weights j) (fun j => (M.law i).weights j)
    (fun j => curvedTransform l (M.reward j)) (fun j => curvedTransform l' (M.reward j))
    (fun j j' hjj' => by have := hlr j j' hjj'; linarith)
    (fun j j' hjj' => kernel_nonneg (hr j) (hx hjj') hll')
  simp only [expTransfer_eq_sum]
  linarith

end ThmMlrp

/-- **main.tex Thm 26 (under MLRP, convexity makes every action cheaper).** Let `F` satisfy MLRP
(TP₂) with distinct rows. For `k < i`, `ρ_{ki}(λ)` is non-increasing in `λ`. Hence for every
action `i` the payment `P_i(λ)` is non-increasing, and `U_i(λ)` non-decreasing, on `Λ_i`. -/
def thm_mlrp : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsTP2Setting M →
    (∀ k i : Fin n, k < i → Antitone (fun lam => transferRatio M lam k i)) ∧
    ∀ i : Fin n,
      AntitoneOn (fun lam => minCurvedPayment M lam i) (curvatureSet M i) ∧
        MonotoneOn (fun lam => curvedUtility M lam i) (curvatureSet M i)

theorem thm_mlrp_verdict : thm_mlrp := by
  intro n m M ⟨hM, hx, h2, hinj⟩
  have hr := hM.1
  have hΦ := fun l => expTransfer_strictMono_of_isTP2 hx h2 hinj l
  have hΦpos : ∀ l {k i : Fin n}, k < i → 0 < expTransfer M l i := fun l k i hki =>
    (expTransfer_nonneg M hr l k).trans_lt (hΦ l hki)
  have hρ : ∀ k i : Fin n, k < i → Antitone (fun lam => transferRatio M lam k i) := by
    intro k i hki l l' hll'
    simp only [transferRatio]
    rw [div_le_div_iff₀ (hΦpos l' hki) (hΦpos l hki)]
    exact ThmMlrp.expTransfer_cross_le hr hx h2 hki hll'
  have hcost : ∀ k i : Fin n, k < i → M.cost k < M.cost i := by
    intro k i hki
    have := hΦ 0 hki
    simp only [expTransfer_zero] at this
    exact hM.2.1.2 k i this
  have hP : ∀ i, AntitoneOn (fun lam => minCurvedPayment M lam i) (curvatureSet M i) := by
    intro i l hl l' hl' hll'
    simp only
    rw [eq_payment_verdict M hM i l' hl', max_iSup_le_iff, eq_payment_verdict M hM i l hl]
    refine ⟨le_max_right _ _, fun ⟨k, hk⟩ => ?_⟩
    have hki : k < i := (hΦ l').lt_iff_lt.1 hk
    have hk' : expTransfer M l k < expTransfer M l i := hΦ l hki
    have hρle : transferRatio M l' k i ≤ transferRatio M l k i := hρ k i hki hll'
    have h1 : 0 < 1 - transferRatio M l k i := by
      rw [transferRatio, sub_pos, div_lt_one (hΦpos l hki)]; exact hk'
    refine le_trans ?_ (le_max_of_le_left (le_ciSup
      (f := fun k : {k // expTransfer M l k < expTransfer M l i} =>
        (M.cost i - M.cost k) / (1 - transferRatio M l k i))
      (Finite.bddAbove_range _) ⟨k, hk'⟩))
    exact div_le_div_of_nonneg_left (sub_nonneg.2 (hcost k i hki).le) h1 (by linarith)
  refine ⟨hρ, fun i => ⟨hP i, fun l hl l' hl' hll' => ?_⟩⟩
  have := hP i hl hl' hll'
  simp only [curvedUtility] at this ⊢
  linarith

end CurvedContracts
