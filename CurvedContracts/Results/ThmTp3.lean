/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Transfer
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# main.tex Thm 18: monotone implementability under TP₃ (§5)

Source: main.tex §5, Theorem 18.
Blueprint: `blueprint/curved/ThmTp3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_tp3`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace ThmTp3

open Matrix Equiv Finset

section CauchyBinet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Step 1 of `det_mul`, rectangular: `det (A * B) = ∑_f (∏_i B (f i) i) det (A_{·, f})`. -/
theorem det_mul_eq_sum {p : ℕ} (A : Matrix (Fin p) ι ℝ) (B : Matrix ι (Fin p) ℝ) :
    (A * B).det = ∑ f : Fin p → ι, (∏ i, B (f i) i) * (A.submatrix id f).det := by
  simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

omit [DecidableEq ι] in
/-- **Symmetrized Cauchy–Binet**: `|Sₚ| · det (A B) = ∑_{f} det (A_{·,f}) det (B_{f,·})`. -/
theorem card_perm_mul_det_mul {p : ℕ} (A : Matrix (Fin p) ι ℝ) (B : Matrix ι (Fin p) ℝ) :
    (Fintype.card (Perm (Fin p)) : ℝ) * (A * B).det =
      ∑ f : Fin p → ι, (A.submatrix id f).det * (B.submatrix f id).det := by
  have hshift : ∀ π : Perm (Fin p), (A * B).det =
      ∑ f : Fin p → ι, (∏ i, B (f (π i)) i) * (A.submatrix id (f ∘ π)).det := by
    intro π
    rw [det_mul_eq_sum]
    exact (Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl ι)) _ _
      (fun f => rfl)).symm
  calc (Fintype.card (Perm (Fin p)) : ℝ) * (A * B).det = ∑ π : Perm (Fin p), (A * B).det := by
        simp
    _ = ∑ π : Perm (Fin p), ∑ f : Fin p → ι,
          (∏ i, B (f (π i)) i) * (A.submatrix id (f ∘ π)).det :=
        Finset.sum_congr rfl fun π _ => hshift π
    _ = ∑ f : Fin p → ι, (A.submatrix id f).det *
          ∑ π : Perm (Fin p), (Perm.sign π : ℝ) * ∏ i, B (f (π i)) i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        have : A.submatrix id (f ∘ π) = (A.submatrix id f).submatrix id π := rfl
        rw [this, det_permute']
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [det_apply' (B.submatrix f id)]
        simp [submatrix_apply]

omit [Fintype ι] in
/-- Each term of the symmetrized Cauchy–Binet sum is nonnegative as soon as all ordered maximal
minors of `A` and of `B` are. -/
theorem det_submatrix_mul_nonneg {p : ℕ} [LinearOrder ι] (A : Matrix (Fin p) ι ℝ)
    (B : Matrix ι (Fin p) ℝ)
    (hA : ∀ s : Fin p → ι, StrictMono s → 0 ≤ (A.submatrix id s).det)
    (hB : ∀ s : Fin p → ι, StrictMono s → 0 ≤ (B.submatrix s id).det) (f : Fin p → ι) :
    0 ≤ (A.submatrix id f).det * (B.submatrix f id).det := by
  by_cases hf : Function.Injective f
  · set σ := Tuple.sort f
    have hs : StrictMono (f ∘ σ) :=
      (Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective)
    have hA' : (A.submatrix id (f ∘ σ)).det = Perm.sign σ * (A.submatrix id f).det := by
      rw [show A.submatrix id (f ∘ σ) = (A.submatrix id f).submatrix id σ from rfl, det_permute']
    have hB' : (B.submatrix (f ∘ σ) id).det = Perm.sign σ * (B.submatrix f id).det := by
      rw [show B.submatrix (f ∘ σ) id = (B.submatrix f id).submatrix σ id from rfl, det_permute]
    have hsq : ((Perm.sign σ : ℤ) : ℝ) * (Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    have := mul_nonneg (hA _ hs) (hB _ hs)
    rw [hA', hB'] at this
    calc 0 ≤ _ := this
      _ = ((Perm.sign σ : ℤ) : ℝ) * (Perm.sign σ : ℤ) *
            ((A.submatrix id f).det * (B.submatrix f id).det) := by ring
      _ = _ := by rw [hsq, one_mul]
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hf
      obtain ⟨i, j, h1, h2⟩ := hf
      exact ⟨i, j, h1, h2⟩
    rw [det_zero_of_column_eq hne (fun k => by simp [hij]), zero_mul]

/-- **Cauchy–Binet positivity**: if all ordered maximal minors of `A` and of `B` are nonnegative,
so is `det (A B)`. -/
theorem det_mul_nonneg_of_minors {p : ℕ} [LinearOrder ι] (A : Matrix (Fin p) ι ℝ)
    (B : Matrix ι (Fin p) ℝ)
    (hA : ∀ s : Fin p → ι, StrictMono s → 0 ≤ (A.submatrix id s).det)
    (hB : ∀ s : Fin p → ι, StrictMono s → 0 ≤ (B.submatrix s id).det) :
    0 ≤ (A * B).det := by
  have h := card_perm_mul_det_mul A B
  have hc : (0 : ℝ) < Fintype.card (Perm (Fin p)) := by exact_mod_cast Fintype.card_pos
  have : 0 ≤ (Fintype.card (Perm (Fin p)) : ℝ) * (A * B).det :=
    h ▸ Finset.sum_nonneg fun f _ => det_submatrix_mul_nonneg A B hA hB f
  exact (mul_nonneg_iff_of_pos_left hc).1 this

end CauchyBinet

/-- The `3 × 3` minors of `(1, φ_λ(x), φ_{λ'}(x))` are nonnegative for `λ ≤ λ'` and `x₁ < x₂ < x₃`
(translation `φ(x₁ + d) = φ(x₁) + e^{λx₁} φ(d)` and the TP₂ kernel `P-KER`). -/
theorem phi_minor_nonneg {lam lam' x₁ x₂ x₃ : ℝ} (hl : lam ≤ lam') (h12 : x₁ < x₂)
    (h23 : x₂ < x₃) :
    0 ≤ (curvedTransform lam x₂ - curvedTransform lam x₁) *
          (curvedTransform lam' x₃ - curvedTransform lam' x₁) -
        (curvedTransform lam x₃ - curvedTransform lam x₁) *
          (curvedTransform lam' x₂ - curvedTransform lam' x₁) := by
  have e : ∀ (μ x : ℝ), curvedTransform μ x - curvedTransform μ x₁ =
      Real.exp (μ * x₁) * curvedTransform μ (x - x₁) := by
    intro μ x
    have := curvedTransform_add' μ x₁ (x - x₁)
    rw [add_sub_cancel] at this
    rw [this]; ring
  rw [e lam x₂, e lam x₃, e lam' x₂, e lam' x₃]
  have hk := curvedTransform_kernel (lam := lam) (lam' := lam') (sub_pos.2 h12).le
    (sub_lt_sub_right h23 x₁) hl
  have hpos : 0 ≤ Real.exp (lam * x₁) * Real.exp (lam' * x₁) := by positivity
  have := mul_nonneg hpos (sub_nonneg.2 hk)
  linarith [this]

/-- The rows `![k, i, l]` of a triple `k < i < l` are strictly increasing. -/
theorem strictMono_vecTriple {n : ℕ} {k i l : Fin n} (hki : k < i) (hil : i < l) :
    StrictMono (![k, i, l] : Fin 3 → Fin n) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  fin_cases j <;> simpa

/-- The **Cauchy–Binet determinant** `Δ ≥ 0` (main.tex Thm 18, step 2): under TP₃ and strictly
increasing rewards, for `k < i < l` and `λ ≤ λ'`, with `a = Φ(λ)` and `b = Φ(λ')`,
`(a_i − a_k)(b_l − b_k) − (a_l − a_k)(b_i − b_k) ≥ 0`. -/
theorem expTransfer_det_nonneg {n m : ℕ} {M : Model (Fin n) (Fin m)} (hx : StrictMono M.reward)
    (h3 : IsTP3 M) {k i l : Fin n} (hki : k < i) (hil : i < l) {lam lam' : ℝ}
    (hl : lam ≤ lam') :
    0 ≤ (expTransfer M lam i - expTransfer M lam k) *
          (expTransfer M lam' l - expTransfer M lam' k) -
        (expTransfer M lam l - expTransfer M lam k) *
          (expTransfer M lam' i - expTransfer M lam' k) := by
  set A : Matrix (Fin 3) (Fin m) ℝ := (lawMatrix M).submatrix ![k, i, l] id with hAdef
  set B : Matrix (Fin m) (Fin 3) ℝ :=
    fun j => ![1, curvedTransform lam (M.reward j), curvedTransform lam' (M.reward j)] with hBdef
  have hr := strictMono_vecTriple hki hil
  have hA : ∀ s : Fin 3 → Fin m, StrictMono s → 0 ≤ (A.submatrix id s).det := by
    intro s hs
    exact h3.2 (OrderEmbedding.ofStrictMono _ hr) (OrderEmbedding.ofStrictMono s hs)
  have hB : ∀ s : Fin 3 → Fin m, StrictMono s → 0 ≤ (B.submatrix s id).det := by
    intro s hs
    have h := phi_minor_nonneg hl (hx (hs (show (0 : Fin 3) < 1 by decide)))
      (hx (hs (show (1 : Fin 3) < 2 by decide)))
    have hBs : ∀ a b, B.submatrix s id a b =
        ![1, curvedTransform lam (M.reward (s a)), curvedTransform lam' (M.reward (s a))] b :=
      fun _ _ => rfl
    rw [Matrix.det_fin_three]
    simp only [hBs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith [h]
  have hAB := det_mul_nonneg_of_minors A B hA hB
  have hentry : ∀ (a : Fin n) (c : Fin 3), ∑ j, (M.law a).weights j * B j c =
      ![1, expTransfer M lam a, expTransfer M lam' a] c := by
    intro a c
    fin_cases c
    · simp [B, StdSimplex.total_of_fintype]
    · simp [B, expTransfer_eq_sum]
    · simp [B, expTransfer_eq_sum]
  rw [Matrix.det_fin_three] at hAB
  simp only [Matrix.mul_apply, A, submatrix_apply, lawMatrix, id] at hAB
  simp only [hentry] at hAB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hAB
  linarith [hAB]

/-- **Step 2**: `r_{kil}(λ) = (Φ_l − Φ_i)/(Φ_i − Φ_k)` is monotone in `λ` under TP₃. -/
theorem monotone_ratio {n m : ℕ} {M : Model (Fin n) (Fin m)} (hx : StrictMono M.reward)
    (h3 : IsTP3 M) (hinj : Function.Injective M.law) {k i l : Fin n} (hki : k < i)
    (hil : i < l) :
    Monotone (fun lam => (expTransfer M lam l - expTransfer M lam i) /
      (expTransfer M lam i - expTransfer M lam k)) := by
  intro lam lam' hl
  have hΦ := expTransfer_strictMono_of_isTP2 hx h3.1 hinj
  have ha : 0 < expTransfer M lam i - expTransfer M lam k := sub_pos.2 (hΦ lam hki)
  have hb : 0 < expTransfer M lam' i - expTransfer M lam' k := sub_pos.2 (hΦ lam' hki)
  have hΔ := expTransfer_det_nonneg hx h3 hki hil hl
  simp only
  rw [div_le_div_iff₀ ha hb]
  nlinarith [hΔ]

end ThmTp3

/-- **main.tex Thm 18 (monotone implementability under TP₃).** Let `F` be TP₃ with distinct rows
and `0 = c_1 < ⋯ < c_n` (outcomes sorted by increasing reward). Then for all `λ`,
`Φ_1(λ) < ⋯ < Φ_n(λ)`, and for all `k < i < l` the ratio
`r_{kil}(λ) = (Φ_l(λ) − Φ_i(λ))/(Φ_i(λ) − Φ_k(λ))` is non-decreasing in `λ`. Consequently
`Λ_i = {λ : r_{kil}(λ) ≤ (c_l − c_i)/(c_i − c_k) ∀ k < i < l}` is a closed down-set,
`Λ_i = (−∞, λ̄_i]` for some `λ̄_i ∈ [−∞, +∞]`, and the set of implementable actions is
non-increasing in `λ`. -/
def thm_tp3 : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsTP3Setting M →
    (∀ lam : ℝ, StrictMono (fun i => expTransfer M lam i)) ∧
    (∀ k i l : Fin n, k < i → i < l →
      Monotone (fun lam => (expTransfer M lam l - expTransfer M lam i) /
        (expTransfer M lam i - expTransfer M lam k))) ∧
    (∀ i : Fin n, curvatureSet M i =
      {lam | ∀ k l : Fin n, k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)}) ∧
    (∀ i : Fin n, IsClosed (curvatureSet M i) ∧
      curvatureSet M i = {lam : ℝ | (lam : EReal) ≤ curvatureThreshold M i}) ∧
    Antitone (fun lam => {i | lam ∈ curvatureSet M i})

theorem thm_tp3_verdict : thm_tp3 := by
  intro n m M hM
  obtain ⟨-, hx, h3, hinj, hc⟩ := hM
  have hΦ : ∀ lam : ℝ, StrictMono (fun i => expTransfer M lam i) :=
    expTransfer_strictMono_of_isTP2 hx h3.1 hinj
  have hmono := fun (k i l : Fin n) (hki : k < i) (hil : i < l) =>
    ThmTp3.monotone_ratio hx h3 hinj hki hil
  have hpair : ∀ i : Fin n, curvatureSet M i =
      {lam | ∀ k l : Fin n, k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) /
            (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)} := fun i =>
    Set.ext fun lam => mem_curvatureSet_iff_pairwise M lam (hΦ lam) hc i
  -- down-set
  have hdown : ∀ (i : Fin n) {lam lam' : ℝ}, lam ≤ lam' → lam' ∈ curvatureSet M i →
      lam ∈ curvatureSet M i := by
    intro i lam lam' hl h
    rw [hpair i] at h ⊢
    intro k l hki hil
    exact (hmono k i l hki hil hl).trans (h k l hki hil)
  -- closed
  have hclosed : ∀ i : Fin n, IsClosed (curvatureSet M i) := by
    intro i
    rw [hpair i]
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun hki =>
      isClosed_iInter fun hil => isClosed_le ?_ continuous_const
    exact ((continuous_expTransfer_lam M l).sub (continuous_expTransfer_lam M i)).div
      ((continuous_expTransfer_lam M i).sub (continuous_expTransfer_lam M k))
      (fun lam => (sub_pos.2 (hΦ lam hki)).ne')
  refine ⟨hΦ, hmono, hpair, fun i => ⟨hclosed i, ?_⟩, ?_⟩
  · ext lam
    simp only [Set.mem_ofPred_eq]
    refine ⟨le_curvatureThreshold M, fun hle => ?_⟩
    rcases (curvatureSet M i).eq_empty_or_nonempty with he | hne
    · rw [(curvatureThreshold_eq_bot_iff M).2 he] at hle
      exact absurd (le_bot_iff.1 hle) (EReal.coe_ne_bot lam)
    by_cases hbdd : BddAbove (curvatureSet M i)
    · rw [curvatureThreshold_coe M hne hbdd, EReal.coe_le_coe_iff] at hle
      exact hdown i hle ((hclosed i).csSup_mem hne hbdd)
    · rw [not_bddAbove_iff] at hbdd
      obtain ⟨y, hy, hly⟩ := hbdd lam
      exact hdown i hly.le hy
  · intro lam lam' hl a ha
    exact hdown a hl ha

end CurvedContracts
