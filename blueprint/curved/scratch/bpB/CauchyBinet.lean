import CurvedContracts.Definition
import Mathlib.Data.Fin.Tuple.Sort

open Matrix Equiv Finset

namespace CurvedContracts.BpB

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- Step 1 of `det_mul`, rectangular: `det (A * B) = ∑_f (∏_i B (f i) i) det (A_{·, f})`. -/
theorem det_mul_eq_sum (A : Matrix n ι ℝ) (B : Matrix ι n ℝ) :
    (A * B).det = ∑ f : n → ι, (∏ i, B (f i) i) * (A.submatrix id f).det := by
  simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- **Symmetrized Cauchy–Binet**: `|Sₙ| · det (A B) = ∑_{f : n → ι} det (A_{·,f}) det (B_{f,·})`. -/
theorem card_perm_mul_det_mul (A : Matrix n ι ℝ) (B : Matrix ι n ℝ) :
    (Fintype.card (Perm n) : ℝ) * (A * B).det =
      ∑ f : n → ι, (A.submatrix id f).det * (B.submatrix f id).det := by
  have hshift : ∀ π : Perm n, (A * B).det =
      ∑ f : n → ι, (∏ i, B (f (π i)) i) * (A.submatrix id (f ∘ π)).det := by
    intro π
    rw [det_mul_eq_sum]
    exact (Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl ι)) _ _
      (fun f => rfl)).symm
  calc (Fintype.card (Perm n) : ℝ) * (A * B).det = ∑ π : Perm n, (A * B).det := by
        simp
    _ = ∑ π : Perm n, ∑ f : n → ι, (∏ i, B (f (π i)) i) * (A.submatrix id (f ∘ π)).det :=
        Finset.sum_congr rfl fun π _ => hshift π
    _ = ∑ f : n → ι, (A.submatrix id f).det *
          ∑ π : Perm n, (Perm.sign π : ℝ) * ∏ i, B (f (π i)) i := by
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

/-- Each term of the symmetrized Cauchy–Binet sum is a product of two *ordered* minors, up to the
square of a sign: nonnegative as soon as all ordered minors of `A` and of `B` are. -/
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

/-- Cauchy–Binet positivity: if all ordered maximal minors of `A` and of `B` are nonnegative, so is
`det (A B)`. -/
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

end CurvedContracts.BpB
