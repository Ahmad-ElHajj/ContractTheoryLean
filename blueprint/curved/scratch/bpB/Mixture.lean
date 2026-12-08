import CurvedContracts.Results.PropCarry
import LinearContractTheory.Prelims
import LinearContractTheory.Results.Proposition3

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory

namespace CurvedContracts.BpB

variable {A O : Type*}

theorem payment_curvedWage' [Fintype O] (M : Model A O) (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a := by
  simp only [Model.payment, expectedUtility, curvedWage, expTransfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bestResponse_curvedWage_iff' [Fintype O] (M : Model A O) {α lam : ℝ} {a : A} :
    M.BestResponse (curvedWage M α lam) a ↔
      ∀ b, α * expTransfer M lam b - M.cost b ≤ α * expTransfer M lam a - M.cost a := by
  simp only [Model.BestResponse, Model.agentUtility, payment_curvedWage']

open Classical in
/-- main.tex Prop 13(d) = port of DRT Prop 2, hypothesis-free, via
`Proposition3.farkas_of_rowSum_eq_zero` (rows: rivals + the row `−α ≤ 0`; columns `Fin 2`,
`α = w 0 − w 1`). -/
theorem notMem_curvatureSet_iff [Fintype A] [Fintype O] (M : Model A O) (lam : ℝ) (a : A) :
    lam ∉ curvatureSet M a ↔
      ∃ μ : StdSimplex ℝ {j : A // j ≠ a},
        expTransfer M lam a ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
          expectedUtility (fun j => M.cost j.val) μ < M.cost a := by
  constructor
  · intro hnot
    by_contra hno
    let D : Option {j : A // j ≠ a} → Fin 2 → ℝ := fun r =>
      r.elim ![-1, 1] (fun k => ![expTransfer M lam k.val - expTransfer M lam a, -(expTransfer M lam k.val - expTransfer M lam a)])
    let d : Option {j : A // j ≠ a} → ℝ := fun r => r.elim 0 (fun k => M.cost k.val - M.cost a)
    have hD : ∀ r, ∑ o, D r o = 0 := by
      rintro (_ | k) <;> simp [D, Fin.sum_univ_two]
    have H : ∀ y : Option {j : A // j ≠ a} → ℝ, (∀ r, 0 ≤ y r) →
        (∀ o, ∑ r, D r o * y r = 0) → 0 ≤ ∑ r, d r * y r := by
      intro y hy hcol
      by_contra hneg
      push Not at hneg
      set ys : {j : A // j ≠ a} → ℝ := fun k => y (some k) with hys
      have hd : ∑ r, d r * y r = ∑ k, (M.cost k.val - M.cost a) * ys k := by
        rw [Fintype.sum_option]; simp [d, ys]
      have h0 := hcol 0
      rw [Fintype.sum_option] at h0
      simp only [D, Option.elim_none, Option.elim_some, Matrix.cons_val_zero] at h0
      have hΦsum : 0 ≤ ∑ k, (expTransfer M lam k.val - expTransfer M lam a) * ys k := by
        have := hy none; simp only [ys]; linarith
      have hpos : 0 < ∑ k, ys k := by
        rcases (Finset.sum_nonneg fun k _ => hy (some k) : 0 ≤ ∑ k, ys k).lt_or_eq with h | h
        · exact h
        · exfalso
          have hz : ∀ k, ys k = 0 := fun k =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hy (some k))).1 h.symm k
              (Finset.mem_univ _)
          rw [hd] at hneg
          simp [hz] at hneg
      obtain ⟨μ, hμ⟩ := Proposition3.exists_stdSimplex_normalize ys (fun k => hy (some k)) hpos
      refine hno ⟨μ, ?_, ?_⟩
      · rw [hμ, le_div_iff₀ hpos]
        have : ∑ k, (expTransfer M lam k.val - expTransfer M lam a) * ys k = ∑ k, ys k * expTransfer M lam k.val - expTransfer M lam a * ∑ k, ys k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
      · rw [hμ, div_lt_iff₀ hpos]
        have : ∑ k, (M.cost k.val - M.cost a) * ys k =
            ∑ k, ys k * M.cost k.val - M.cost a * ∑ k, ys k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
    obtain ⟨w, hw0, hw⟩ := Proposition3.farkas_of_rowSum_eq_zero D d hD H
    apply hnot
    show ∃ α : ℝ, 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a
    refine ⟨w 0 - w 1, ?_, (bestResponse_curvedWage_iff' M).2 fun b => ?_⟩
    · have := hw none
      simp [D, d, Fin.sum_univ_two] at this
      linarith
    · by_cases hb : b = a
      · rw [hb]
      · have := hw (some ⟨b, hb⟩)
        simp only [D, d, Option.elim_some, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at this
        nlinarith
  · rintro ⟨μ, h1, h2⟩ ⟨α, hα, hbr⟩
    have hb := (bestResponse_curvedWage_iff' M).1 hbr
    have hle : expectedUtility (fun j : {j : A // j ≠ a} =>
        α * expTransfer M lam j.val - M.cost j.val) μ ≤ α * expTransfer M lam a - M.cost a :=
      by apply expectedUtility_le_of_forall_le; intro j; exact hb j.val
    have hlin : expectedUtility (fun j : {j : A // j ≠ a} =>
        α * expTransfer M lam j.val - M.cost j.val) μ =
        α * expectedUtility (fun j => expTransfer M lam j.val) μ -
          expectedUtility (fun j => M.cost j.val) μ := by
      simp only [expectedUtility, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have := mul_le_mul_of_nonneg_left h1 hα
    linarith

end CurvedContracts.BpB
