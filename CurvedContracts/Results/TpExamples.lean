/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex §5.2, opening paragraph: TP₂ and TP₃ examples

Source: main.tex §5.2, opening paragraph (exponential families, deterministic technologies).
Blueprint: `blueprint/curved/TpExamples.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `tp_exponential_family`: not flagged (main.tex's claim).
* `tp3_deterministic`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace TpExamples

/-- **M4.** An ordered minor of a 0/1 matrix whose rows are point masses at strictly increasing
columns `σ` is `0` or `1`, hence nonnegative. If some row of the minor is zero the determinant
vanishes; otherwise each row `d` has its `1` at a column `f d` with `s (f d) = σ (r d)`, `f` is
strictly increasing, so `f = id` and the minor is the identity. -/
theorem det_submatrix_single_nonneg {p n m : ℕ} (σ : Fin n → Fin m) (hσ : StrictMono σ)
    (r : Fin p ↪o Fin n) (s : Fin p ↪o Fin m) :
    0 ≤ ((Matrix.of fun a j => if j = σ a then (1 : ℝ) else 0).submatrix r s).det := by
  by_cases hrow : ∃ d, ∀ e, s e ≠ σ (r d)
  · obtain ⟨d, hd⟩ := hrow
    rw [Matrix.det_eq_zero_of_row_eq_zero d fun e => by simp [hd e]]
  · push Not at hrow
    choose f hf using hrow
    have hfm : StrictMono f := fun d d' h => by
      have : s (f d) < s (f d') := by rw [hf, hf]; exact hσ (r.strictMono h)
      exact s.lt_iff_lt.1 this
    have hid : f = id := hfm.eq_id
    have hB : (Matrix.of fun a j => if j = σ a then (1 : ℝ) else 0).submatrix r s = 1 := by
      ext d e
      have hd : σ (r d) = s d := by rw [← hf d, hid]; rfl
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hd, Matrix.one_apply,
        s.injective.eq_iff, eq_comm]
    rw [hB, Matrix.det_one]
    exact zero_le_one

/-- A deterministic technology with strictly increasing `y`, over outcomes with strictly
increasing rewards, has law matrix `F a j = [j = σ a]` for a strictly increasing `σ`. -/
theorem lawMatrix_eq_single {n m : ℕ} {M : Model (Fin n) (Fin m)} {y : Fin n → ℝ}
    (hx : StrictMono M.reward) (hdet : IsDeterministic M y) (hy : StrictMono y) :
    ∃ σ : Fin n → Fin m, StrictMono σ ∧
      lawMatrix M = Matrix.of fun a j => if j = σ a then (1 : ℝ) else 0 := by
  have hex : ∀ a, ∃ j, (M.law a).weights j ≠ 0 := fun a => by
    by_contra h
    push Not at h
    have := (M.law a).total_of_fintype
    simp [h] at this
  choose σ hσ using hex
  have hzero : ∀ a j, j ≠ σ a → (M.law a).weights j = 0 := fun a j hj => by
    by_contra h
    exact hj (hx.injective ((hdet a j h).trans (hdet a (σ a) (hσ a)).symm))
  have hone : ∀ a, (M.law a).weights (σ a) = 1 := fun a => by
    have := (M.law a).total_of_fintype
    rwa [Finset.sum_eq_single (σ a) (fun j _ hj => hzero a j hj) (by simp)] at this
  refine ⟨σ, fun a a' h => ?_, ?_⟩
  · have : M.reward (σ a) < M.reward (σ a') := by
      rw [hdet a _ (hσ a), hdet a' _ (hσ a')]; exact hy h
    exact hx.lt_iff_lt.1 this
  · ext a j
    simp only [lawMatrix, Matrix.of_apply]
    split_ifs with h
    · rw [h, hone]
    · exact hzero a j h

end TpExamples

/-- **main.tex §5.2, opening paragraph (exponential families).** "Exponential families
`F_{ij} ∝ b_j e^{θ_i s_j}` with `θ_i, s_j` increasing are TP_k for every `k`": every ordered minor,
of every order, of the law matrix is nonnegative. (`b_j ≥ 0`; the law fixes the normalizing
constant. A fact about laws, so no setting is assumed.) "Increasing" is read as strictly
increasing (fix pass 2, reading convention); here it strengthens a hypothesis. -/
def tp_exponential_family : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)) (b s : Fin m → ℝ) (θ : Fin n → ℝ),
    (∀ j, 0 ≤ b j) → StrictMono θ → StrictMono s →
    (∀ i j, (M.law i).weights j =
      b j * Real.exp (θ i * s j) / ∑ j' : Fin m, b j' * Real.exp (θ i * s j')) →
      ∀ p : ℕ, MinorsNonneg p (lawMatrix M)

theorem tp_exponential_family_verdict : tp_exponential_family := by
  sorry

/-- **main.tex §5.2, opening paragraph (deterministic technologies).** "Deterministic technologies
with increasing `y_i` are TP₃ as well" (outcomes sorted by increasing reward, as in §5.2). A fact
about laws, so no setting is assumed. "Increasing `y_i`" is read as strictly increasing (fix
pass 2, reading convention); here it strengthens a hypothesis. -/
def tp3_deterministic : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)) (y : Fin n → ℝ),
    StrictMono M.reward → IsDeterministic M y → StrictMono y → IsTP3 M

theorem tp3_deterministic_verdict : tp3_deterministic := by
  intro n m M y hx hdet hy
  obtain ⟨σ, hσ, hF⟩ := TpExamples.lawMatrix_eq_single hx hdet hy
  refine ⟨fun r s => ?_, fun r s => ?_⟩ <;>
    rw [hF] <;> exact TpExamples.det_submatrix_single_nonneg σ hσ r s

end CurvedContracts
