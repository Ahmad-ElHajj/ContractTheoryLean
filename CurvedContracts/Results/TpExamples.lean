/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Results.ThmFinite
import Mathlib.LinearAlgebra.Vandermonde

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

/-- **M2 (total positivity of the exponential kernel).** For strictly increasing `θ` and `σ`,
`det [e^{θ_a σ_d}] > 0`. The determinant never vanishes on the convex set of strictly increasing
pairs (a vanishing determinant gives a nonzero exponential sum with `p` distinct zeros, against
`ThmFinite.expSum_zerosLE`), and it is positive at a Vandermonde point. -/
theorem det_exp_kernel_pos {p : ℕ} {θ σ : Fin p → ℝ} (hθ : StrictMono θ) (hσ : StrictMono σ) :
    0 < (Matrix.of fun a d : Fin p => Real.exp (θ a * σ d)).det := by
  classical
  set f : (Fin p → ℝ) × (Fin p → ℝ) → ℝ :=
    fun x => (Matrix.of fun a d : Fin p => Real.exp (x.1 a * x.2 d)).det with hfdef
  set S : Set ((Fin p → ℝ) × (Fin p → ℝ)) := {x | StrictMono x.1 ∧ StrictMono x.2}
  have hcomb : ∀ {u v : Fin p → ℝ}, StrictMono u → StrictMono v → ∀ {t w : ℝ}, 0 ≤ t → 0 ≤ w →
      t + w = 1 → StrictMono (t • u + w • v) := by
    intro u v hu hv t w ht hw htw i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hu hij
    have h2 := hv hij
    rcases ht.lt_or_eq with ht' | ht'
    · nlinarith [mul_lt_mul_of_pos_left h1 ht', mul_le_mul_of_nonneg_left h2.le hw]
    · have hw' : 0 < w := by linarith
      nlinarith [mul_lt_mul_of_pos_left h2 hw', mul_le_mul_of_nonneg_left h1.le ht]
  have hS : Convex ℝ S := by
    intro x hx y hy t w ht hw htw
    exact ⟨hcomb hx.1 hy.1 ht hw htw, hcomb hx.2 hy.2 ht hw htw⟩
  have hcont : Continuous f := by
    refine Continuous.matrix_det ?_
    exact continuous_pi fun a => continuous_pi fun d => by fun_prop
  have hne : ∀ x ∈ S, f x ≠ 0 := by
    rintro ⟨θ', σ'⟩ ⟨h1, h2⟩ h0
    obtain ⟨γ, hγ, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact absurd (funext fun i => i.elim0) hγ
      · exact hp
    have hz := ThmFinite.expSum_zerosLE h1.injective hγ
    have := hz (Finset.univ.image σ') (fun _ => 1) fun z hz i hi => by
      obtain rfl : i = 0 := by omega
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hz
      have := congrFun hvec d
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [iteratedDeriv_zero]
      rw [← this]
      exact Finset.sum_congr rfl fun a _ => by rw [mul_comm (σ' d)]
    rw [Finset.sum_const, Finset.card_image_of_injective _ h2.injective, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  -- the base point: a Vandermonde matrix
  set x₀ : (Fin p → ℝ) × (Fin p → ℝ) := (fun a => ((a : ℕ) : ℝ), fun d => ((d : ℕ) : ℝ))
  have hx₀ : x₀ ∈ S := ⟨fun a b h => Nat.cast_lt.2 h, fun a b h => Nat.cast_lt.2 h⟩
  have hf₀ : 0 < f x₀ := by
    have hK : (Matrix.of fun a d : Fin p => Real.exp (x₀.1 a * x₀.2 d)) =
        (Matrix.vandermonde fun d : Fin p => Real.exp ((d : ℕ) : ℝ)).transpose := by
      ext a d
      simp [x₀, Matrix.vandermonde_apply, ← Real.exp_nat_mul]
    simp only [f, hK, Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.2 ?_
    exact Real.exp_lt_exp.2 (Nat.cast_lt.2 (Fin.lt_def.1 (Finset.mem_Ioi.1 hj)))
  by_contra hle
  push Not at hle
  have hlt : f (θ, σ) < 0 := lt_of_le_of_ne hle (hne _ ⟨hθ, hσ⟩)
  obtain ⟨x, hxS, hx0⟩ := hS.isPreconnected.intermediate_value (a := (θ, σ)) (b := x₀)
    ⟨hθ, hσ⟩ hx₀ hcont.continuousOn ⟨hlt.le, hf₀.le⟩
  exact hne x hxS hx0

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
  intro n m M b s θ hb hθ hs hw p r c
  classical
  have hZ : ∀ i, 0 < ∑ j', b j' * Real.exp (θ i * s j') := by
    intro i
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_nonneg (hb j) (Real.exp_pos _).le)
      fun h0 => ?_
    have := (M.law i).total_of_fintype
    simp only [hw i, ← h0, div_zero, Finset.sum_const_zero] at this
    norm_num at this
  have hsub : (lawMatrix M).submatrix r c = Matrix.of fun a d =>
      (∑ j', b j' * Real.exp (θ (r a) * s j'))⁻¹ * (b (c d) * Real.exp (θ (r a) * s (c d))) := by
    ext a d
    simp only [Matrix.submatrix_apply, lawMatrix, Matrix.of_apply, hw]
    rw [div_eq_inv_mul]
  have h1 := Matrix.det_mul_column (fun a => (∑ j', b j' * Real.exp (θ (r a) * s j'))⁻¹)
    (Matrix.of fun a d => b (c d) * Real.exp (θ (r a) * s (c d)))
  have h2 := Matrix.det_mul_row (fun d => b (c d))
    (Matrix.of fun a d => Real.exp (θ (r a) * s (c d)))
  simp only [Matrix.of_apply] at h1 h2
  rw [hsub, h1, h2]
  exact mul_nonneg (Finset.prod_nonneg fun a _ => (inv_pos.2 (hZ _)).le)
    (mul_nonneg (Finset.prod_nonneg fun d _ => hb _)
      (TpExamples.det_exp_kernel_pos (hθ.comp r.strictMono) (hs.comp c.strictMono)).le)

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
