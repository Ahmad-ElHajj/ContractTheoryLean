/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi

/-!
# main.tex Prop 6: ex-post affordability (§2)

Source: main.tex §2, Proposition 6 and its last sentence.
Blueprint: `blueprint/curved/PropExpost.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_expost`: not flagged (main.tex's claim).
* `prop_expost_convex`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropExpost

/-- Chord slopes: `Y φ_λ(y) ≤ y φ_λ(Y)` when `λ y ≤ λ Y` (`y, Y > 0`), since
`φ_λ(y)/y = φ_{λy}(1)` and `u ↦ φ_u(1)` is increasing. -/
theorem mul_curvedTransform_le {lam y Y : ℝ} (hy : 0 < y) (hY : 0 < Y) (h : lam * y ≤ lam * Y) :
    Y * curvedTransform lam y ≤ y * curvedTransform lam Y := by
  rw [curvedTransform_eq_mul_one lam y, curvedTransform_eq_mul_one lam Y]
  have hg : curvedTransform (lam * y) 1 ≤ curvedTransform (lam * Y) 1 :=
    strictMono_curvedTransform_one.monotone h
  have := mul_le_mul_of_nonneg_left hg (mul_pos hy hY).le
  linarith

/-- If `α φ_λ(Y) ≤ Y` at a pivot `Y > 0` whose chord slope dominates those of the positive rewards,
then `α φ_λ(x_j) ≤ x_j` at every outcome. -/
theorem forall_le_of_pivot {O : Type*} (x : O → ℝ) (hx : ∀ j, 0 ≤ x j) {lam α Y : ℝ}
    (hY : 0 < Y) (hαY : α * curvedTransform lam Y ≤ Y)
    (hpiv : ∀ j, 0 < x j → Y * curvedTransform lam (x j) ≤ x j * curvedTransform lam Y) :
    ∀ j, α * curvedTransform lam (x j) ≤ x j := by
  intro j
  rcases (hx j).eq_or_lt with h | h
  · rw [← h, curvedTransform_zero_right, mul_zero]
  · have hφY : 0 < curvedTransform lam Y := curvedTransform_pos hY
    have hφj : 0 < curvedTransform lam (x j) := curvedTransform_pos h
    refine le_of_mul_le_mul_right ?_ hφY
    calc α * curvedTransform lam (x j) * curvedTransform lam Y
        = (α * curvedTransform lam Y) * curvedTransform lam (x j) := by ring
      _ ≤ Y * curvedTransform lam (x j) := mul_le_mul_of_nonneg_right hαY hφj.le
      _ ≤ x j * curvedTransform lam Y := hpiv j h

/-- The pivot characterization: with `Y = x_{j₀} > 0` a pivot as above,
`(∀ j, α φ_λ(x_j) ≤ x_j) ↔ α ≤ Y/φ_λ(Y)`. -/
theorem forall_le_iff_of_pivot {O : Type*} (x : O → ℝ) (hx : ∀ j, 0 ≤ x j) {lam α Y : ℝ}
    {j₀ : O} (hj₀ : x j₀ = Y) (hY : 0 < Y)
    (hpiv : ∀ j, 0 < x j → Y * curvedTransform lam (x j) ≤ x j * curvedTransform lam Y) :
    (∀ j, α * curvedTransform lam (x j) ≤ x j) ↔ α ≤ Y / curvedTransform lam Y := by
  have hφY : 0 < curvedTransform lam Y := curvedTransform_pos hY
  constructor
  · intro h
    have := h j₀
    rw [hj₀] at this
    exact (le_div_iff₀ hφY).2 this
  · intro h
    exact forall_le_of_pivot x hx hY ((le_div_iff₀ hφY).1 h) hpiv

end PropExpost

open PropExpost

/-- **main.tex Prop 6 (ex-post affordability).** Linear contracts with `α ≤ 1` satisfy
`t_j ≤ x_j`. For curved contracts (`α ≥ 0`), with `x⁺_min` the smallest positive reward:
`t_j ≤ x_j ∀ j` iff `α ≤ x_max/φ_λ(x_max)` (`≤ 1`) when `λ > 0`, and iff
`α ≤ x⁺_min/φ_λ(x⁺_min)` (`≥ 1`) when `λ < 0`.

The curved part assumes some reward is positive: `x⁺_min` must exist, and otherwise
`x_max/φ_λ(x_max)` is the junk value `0/0 = 0`. -/
def prop_expost : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) →
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ j, α * x j ≤ x j) ∧
    ((∃ j, 0 < x j) → ∀ α lam : ℝ, 0 ≤ α →
      (0 < lam →
        ((∀ j, α * curvedTransform lam (x j) ≤ x j) ↔
          α ≤ maxReward x / curvedTransform lam (maxReward x)) ∧
        maxReward x / curvedTransform lam (maxReward x) ≤ 1) ∧
      (lam < 0 →
        ((∀ j, α * curvedTransform lam (x j) ≤ x j) ↔
          α ≤ minPosReward x / curvedTransform lam (minPosReward x)) ∧
        1 ≤ minPosReward x / curvedTransform lam (minPosReward x)))

theorem prop_expost_verdict : prop_expost := by
  intro O _ x hx
  refine ⟨fun α _ hα1 j => mul_le_of_le_one_left (hx j) hα1, ?_⟩
  rintro ⟨j₁, hj₁⟩ α lam _
  have : Nonempty O := ⟨j₁⟩
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · -- `λ > 0`: the pivot is `x_max`
    obtain ⟨jm, hjm⟩ := exists_eq_ciSup_of_finite (f := x)
    have hle : ∀ j, x j ≤ maxReward x := fun j => le_ciSup (Finite.bddAbove_range x) j
    have hX : 0 < maxReward x := hj₁.trans_le (hle j₁)
    refine ⟨forall_le_iff_of_pivot x hx hjm hX fun j hj =>
      mul_curvedTransform_le hj hX (mul_le_mul_of_nonneg_left (hle j) hl.le), ?_⟩
    exact (div_le_one (curvedTransform_pos hX)).2 (le_curvedTransform hl.le hX.le)
  · -- `λ < 0`: the pivot is `x⁺_min`
    have : Nonempty {j // 0 < x j} := ⟨⟨j₁, hj₁⟩⟩
    obtain ⟨⟨jm, hjm0⟩, hjm⟩ := exists_eq_ciInf_of_finite (f := fun j : {j // 0 < x j} => x j)
    have hle : ∀ j (hj : 0 < x j), minPosReward x ≤ x j := fun j hj =>
      ciInf_le (Finite.bddBelow_range (fun j : {j // 0 < x j} => x j)) ⟨j, hj⟩
    have hm : 0 < minPosReward x := by
      have : x jm = minPosReward x := hjm
      rw [← this]; exact hjm0
    refine ⟨forall_le_iff_of_pivot x hx (j₀ := jm) hjm hm fun j hj =>
      mul_curvedTransform_le hj hm (mul_le_mul_of_nonpos_left (hle j hj) hl.le), ?_⟩
    exact (one_le_div (curvedTransform_pos hm)).2 (curvedTransform_le hl.le hm.le)

/-- **main.tex Prop 6, last sentence.** "A convex contract with `α` close to `1` pays more than the
realised reward on high outcomes": for `λ > 0` there is `δ > 0` such that every `α > 1 − δ` pays
more than `x_max` at the top outcome. -/
def prop_expost_convex : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → (∃ j, 0 < x j) →
    ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∀ α : ℝ, 1 - δ < α → maxReward x < α * curvedTransform lam (maxReward x)

theorem prop_expost_convex_verdict : prop_expost_convex := by
  rintro O _ x - ⟨j₁, hj₁⟩ lam hl
  have : Nonempty O := ⟨j₁⟩
  have hX : 0 < maxReward x := hj₁.trans_le (le_ciSup (Finite.bddAbove_range x) j₁)
  have hφ : 0 < curvedTransform lam (maxReward x) := curvedTransform_pos hX
  have hlt : maxReward x / curvedTransform lam (maxReward x) < 1 :=
    (div_lt_one hφ).2 (lt_curvedTransform_self hl hX.ne')
  refine ⟨1 - maxReward x / curvedTransform lam (maxReward x), by linarith, fun α hα => ?_⟩
  exact (div_lt_iff₀ hφ).1 (by linarith)

end CurvedContracts
