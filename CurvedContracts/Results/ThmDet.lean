/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Thm 17: deterministic outcomes (§5)

Source: main.tex §5, Theorem 17: main statement, equal spacing, (a)–(d).
Blueprint: `blueprint/curved/ThmDet.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_det`: not flagged (main.tex's claim).
* `thm_det_equal_spacing`: not flagged (main.tex's claim).
* `thm_det_a`: not flagged (main.tex's claim).
* `thm_det_b`: not flagged (main.tex's claim).
* `thm_det_c`: not flagged (main.tex's claim).
* `thm_det_d`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Thm 17 (deterministic outcomes), main statement.** If action `i` yields reward `y_i`
surely, `y_1 < ⋯ < y_n` and `0 = c_1 < ⋯ < c_n`, then `Λ_1 = Λ_n = ℝ`, and for `1 < i < n`,
`Λ_i = (−∞, λ̄_i]` with `λ̄_i = min_{k<i<l} λ_{kil}`, where `λ_{kil}` is the unique solution of
`φ_λ(y_l − y_i)/φ_{−λ}(y_i − y_k) = (c_l − c_i)/(c_i − c_k)` (eq. (2)). Actions are `Fin (n + 1)`:
`Λ_1` is `curvatureSet M 0` and `Λ_n` is `curvatureSet M (Fin.last n)`. -/
def thm_det : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      curvatureSet M 0 = Set.univ ∧ curvatureSet M (Fin.last n) = Set.univ ∧
      ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
        (∀ k l : Fin (n + 1), k < i → i < l → ∃! lam : ℝ,
          curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
            (M.cost l - M.cost i) / (M.cost i - M.cost k)) ∧
        ∃ lbar : ℝ, curvatureSet M i = Set.Iic lbar ∧
          IsLeast {lam | ∃ k l : Fin (n + 1), k < i ∧ i < l ∧
            curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
              (M.cost l - M.cost i) / (M.cost i - M.cost k)} lbar

theorem thm_det_verdict : thm_det := by
  sorry

/-- **main.tex Thm 17, equal spacing.** If `y_l − y_i = y_i − y_k = d`, then
`λ_{kil} = (1/d) log((c_l − c_i)/(c_i − c_k))`: it is the unique solution of eq. (2). -/
def thm_det_equal_spacing : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ k i l : Fin (n + 1), k < i → i < l → ∀ d : ℝ,
      y l - y i = d → y i - y k = d → ∀ lam : ℝ,
        (curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
            (M.cost l - M.cost i) / (M.cost i - M.cost k) ↔
          lam = 1 / d * Real.log ((M.cost l - M.cost i) / (M.cost i - M.cost k)))

theorem thm_det_equal_spacing_verdict : thm_det_equal_spacing := by
  sorry

/-- **main.tex Thm 17(a).** Every action is implementable by a sufficiently concave curved
contract, and the set of implementable actions shrinks monotonically as `λ` increases, down to
`{1, n}`. -/
def thm_det_a : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      (∃ L : ℝ, ∀ lam ≤ L, ∀ i, lam ∈ curvatureSet M i) ∧
      Antitone (fun lam => {i | lam ∈ curvatureSet M i}) ∧
      ∃ L : ℝ, ∀ lam ≥ L, {i | lam ∈ curvatureSet M i} = {0, Fin.last n}

theorem thm_det_a_verdict : thm_det_a := by
  sorry

/-- **main.tex Thm 17(b).** Action `i` (`1 < i < n`) is linearly implementable iff `λ̄_i ≥ 0`. -/
def thm_det_b : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
      (0 ∈ curvatureSet M i ↔ 0 ≤ curvatureThreshold M i)

theorem thm_det_b_verdict : thm_det_b := by
  sorry

/-- **main.tex Thm 17(c).** For `i > 1`, the minimal payment implementing `i` at `λ ∈ Λ_i` is
`P_i(λ) = max_{k<i} (c_i − c_k)/(1 − φ_λ(y_k)/φ_λ(y_i))` (`detPayment`); this formula is
non-increasing in `λ`, strictly decreasing if (at every `λ`) the maximum is attained at some `k`
with `y_k > 0`; it tends to `∞` as `λ → −∞` when `y_1 > 0`, and to `c_i` (first best) as
`λ → +∞`.

The monotonicity and the limits are stated for the formula on all of `ℝ` (for an interior `i`,
`Λ_i` is bounded above, so `λ → +∞` only makes sense for the formula). -/
def thm_det_c : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ i : Fin (n + 1), 0 < i →
      (∀ lam ∈ curvatureSet M i, minCurvedPayment M lam i = detPayment M y i lam) ∧
      Antitone (detPayment M y i) ∧
      ((∀ lam : ℝ, ∃ k : Fin (n + 1), k < i ∧ 0 < y k ∧
          detPayment M y i lam =
            (M.cost i - M.cost k) / (1 - curvedTransform lam (y k) / curvedTransform lam (y i))) →
        StrictAnti (detPayment M y i)) ∧
      (0 < y 0 → Tendsto (detPayment M y i) atBot atTop) ∧
      Tendsto (detPayment M y i) atTop (𝓝 (M.cost i))

theorem thm_det_c_verdict : thm_det_c := by
  sorry

/-- **main.tex Thm 17(d).** The best curvature for implementing an interior action `i` is exactly
the threshold `λ̄_i`, and `CUR = max {y_1, max_{1<i<n} (y_i − P_i(λ̄_i)), y_n − c_n}`, where the last
value is a supremum approached as `λ → ∞` (`U_n(λ) → y_n − c_n`). (With no interior action the
empty maximum is Lean's `0 ≤ y_1`, which does not change the outer maximum.) -/
def thm_det_d : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      (∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
        (curvatureThreshold M i).toReal ∈ curvatureSet M i ∧
        ∀ lam ∈ curvatureSet M i,
          curvedUtility M lam i ≤ curvedUtility M (curvatureThreshold M i).toReal i) ∧
      CUR M = max (y 0) (max
        (⨆ i : {i : Fin (n + 1) // 0 < i ∧ i < Fin.last n},
          (y i - minCurvedPayment M (curvatureThreshold M i).toReal i))
        (y (Fin.last n) - M.cost (Fin.last n))) ∧
      Tendsto (fun lam => curvedUtility M lam (Fin.last n)) atTop
        (𝓝 (y (Fin.last n) - M.cost (Fin.last n)))

theorem thm_det_d_verdict : thm_det_d := by
  sorry

end CurvedContracts
