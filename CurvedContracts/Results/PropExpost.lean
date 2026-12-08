/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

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
  sorry

/-- **main.tex Prop 6, last sentence.** "A convex contract with `α` close to `1` pays more than the
realised reward on high outcomes": for `λ > 0` there is `δ > 0` such that every `α > 1 − δ` pays
more than `x_max` at the top outcome. -/
def prop_expost_convex : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → (∃ j, 0 < x j) →
    ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∀ α : ℝ, 1 - δ < α → maxReward x < α * curvedTransform lam (maxReward x)

theorem prop_expost_convex_verdict : prop_expost_convex := by
  sorry

end CurvedContracts
