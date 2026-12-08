/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Remark 23: curved versus general implementability (§5)

Source: main.tex §5, Remark 23; with the companion `rem_curved_vs_general_ne` (fix pass 2, not in
main.tex).
Blueprint: `blueprint/curved/RemCurvedVsGeneral.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `rem_curved_vs_general`: **suspect**: probably false (see the `-- SUSPECT` comment).
* `rem_curved_vs_general_ne`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- SUSPECT: the equivalence with monotone implementability fails at `c_H = c_A`. Then the middle
-- action is not curved-implementable (the constraint against `H` forces `α = 0`, and the one
-- against the first action then fails since `c_A > 0`), but the monotone contract
-- `t = (0, c_A, c_A)` makes it a best response (all three actions give the agent `0`).
-- main.tex's (and the proposal's) "implementable" is "a best response", i.e. DRT's
-- `MonotonelyImplementable`.
/-- **main.tex Remark 23 (curved versus general implementability).** In the deterministic
three-action instance `y = (0, 1, 2)`, `c = (0, c_A, c_H)`, the middle action has
`Λ = (−∞, log(c_H/c_A − 1)]`; it is curved-implementable iff `c_H > c_A`, which is exactly when
it is implementable by a monotone contract; it is linearly implementable only if `c_H ≥ 2 c_A`.

Stated for the instance, without `IsSetting`: the remark ranges over `c_H ≤ c_A`, which A1
excludes. `0 < c_A` is assumed (the formula divides by `c_A`); the formula for `Λ` is stated where
it is meaningful, `c_H > c_A`. -/
def rem_curved_vs_general : Prop :=
  ∀ (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ), IsThreeActionDetInstance M cA cH → 0 < cA →
    (cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1))) ∧
    (CurvedImplementable M 1 ↔ cA < cH) ∧
    (MonotonelyImplementable M 1 ↔ cA < cH) ∧
    (0 ∈ curvatureSet M 1 → 2 * cA ≤ cH)

theorem rem_curved_vs_general_verdict : rem_curved_vs_general := by
  sorry

/-- **Companion (repaired variant) of `rem_curved_vs_general`; not in main.tex.** As
`rem_curved_vs_general`, with the added hypothesis `c_A ≠ c_H`. It excludes the tie identified by
auditors B, D and E (round 1, F5/F6): at `c_A = c_H` the monotone contract `t = (0, c_A, c_A)`
makes the middle action a best response (all three actions give the agent `0`), while
`c_A < c_H` fails. -/
def rem_curved_vs_general_ne : Prop :=
  ∀ (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ), IsThreeActionDetInstance M cA cH → 0 < cA →
    cA ≠ cH →
    (cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1))) ∧
    (CurvedImplementable M 1 ↔ cA < cH) ∧
    (MonotonelyImplementable M 1 ↔ cA < cH) ∧
    (0 ∈ curvatureSet M 1 → 2 * cA ≤ cH)

theorem rem_curved_vs_general_ne_verdict : rem_curved_vs_general_ne := by
  sorry

end CurvedContracts
