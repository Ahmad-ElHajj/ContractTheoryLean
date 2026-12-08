/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Example 35: a convex optimum at a finite curvature (§8)

Source: main.tex §8, Example 35.
Blueprint: `blueprint/curved/ExConvex.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `ex_convex_values`: not flagged (main.tex's claim).
* `ex_convex_curved`: not flagged (main.tex's claim).
* `ex_convex_optimum`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Example 35 (convex optimum at a finite curvature), setting and linear part.**
`y = (1, 2, 3)`, `c = (0, 0.3, 1.5)`: welfare `(1, 1.7, 1.5)`, so `OPT = W = 1.7`. Linear: action 2
needs `α = 0.3` and yields `2(1 − 0.3) = 1.4`; action 3 needs `α = 1.2`; so `LIN = 1.4`. -/
def ex_convex_values : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    IsSetting M ∧ (∀ i, welfare M i = ![1, 17/10, 3/2] i) ∧ OPT M = 17/10 ∧
    maxWelfare M = 17/10 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 1} (3/10) ∧
    Implements M (linearWage M (3/10)) 1 ∧ payoff M (linearWage M (3/10)) = 7/5 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 2} (6/5) ∧ ALG M = 7/5

theorem ex_convex_values_verdict : ex_convex_values := by
  sorry

/-- **main.tex Example 35, curved part.** `λ̄_2 = log((1.5 − 0.3)/(0.3 − 0)) = log 4` and, on
`Λ_2`, `P_2(λ) = 0.3 (1 + e^{−λ})`, so `U_2(λ) = 1.7 − 0.3 e^{−λ}` increases from `1.4` at `λ = 0`
to `1.625 = 13/8` at `λ = log 4`, where action 2 drops out and `U*` falls to (exactly) `1.425 =
57/40` (the limit from the right), rising again towards `y_3 − c_3 = 1.5`. "Increases" is read as
strictly increasing on `Λ_2` (fix pass 2, reading convention). -/
def ex_convex_curved : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    curvatureThreshold M 1 = ((Real.log 4 : ℝ) : EReal) ∧
    (∀ lam ∈ curvatureSet M 1, minCurvedPayment M lam 1 = 3/10 * (1 + Real.exp (-lam))) ∧
    (∀ lam ∈ curvatureSet M 1, curvedUtility M lam 1 = 17/10 - 3/10 * Real.exp (-lam)) ∧
    StrictMonoOn (fun lam => curvedUtility M lam 1) (curvatureSet M 1) ∧
    curvedUtility M 0 1 = 7/5 ∧ curvedUtility M (Real.log 4) 1 = 13/8 ∧
    (∀ lam : ℝ, Real.log 4 < lam → lam ∉ curvatureSet M 1) ∧
    Tendsto (bestCurvedValue M) (𝓝[>] (Real.log 4)) (𝓝 (57/40)) ∧
    StrictMonoOn (bestCurvedValue M) (Set.Ioi (Real.log 4)) ∧
    Tendsto (bestCurvedValue M) atTop (𝓝 (3/2))

theorem ex_convex_curved_verdict : ex_convex_curved := by
  sorry

/-- **main.tex Example 35, optimum.** `LIN = 1.4 < CUR = 1.625 < OPT = 1.7`, attained (only) at
`(α*, λ*) = (log 4 / 40, log 4) ≈ (0.0347, 1.386)`, with payments `t = (3/40, 3/8, 63/40) ≈
(0.075, 0.375, 1.575)`, at which the agent is indifferent among all three actions (utility
`3/40`). -/
def ex_convex_optimum : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    ALG M = 7/5 ∧ CUR M = 13/8 ∧ OPT M = 17/10 ∧ ALG M < CUR M ∧ CUR M < OPT M ∧
    payoff M (curvedWage M (Real.log 4 / 40) (Real.log 4)) = CUR M ∧
    (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) = CUR M →
      α = Real.log 4 / 40 ∧ lam = Real.log 4) ∧
    curvedWage M (Real.log 4 / 40) (Real.log 4) = ![3/40, 3/8, 63/40] ∧
    ∀ i, M.agentUtility (curvedWage M (Real.log 4 / 40) (Real.log 4)) i = 3/40

theorem ex_convex_optimum_verdict : ex_convex_optimum := by
  sorry

end CurvedContracts
