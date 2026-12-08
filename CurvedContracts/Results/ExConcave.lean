/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Example 36: concavity helps (§8)

Source: main.tex §8, Example 36.
Blueprint: `blueprint/curved/ExConcave.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `ex_concave_linear`: not flagged (main.tex's claim).
* `ex_concave_curved`: not flagged (main.tex's claim).
* `ex_concave_values`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Example 36 (concavity helps; `α > 1`; supremum not attained), setting and linear
part.** `R_G = 1`, `R_A = 2`. `A` needs `α = 0.5`, giving `1`; `α = 0` gives `R_G = 1`; `LIN = 1`. -/
def ex_concave_linear : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    IsSetting M ∧ expReward M 0 = 1 ∧ expReward M 1 = 2 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 1} (1/2) ∧
    Implements M (linearWage M (1/2)) 1 ∧ payoff M (linearWage M (1/2)) = 1 ∧
    Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧ ALG M = 1

theorem ex_concave_linear_verdict : ex_concave_linear := by
  sorry

/-- **main.tex Example 36, curved part.** `ρ_{GA}(λ) = φ_λ(4)/(4 φ_λ(2)) = (1 + e^{2λ})/4`, so
`U_A(λ) = 2 − 2/(3 − e^{2λ})` (on `Λ_A`), which is decreasing in `λ` (read: strictly, fix
pass 2) and tends to `4/3` as
`λ → −∞`; the limit contract is the "any success" bonus `β = 2/3` of Prop 4(c). The implementing
`α` is `0.60` at `λ = −0.5`, `2.0` at `λ = −3` and `6.7` at `λ = −10`: it exceeds `1` and
diverges.

The implementing `α` is `minCurvedShare`; in closed form it is
`2|λ|/((3 − e^{2λ})(1 − e^{2λ}))`. The three values are stated exactly and with main.tex's
rounding. -/
def ex_concave_curved : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    (∀ lam : ℝ, transferRatio M lam 0 1 = (1 + Real.exp (2 * lam)) / 4) ∧
    (∀ lam ∈ curvatureSet M 1, curvedUtility M lam 1 = 2 - 2 / (3 - Real.exp (2 * lam))) ∧
    StrictAntiOn (fun lam => curvedUtility M lam 1) (curvatureSet M 1) ∧
    Tendsto (fun lam => curvedUtility M lam 1) atBot (𝓝 (4/3)) ∧
    (∀ j, Tendsto (fun lam => curvedWage M (minCurvedShare M lam 1) lam j) atBot
      (𝓝 (if 0 < M.reward j then 2/3 else 0))) ∧
    minCurvedShare M (-1/2) 1 = 1 / ((3 - Real.exp (-1)) * (1 - Real.exp (-1))) ∧
    minCurvedShare M (-3) 1 = 6 / ((3 - Real.exp (-6)) * (1 - Real.exp (-6))) ∧
    minCurvedShare M (-10) 1 = 20 / ((3 - Real.exp (-20)) * (1 - Real.exp (-20))) ∧
    |minCurvedShare M (-1/2) 1 - 60/100| < 5/1000 ∧
    |minCurvedShare M (-3) 1 - 2| < 5/100 ∧
    |minCurvedShare M (-10) 1 - 67/10| < 5/100 ∧
    Tendsto (fun lam => minCurvedShare M lam 1) atBot atTop

theorem ex_concave_curved_verdict : ex_concave_curved := by
  sorry

/-- **main.tex Example 36, values.** `LIN = 1 < CUR = MON = 4/3 < OPT = 3/2`; the optimal contract
pays `0.5` on the middle outcome only and is not monotone; and `μ_{A,2}/R_A = 2 < μ_{G,2}/R_G = 4`
(consistently with Cor 25). -/
def ex_concave_values : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    ALG M = 1 ∧ CUR M = 4/3 ∧ MON M = 4/3 ∧ OPT M = 3/2 ∧
    (∀ t, IsOptimalContract M t ↔ t = ![0, 1/2, 0]) ∧ ¬ Monotone (![0, 1/2, 0] : Fin 3 → ℝ) ∧
    moment M 2 1 / expReward M 1 = 2 ∧ moment M 2 0 / expReward M 0 = 4

theorem ex_concave_values_verdict : ex_concave_values := by
  sorry

end CurvedContracts
