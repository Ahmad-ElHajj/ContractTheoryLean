/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Prop 24: a first-order test for curvature (§6)

Source: main.tex §6, Proposition 24.
Blueprint: `blueprint/curved/PropElasticity.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_elasticity`: not flagged (main.tex's claim).
* `prop_elasticity_zero`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 24 (first-order test for curvature).** If at `λ₀` action `i` is implemented
with a unique binding constraint, against `k` with `c_k < c_i` and `R_k > 0`, then `U_i` is
differentiable at `λ₀` and
`U_i'(λ₀) = (c_i − c_k) ρ_{ki}(λ₀)/(1 − ρ_{ki}(λ₀))² · (η_i(λ₀) − η_k(λ₀))`. -/
def prop_elasticity : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (i k : A) (lam₀ : ℝ), UniqueBindingConstraint M lam₀ i k → 0 < expReward M k →
      HasDerivAt (fun lam => curvedUtility M lam i)
        ((M.cost i - M.cost k) * (transferRatio M lam₀ k i / (1 - transferRatio M lam₀ k i) ^ 2) *
          (curvatureElasticity M lam₀ i - curvatureElasticity M lam₀ k)) lam₀

theorem prop_elasticity_verdict : prop_elasticity := by
  sorry

/-- **main.tex Prop 24, at a linear contract.** Under the same hypotheses at `λ₀ = 0`,
`U_i'(0) = (c_i − c_k)(μ_{i,2} R_k − μ_{k,2} R_i)/(2 (R_i − R_k)²)`. -/
def prop_elasticity_zero : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, UniqueBindingConstraint M 0 i k → 0 < expReward M k →
      HasDerivAt (fun lam => curvedUtility M lam i)
        ((M.cost i - M.cost k) * (moment M 2 i * expReward M k - moment M 2 k * expReward M i) /
          (2 * (expReward M i - expReward M k) ^ 2)) 0

theorem prop_elasticity_zero_verdict : prop_elasticity_zero := by
  sorry

end CurvedContracts
