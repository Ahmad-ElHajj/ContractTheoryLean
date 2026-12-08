/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Prop 11: common additive noise (§3)

Source: main.tex §3, Proposition 11.
Blueprint: `blueprint/curved/PropNoise.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_noise`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 11 (common additive noise).** If the reward of each action `a` is `Y_a + Z`,
with `Z ≥ 0` independent of the action (`noisyModel M ν z`), then
`Φ_{Y_a+Z}(λ) = M_Z(λ) Φ_{Y_a}(λ) + Φ_Z(λ)`. Therefore the `λ`-implementable actions are the same
with and without the noise; the implementing `α` is divided by `M_Z(λ)`; and the expected payment
increases by the lump sum `α(1 − M_Z(λ)⁻¹)/λ` (for `λ ≠ 0`, where this formula is defined). -/
def prop_noise : Prop :=
  ∀ {A O K : Type} [Fintype A] [Fintype O] [Fintype K] (M : Model A O), IsSetting M →
    ∀ (ν : StdSimplex ℝ K) (z : K → ℝ), (∀ k, 0 ≤ z k) →
      (∀ (lam : ℝ) (a : A),
        expTransfer (noisyModel M ν z) lam a =
          expectedUtility (fun k => Real.exp (lam * z k)) ν * expTransfer M lam a +
            expectedUtility (fun k => curvedTransform lam (z k)) ν) ∧
      (∀ (lam : ℝ) (a : A), lam ∈ curvatureSet (noisyModel M ν z) a ↔ lam ∈ curvatureSet M a) ∧
      (∀ (α lam : ℝ) (a : A),
        M.BestResponse (curvedWage M α lam) a ↔
          (noisyModel M ν z).BestResponse
            (curvedWage (noisyModel M ν z) (α / expectedUtility (fun k => Real.exp (lam * z k)) ν)
              lam) a) ∧
      ∀ (α lam : ℝ) (a : A), lam ≠ 0 →
        (noisyModel M ν z).payment
            (curvedWage (noisyModel M ν z) (α / expectedUtility (fun k => Real.exp (lam * z k)) ν)
              lam) a =
          M.payment (curvedWage M α lam) a +
            α * (1 - (expectedUtility (fun k => Real.exp (lam * z k)) ν)⁻¹) / lam

theorem prop_noise_verdict : prop_noise := by
  sorry

end CurvedContracts
