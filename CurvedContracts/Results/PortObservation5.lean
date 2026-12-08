/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction

/-!
# Port of DRT Observation 5

Source: DRT Obs 5 (PORTING #19, group G1).
Blueprint: `blueprint/curved/PortObservation5.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_observation5`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Obs 5 (fixed λ).** (PORTING #19.) For `α₀, α₁ ≥ 0` and every curvature `λ`, the
affine-curved contract `α₀ + α₁ φ_λ(x)` pays the principal at most what the curved contract
`(α₁, λ)` does. -/
def port_observation5 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → ∀ lam : ℝ,
      payoff M (affineCurvedWage M α₀ α₁ lam) ≤ payoff M (curvedWage M α₁ lam)

theorem port_observation5_verdict : port_observation5 := by
  intro A O _ _ M hM α₀ α₁ h₀ h₁ lam
  exact payoff_const_add_le hM.hasZeroCostAction (limitedLiability_curvedWage M lam h₁ hM.1) h₀

end CurvedContracts
