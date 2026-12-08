/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Corollary 5

Source: DRT Cor 5 (PORTING #21, group G1; readings A and B).
Blueprint: `blueprint/curved/PortCorollary5.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary5_a`: true (PORTING).
* `port_corollary5_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Cor 5 (reading A).** (PORTING #21(A).) DRT's ambiguity set: for every curvature
`λ`, every affine-curved contract with `α₀, α₁ ≥ 0` has a curved contract `(α, λ)`, `α ≥ 0`, of
(weakly) higher worst-case payoff. -/
def port_corollary5_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ →
      ∃ α ≥ 0, S.worstCase (S.affineCurvedContract α₀ α₁ lam) ≤
        S.worstCase (S.curvedContract α lam)

theorem port_corollary5_a_verdict : port_corollary5_a := by
  sorry

/-- **Port of DRT Cor 5 (reading B).** (PORTING #21(B).) The principal knows `R_a` and
`T_a = Φ_a(λ)`: every affine-curved contract with `α₀, α₁ ≥ 0` has a curved contract `(α, λ)`,
`α ≥ 0`, of (weakly) higher worst-case payoff over the `F` compatible with `S` and `T`.
Hypothesis ported: `IsAmbiguous` becomes `IsAmbiguousAt lam T`. -/
def port_corollary5_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ →
      ∃ α ≥ 0, S.worstCaseAt lam T (S.affineCurvedContract α₀ α₁ lam) ≤
        S.worstCaseAt lam T (S.curvedContract α lam)

theorem port_corollary5_b_verdict : port_corollary5_b := by
  sorry

end CurvedContracts
