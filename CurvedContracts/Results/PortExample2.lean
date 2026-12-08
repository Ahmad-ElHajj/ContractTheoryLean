/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Example 2

Source: DRT Ex 2 (PORTING #49, group G1).
Blueprint: `blueprint/curved/PortExample2.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_example2`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Ex 2 (fixed λ and sup over λ).** (PORTING #49; it is also PORTING's witness
X2.) In DRT's Example 2 (`x = (1, 3)`, deterministic, `c = (0, 4/3)`), the contract `(0, 4/3)`
implements `a₂` with payoff `5/3 = OPT`. Curved contracts approach but never attain it:
`CUR = 5/3`, and every curved contract earns less. For every curvature `λ`, the best payoff of
curvature `λ` is `max(1, U(λ))` with `U(λ) = 5/3 − (4/3)/(e^{2λ} + e^λ)`: `α = 0` implements `a₁`
with payoff `1`, and the share `α_λ = (4/3)/(φ_λ(3) − φ_λ(1))` (DRT's `2/3` at `λ = 0`)
implements `a₂` with payoff `U(λ)`. -/
def port_example2 : Prop :=
  ∀ M : Model (Fin 2) (Fin 2), IsExample2 M →
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ CUR M = 5/3 ∧
    (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) < 5/3) ∧
    (∀ lam : ℝ, CURat M lam = max 1 (5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam))) ∧
    (∀ lam : ℝ, Implements M (curvedWage M 0 lam) 0 ∧ payoff M (curvedWage M 0 lam) = 1) ∧
    ∀ lam : ℝ,
      Implements M (curvedWage M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) 1 ∧
        payoff M (curvedWage M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) =
          5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam)

theorem port_example2_verdict : port_example2 := by
  sorry

end CurvedContracts
