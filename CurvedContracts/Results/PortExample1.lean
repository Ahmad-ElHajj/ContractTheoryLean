/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Example 1

Source: DRT Ex 1 (PORTING #48, group G2).
Blueprint: `blueprint/curved/PortExample1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_example1`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Ex 1 (sup over λ).** (PORTING #48.) In DRT's Example 1, `CUR = 231/80` (the
welfare `R_{a₄} − c_{a₄}` of the top action), no curved contract (`α ≥ 0`) attains it, and every
curved contract making `a₃` a best response pays more than `112/55` for it. -/
def port_example1 : Prop :=
  ∀ M : Model (Fin 4) (Fin 6), IsExample1 M →
    CUR M = 231/80 ∧ (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) < 231/80) ∧
      ∀ α lam : ℝ, 0 ≤ α → M.BestResponse (curvedWage M α lam) 2 →
        112/55 < M.payment (curvedWage M α lam) 2

theorem port_example1_verdict : port_example1 := by
  sorry

end CurvedContracts
