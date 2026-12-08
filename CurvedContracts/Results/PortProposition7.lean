/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Proposition 7

Source: DRT Prop 7 (PORTING #46, group G2).
Blueprint: `blueprint/curved/PortProposition7.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition7_a`: true (PORTING).
* `port_proposition7_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Prop 7 (sup over λ; `CUR = OPT`).** (PORTING #46(a); orchestrator decision 5.)
With `m = 2` outcomes, curved contracts are optimal in the limit: `CUR = OPT`. -/
def port_proposition7_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → Fintype.card O = 2 → CUR M = OPT M

theorem port_proposition7_a_verdict : port_proposition7_a := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2, `m = 2`): no optimal curved contract.
/-- **Port of DRT Prop 7 (sup over λ; attained).** (PORTING #46(b); orchestrator decision 5.) With
`m = 2` outcomes, some curved contract (`α ≥ 0`) is optimal. -/
def port_proposition7_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → Fintype.card O = 2 →
      ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)

theorem port_proposition7_b_verdict : port_proposition7_b := by
  sorry

end CurvedContracts
