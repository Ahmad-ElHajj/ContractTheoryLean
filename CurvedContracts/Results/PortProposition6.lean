/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Proposition 6

Source: DRT Prop 6 (PORTING #45, group G2); with the variant `port_proposition6_a_strict` (fix pass
2, not in DRT).
Blueprint: `blueprint/curved/PortProposition6.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition6_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_proposition6_a_strict`: true (likely) (companion/variant table; auditors' analysis).
* `port_proposition6_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness T (PORTING §4; CDFP is automatic for two actions):
-- `CUR = 3/5 < 13/20 = OPT`. (Likely true under `StrictMono M.reward`: see
-- `port_proposition6_a_strict`.)
/-- **Port of DRT Prop 6 (sup over λ; `CUR = OPT`).** (PORTING #45(a); orchestrator decision 5.)
Under MLRP, if some action satisfying CDFP is implemented by an optimal contract, curved contracts
are optimal in the limit: `CUR = OPT`. -/
def port_proposition6_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M

theorem port_proposition6_a_verdict : port_proposition6_a := by
  sorry

/-- **Variant of port `port_proposition6_a`; not in DRT.** As `port_proposition6_a`, plus
`StrictMono M.reward` (`IsOrderedSetting` gives only `Monotone M.reward`). It excludes the
counterexample of auditors C and E (round 1, witness T): tied top rewards `x = (0, 1, 1)`, where
`CUR = 3/5 < 13/20 = OPT`. -/
def port_proposition6_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M

theorem port_proposition6_a_strict_verdict : port_proposition6_a_strict := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): no optimal curved contract.
/-- **Port of DRT Prop 6 (sup over λ; attained).** (PORTING #45(b); orchestrator decision 5.)
Under MLRP, if some action satisfying CDFP is implemented by an optimal contract, some curved
contract (`α ≥ 0`) is optimal. -/
def port_proposition6_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) →
        ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)

theorem port_proposition6_b_verdict : port_proposition6_b := by
  sorry

end CurvedContracts
