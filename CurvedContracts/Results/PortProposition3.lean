/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Proposition 3

Source: DRT Prop 3 (PORTING #37, group G2).
Blueprint: `blueprint/curved/PortProposition3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition3`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness P3 (PORTING §4; `IsSetting`, sorted rewards): the monotone contract
-- `t = (0, 0, 5/7, 5/7)` makes action 1 a best response, but `Λ_1 = ∅`. (Only `⟸` fails; `⟹` is
-- main.tex Cor 22, first sentence.)
/-- **Port of DRT Prop 3 (sup over λ).** (PORTING #37; orchestrator decision 6.) An action is
curved-implementable (`Λ_a ≠ ∅`: a best response to some curved contract; DRT: monotonely
implementable) iff no convex combination of the other actions has a first-order stochastically
dominating distribution at a lower cost. Hypothesis added: `Monotone M.reward`, which ties the
outcome order (of first-order dominance) to the rewards that curved contracts see; DRT's §2
convention assumes it.

Note (auditor D, round 1): as in Stage B, there is no setting hypothesis, and in particular no
hypothesis of nonnegative rewards. With negative rewards curved contracts need not have limited
liability, unlike DRT's monotone contracts. The expected refutation (witness P3) is an
`IsSetting` instance, so this does not affect it. -/
def port_proposition3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O), Monotone M.reward →
    ∀ a : A, (CurvedImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a)

theorem port_proposition3_verdict : port_proposition3 := by
  sorry

end CurvedContracts
