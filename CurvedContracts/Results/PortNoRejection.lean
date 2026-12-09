/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction

/-!
# Port of DRT §2, "there is always an individually rational choice of action"

Source: DRT §2, no rejection under limited liability (PORTING #3, group G2).
Blueprint: `blueprint/curved/PortNoRejection.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_exists_implements_of_limitedLiability`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT §2, "there is always an individually rational choice of action" (fixed λ).**
(PORTING #3.) Under A1–A3, every curved contract with `α ≥ 0` implements some action (curved
contracts have limited liability, main.tex Prop 2(b)). -/
def port_exists_implements_of_limitedLiability : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α : ℝ, 0 ≤ α → ∀ lam : ℝ, ∃ a : A, Implements M (curvedWage M α lam) a

theorem port_exists_implements_of_limitedLiability_verdict :
    port_exists_implements_of_limitedLiability := by
  intro A O _ _ M hM α hα lam
  exact exists_implements_curvedWage hM hα lam

end CurvedContracts
