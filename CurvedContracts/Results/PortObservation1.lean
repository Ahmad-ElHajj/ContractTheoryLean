/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction

/-!
# Port of DRT Observation 1

Source: DRT Obs 1 (PORTING #6, group G1).
Blueprint: `blueprint/curved/PortObservation1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_observation1`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Obs 1 (fixed λ).** (PORTING #6.) Under the curved contract `(α, λ)` the agent
gets `α Φ_a(λ) − c_a` and the principal `R_a − α Φ_a(λ)`. In DRT's `(1 − α) R_a = R_a − α R_a`,
the first `R_a` is revenue (it stays) and the second is the slope (it becomes `Φ_a(λ)`). -/
def port_observation1 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam α : ℝ) (a : A),
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a ∧
      M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a

theorem port_observation1_verdict : port_observation1 := fun M lam α a =>
  ⟨agentUtility_curvedWage M α lam a, profit_curvedWage M α lam a⟩

end CurvedContracts
