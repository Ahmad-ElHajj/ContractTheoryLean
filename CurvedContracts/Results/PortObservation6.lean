/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Observation 6

Source: DRT Obs 6 (PORTING #24, group G1).
Blueprint: `blueprint/curved/PortObservation6.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_observation6`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness P (PORTING §4) at `λ = ln 2`: the left side is `1/10`, the right side
-- `3 − 266/65 = −71/65`.
/-- **Port of DRT Obs 6 (fixed λ).** (PORTING #24.) If `Φ_{a'}(λ) < Φ_a(λ)` and
`R_{a'} − c_{a'} ≤ R_a − c_a`, then `W_a − W_{a'} ≤ R_a − α_{a',a}(λ) Φ_a(λ)` (DRT's
`(1 − α_{a',a}) R_a`, revenue minus share times slope). Hypothesis ported: DRT's `R_{a'} < R_a`
is a slope condition (it makes the indifference share well defined), so it becomes
`Φ_{a'}(λ) < Φ_a(λ)`. -/
def port_observation6 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (a a' : A), expTransfer M lam a' < expTransfer M lam a →
      welfare M a' ≤ welfare M a →
        welfare M a - welfare M a' ≤
          expReward M a - indiffShareCurved M lam a' a * expTransfer M lam a

theorem port_observation6_verdict : port_observation6 := by
  sorry

end CurvedContracts
