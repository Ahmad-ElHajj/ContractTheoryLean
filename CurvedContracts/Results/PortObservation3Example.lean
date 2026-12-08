/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT's example after Observation 3 (App. D.1)

Source: DRT App. D.1, the example after Obs 3 (PORTING #10, group G1).
Blueprint: `blueprint/curved/PortObservation3Example.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_observation3_example`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness O3 (PORTING §4: DRT's own example) at `λ = −ln 2`:
-- `curvedImpl = {0}` (the least share at which action 2 is a best response is
-- `α_{1,2} = 64 ln 2/7 ≈ 6.34 > 1`; `128 ln 2/31` is only its indifference share with action 0),
-- and the share `64 ln 2/7` implements action 2. (Both conjuncts hold for `λ > λ̄ ≈ −0.1644`;
-- auditor E, round 1.)
/-- **Port of DRT App. D.1, the example after Obs 3 (fixed λ).** (PORTING #10.) In DRT's example
(`x = (1, 3, 6)`, action `i` leads to outcome `i` surely, `c = (0, 1, 2)`), for every curvature
`λ`, exactly the first and the last action are implemented by curved contracts with
`α ∈ [0, 1]`, and the curved contract at the indifference share `α_{1,2}(λ)` (of the middle and
the last action) implements the first action. -/
def port_observation3_example : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsObservation3Example M → ∀ lam : ℝ,
    curvedImpl M lam = {0, 2} ∧
      Implements M (curvedWage M (indiffShareCurved M lam 1 2) lam) 0

theorem port_observation3_example_verdict : port_observation3_example := by
  sorry

end CurvedContracts
