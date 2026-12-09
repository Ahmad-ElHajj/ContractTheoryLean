/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Observation 3

Source: DRT Obs 3 (PORTING #9, group G3; it coincides with main.tex Prop 15(c), `prop_joint_c`, in
`PropJoint.lean`).
Blueprint: `blueprint/curved/PortObservation3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_observation3`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Obs 3 (fixed λ).** (PORTING #9; kept beside main.tex Prop 15(c),
`prop_joint_c`, whose first part assumes only `Φ_i(λ) ≠ Φ_k(λ)`.) If `Φ_a(λ) < Φ_{a'}(λ)` and
`c_a < c_{a'}`, the curved contract at the indifference share `α_{a,a'}(λ)` makes the agent
indifferent between `a` and `a'`. Hypothesis ported: DRT's `R_a < R_{a'}` is a slope condition,
so it becomes `Φ_a(λ) < Φ_{a'}(λ)` (keeping `R` would allow `Φ_a(λ) = Φ_{a'}(λ)`, where the share
is the junk value `0`). -/
def port_observation3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam : ℝ) (a a' : A),
    expTransfer M lam a < expTransfer M lam a' → M.cost a < M.cost a' →
      indiffShareCurved M lam a a' * expTransfer M lam a - M.cost a =
        indiffShareCurved M lam a a' * expTransfer M lam a' - M.cost a'

theorem port_observation3_verdict : port_observation3 := by
  intro A O _ _ M lam a a' hΦ _
  have h : expTransfer M lam a' - expTransfer M lam a ≠ 0 := (sub_pos.2 hΦ).ne'
  unfold indiffShareCurved
  field_simp
  ring

end CurvedContracts
