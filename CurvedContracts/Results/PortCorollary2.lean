/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Corollary 2

Source: DRT Cor 2 (PORTING #15, group G1).
Blueprint: `blueprint/curved/PortCorollary2.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary2_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_corollary2_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`: `e = (0, 1)`, with welfare `1`, then
-- `1/2`.
/-- **Port of DRT Cor 2 (fixed λ; welfare `R − c`).** (PORTING #15(a); orchestrator
decision 2.) Welfare `R − c` increases along the enumeration of `curvedImpl M λ`. -/
def port_corollary2_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i + 1 < Ncurved M lam →
      welfare M (e i) ≤ welfare M (e (i + 1))

theorem port_corollary2_a_verdict : port_corollary2_a := by
  sorry

/-- **Port of DRT Cor 2 (fixed λ; welfare `Φ − c`).** (PORTING #15(b); orchestrator
decision 2.) The welfare of `G_λ`, `Φ(λ) − c`, increases along the enumeration of
`curvedImpl M λ`. -/
def port_corollary2_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i + 1 < Ncurved M lam →
      expTransfer M lam (e i) - M.cost (e i) ≤ expTransfer M lam (e (i + 1)) - M.cost (e (i + 1))

theorem port_corollary2_b_verdict : port_corollary2_b := by
  sorry

end CurvedContracts
