/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Theorem 2

Source: DRT Thm 2 (PORTING #27, group G1).
Blueprint: `blueprint/curved/PortTheorem2.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem2_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem2_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: PORTING §4 instance S at `λ = ln 2`: `OPT = 7`, `N_λ = 1` and `CURat = 1`.
/-- **Port of DRT Thm 2 (fixed λ).** (PORTING #27(a).) For every curvature `λ`, curved contracts
of curvature `λ` lose at most a factor `N_λ ≤ n`: `OPT ≤ N_λ · CURat λ`. -/
def port_theorem2_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    OPT M ≤ Ncurved M lam * CURat M lam ∧ Ncurved M lam ≤ Fintype.card A

theorem port_theorem2_a_verdict : port_theorem2_a := by
  sorry

/-- **Port of DRT Thm 2 (sup over λ).** (PORTING #27(b); orchestrator decision 7.) Curved
contracts lose at most a factor `N_cur ≤ n`: `OPT ≤ N_cur · CUR`, where `N_cur` counts the actions
implemented by some curved contract with `α ∈ [0, 1]` and any curvature. -/
def port_theorem2_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    OPT M ≤ NcurvedAny M * CUR M ∧ NcurvedAny M ≤ Fintype.card A

theorem port_theorem2_b_verdict : port_theorem2_b := by
  sorry

end CurvedContracts
