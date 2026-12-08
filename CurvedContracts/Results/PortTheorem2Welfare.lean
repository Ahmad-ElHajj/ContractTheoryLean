/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Theorem 2, welfare version

Source: DRT Thm 2, welfare version (PORTING #28, group G1).
Blueprint: `blueprint/curved/PortTheorem2Welfare.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem2_welfare_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem2_welfare_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: PORTING §4 instance S at `λ = ln 2`: `W_1 = 7 > 1 = N_λ · CURat`.
/-- **Port of DRT Thm 2, welfare version (fixed λ).** (PORTING #28(a).) For every curvature `λ`
and every action `a`, `R_a − c_a ≤ N_λ · CURat λ`. -/
def port_theorem2_welfare_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (a : A), welfare M a ≤ Ncurved M lam * CURat M lam

theorem port_theorem2_welfare_a_verdict : port_theorem2_welfare_a := by
  sorry

/-- **Port of DRT Thm 2, welfare version (sup over λ).** (PORTING #28(b).) For every action `a`,
`R_a − c_a ≤ N_cur · CUR`. -/
def port_theorem2_welfare_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ a : A, welfare M a ≤ NcurvedAny M * CUR M

theorem port_theorem2_welfare_b_verdict : port_theorem2_welfare_b := by
  sorry

end CurvedContracts
