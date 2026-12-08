/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Lemma 5

Source: DRT Lemma 5 (PORTING #26, group G1).
Blueprint: `blueprint/curved/PortLemma5.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma5`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: PORTING §4 instance S at `λ = ln 2`: `curvedImpl = {0}`, so the top welfare is
-- `1`, while `W_1 = 7 = OPT`.
/-- **Port of DRT Lemma 5 (fixed λ).** (PORTING #26.) The top action `e (N_λ − 1)` of
`curvedImpl M λ` maximizes welfare, and `OPT ≤ R_{e (N_λ − 1)} − c_{e (N_λ − 1)}`. (Under A3 the
zero-cost action is implemented at `α = 0`, so `N_λ ≥ 1` and `N_λ − 1` is not truncated.) -/
def port_lemma5 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e →
      (∀ a, welfare M a ≤ welfare M (e (Ncurved M lam - 1))) ∧
        OPT M ≤ welfare M (e (Ncurved M lam - 1))

theorem port_lemma5_verdict : port_lemma5 := by
  sorry

end CurvedContracts
