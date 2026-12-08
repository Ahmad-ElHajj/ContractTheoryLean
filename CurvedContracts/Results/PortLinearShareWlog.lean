/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT §3, "`α ≤ 1` is w.l.o.g."

Source: DRT §3, "`α ≤ 1` is without loss" (PORTING #7, group G1).
Blueprint: `blueprint/curved/PortLinearShareWlog.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_linearShare_le_one_wlog_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_linearShare_le_one_wlog_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness CC (PORTING §4; main.tex Example 36) at `λ = −3 ln 2`:
-- `CURat = 254/191` is attained only at `α = 24576 ln 2/12033 ≈ 1.416`, while `α ≤ 1` gives `1`.
/-- **Port of DRT §3, "`α ≤ 1` is w.l.o.g." (fixed λ).** (PORTING #7(a).) For every curvature
`λ`, the best payoff of curvature `λ` is the supremum over `α ∈ [0, 1]`, and some `α ∈ [0, 1]`
attains it. -/
def port_linearShare_le_one_wlog_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    CURat M lam = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, payoff M (curvedWage M α lam) = CURat M lam

theorem port_linearShare_le_one_wlog_a_verdict : port_linearShare_le_one_wlog_a := by
  sorry

-- EXPECTED FALSE: witness CC (PORTING §4): `CUR = 4/3` (approached as `λ → −∞`, `α → ∞`), while
-- the supremum over `α ∈ [0, 1]` is `≈ 1.3188` (attained at `α = 1`, `λ ≈ −1.374`).
/-- **Port of DRT §3, "`α ≤ 1` is w.l.o.g." (sup over λ).** (PORTING #7(b).) `CUR` is the
supremum over the curved contracts with `α ∈ [0, 1]` (and any `λ`), and one of them attains it. -/
def port_linearShare_le_one_wlog_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    CUR M = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (lam : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ lam : ℝ, payoff M (curvedWage M α lam) = CUR M

theorem port_linearShare_le_one_wlog_b_verdict : port_linearShare_le_one_wlog_b := by
  sorry

end CurvedContracts
