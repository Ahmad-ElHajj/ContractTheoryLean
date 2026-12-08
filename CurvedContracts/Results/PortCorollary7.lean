/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Corollary 7

Source: DRT Cor 7 (PORTING #34, group G1).
Blueprint: `blueprint/curved/PortCorollary7.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary7_a`: open (PORTING); see the `-- OPEN` comment.
* `port_corollary7_b`: unclear (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- OPEN: PORTING §5.3 (an instance of main.tex Open question 1). Trivial for `n = 3`
-- (`(n − 1)/2 = 1`); open for `n ≥ 4`.
/-- **Port of DRT Cor 7 (sup over λ).** (PORTING #34(a).) For every range `[1, C)` with
`log₂(2C) ≥ 3` there is a setting with `n = ⌊log₂(2C)⌋` actions and `n` outcomes, satisfying
MLRP, with all costs in `[1, C)`, where curved contracts lose a factor of at least `(n − 1)/2`. -/
def port_corollary7_a : Prop :=
  ∀ C : ℝ, 1 < C → 3 ≤ Real.logb 2 (2 * C) → ∀ n : ℕ, n = ⌊Real.logb 2 (2 * C)⌋₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CUR M ∧ ((n - 1) / 2) * CUR M ≤ OPT M

theorem port_corollary7_a_verdict : port_corollary7_a := by
  sorry

/-- **Port of DRT Cor 7 (fixed λ).** (PORTING #34(b); expected verdict: unclear, as for
`port_corollary6_b`: the cost range is fixed.) For every curvature `λ` and every range `[1, C)`
with `log₂(2C) ≥ 3` there is a setting as in `port_corollary7_a` where curved contracts of
curvature `λ` lose a factor of at least `(n − 1)/2`. -/
def port_corollary7_b : Prop :=
  ∀ lam : ℝ, ∀ C : ℝ, 1 < C → 3 ≤ Real.logb 2 (2 * C) → ∀ n : ℕ,
    n = ⌊Real.logb 2 (2 * C)⌋₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CURat M lam ∧ ((n - 1) / 2) * CURat M lam ≤ OPT M

theorem port_corollary7_b_verdict : port_corollary7_b := by
  sorry

end CurvedContracts
