/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Corollary 6

Source: DRT Cor 6 (PORTING #32, group G1).
Blueprint: `blueprint/curved/PortCorollary6.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary6_a`: open (PORTING); see the `-- OPEN` comment.
* `port_corollary6_b`: unclear (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- OPEN: PORTING §5.3 (an instance of main.tex Open question 1). Trivial for `n ≤ 2`
-- (`n/2 ≤ 1`, `CUR ≤ OPT`); for `n ≥ 3` it needs an MLRP family with `n` outcomes, expected
-- rewards in `[1, H)` and `OPT ≥ (n/2) CUR`, and none is known.
/-- **Port of DRT Cor 6 (sup over λ).** (PORTING #32(a).) For every range `[1, H)` there is an
MLRP setting with `n = ⌈log₂ H⌉` actions and `n` outcomes, with all expected rewards in `[1, H)`,
where curved contracts lose a factor of at least `n/2`. -/
def port_corollary6_a : Prop :=
  ∀ H : ℝ, 1 < H → ∀ n : ℕ, n = ⌈Real.logb 2 H⌉₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < CUR M ∧ (n / 2) * CUR M ≤ OPT M

theorem port_corollary6_a_verdict : port_corollary6_a := by
  sorry

/-- **Port of DRT Cor 6 (fixed λ).** (PORTING #32(b); expected verdict: unclear, since the
scaling argument of `port_theorem3_b` would move the rewards out of `[1, H)`.) For every curvature
`λ` and every range `[1, H)` there is an MLRP setting with `n = ⌈log₂ H⌉` actions and `n`
outcomes, with all expected rewards in `[1, H)`, where curved contracts of curvature `λ` lose a
factor of at least `n/2`. -/
def port_corollary6_b : Prop :=
  ∀ lam : ℝ, ∀ H : ℝ, 1 < H → ∀ n : ℕ, n = ⌈Real.logb 2 H⌉₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < CURat M lam ∧
        (n / 2) * CURat M lam ≤ OPT M

theorem port_corollary6_b_verdict : port_corollary6_b := by
  sorry

end CurvedContracts
