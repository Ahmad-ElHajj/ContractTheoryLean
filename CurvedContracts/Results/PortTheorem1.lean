/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Theorem 1

Source: DRT Thm 1 (PORTING #23, group G1; readings A and B).
Blueprint: `blueprint/curved/PortTheorem1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem1_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem1_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: exact witnesses (audit round 1).
-- * Auditor C, witness RA (PORTING §4) at `λ = 1`, data as for `port_optimalLinear_exists_a`:
--   the linear contract `1/2` has worst-case payoff `3/4`. For `α < 2/((e − 1)(e + 3))`, the
--   laws `F_B` (`z = (3/4, 0, 1/4)`, `i* = (0, 1/2, 1/2)`) give payoff `≤ 1/2`; for larger `α`,
--   the laws `F_A = F1` (`z = (3/4, 0, 1/4)`, `i* = (1/4, 0, 3/4)`) give payoff `< 3/4`.
--   (`max_α min_F payoff ≈ 0.5246`.)
-- * Auditor E, at `λ = log 4`, data as for `port_optimalLinear_exists_a`: the linear contract
--   `1/5` ties the agent under every compatible `F` and earns `4/5`, so its worst case is `4/5`;
--   under `F^A` every curved contract of curvature `log 4` earns `≤ 1/2`.
/-- **Port of DRT Thm 1 (reading A).** (PORTING #23(A).) DRT's ambiguity set: for every curvature
`λ`, some curved contract `(α, λ)`, `α ≥ 0`, has maximum worst-case payoff among all
limited-liability contracts. Stated in `∃`-form, not DRT's "an optimal `α` is robustly optimal":
`IsOptimalCurved` can be unsatisfiable (see `port_optimalLinear_exists_a`), which would make the
implication form vacuously true. -/
def port_theorem1_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∃ α ≥ 0, ∀ t : O → ℝ, Model.LimitedLiability t →
      S.worstCase t ≤ S.worstCase (S.curvedContract α lam)

theorem port_theorem1_a_verdict : port_theorem1_a := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S, as an ambiguous setting with `T = Φ(ln 2)`: the linear
-- contract `1/7` has worst-case payoff `48/7`, every curved contract of curvature `ln 2` at most
-- `1`.
/-- **Port of DRT Thm 1 (reading B).** (PORTING #23(B).) The principal knows `R_a` and
`T_a = Φ_a(λ)`: an optimal curved contract of curvature `λ` (`IsOptimalCurvedAt`) has maximum
worst-case payoff, over the `F` compatible with `S` and `T`, among all limited-liability
contracts. Hypothesis ported: `IsAmbiguous` becomes `IsAmbiguousAt lam T`, and `IsOptimalLinear`
becomes `IsOptimalCurvedAt lam T`. -/
def port_theorem1_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ α : ℝ, S.IsOptimalCurvedAt lam T α →
      ∀ t : O → ℝ, Model.LimitedLiability t →
        S.worstCaseAt lam T t ≤ S.worstCaseAt lam T (S.curvedContract α lam)

theorem port_theorem1_b_verdict : port_theorem1_b := by
  sorry

end CurvedContracts
