/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT §4, "an optimal linear contract is well defined"

Source: DRT §4, "an optimal linear contract is well defined" (PORTING #22, group G1; readings A and
B).
Blueprint: `blueprint/curved/PortOptimalLinearExists.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_optimalLinear_exists_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_optimalLinear_exists_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: exact witnesses (audit round 1).
-- * Auditor C, witness RA (PORTING §4) at `λ = 1`: `x = (0, 1, 2)`; action `z` (mean `1/2`,
--   cost `0`), action `i*` (mean `3/2`, cost `1/2`). Laws `F1`: `z = (3/4, 0, 1/4)`,
--   `i* = (1/4, 0, 3/4)`; `F3`: `z = (1/2, 1/2, 0)`, same `i*`. Their unique optimal shares are
--   `1/(e² − 1)` (payoff `3/4`) and `2/((e − 1)(3e + 1))` (payoff `3e/(3e + 1)`), which differ.
-- * Auditor E, at `λ = log 4`: `x = (0, 1, 2)`, `R = (1/2, 1)`, `c = (0, 1/10)`. Under
--   `F^A` (`F_0 = (3/4, 0, 1/4)`, `F_1 = δ_1`) action 1 is never a best response, so `α = 0` is
--   the only optimal share; under `F^B` (`F_0 = (1/2, 1/2, 0)`, `F_1 = δ_1`) the share
--   `log 4/15` earns `4/5 > 1/2`. No share is optimal under both.
/-- **Port of DRT §4, "an optimal linear contract is well defined" (reading A).** (PORTING
#22(A).) DRT's ambiguity set: for every curvature `λ`, some `α ≥ 0` gives an optimal curved
contract of curvature `λ` under every compatible `F` (DRT's argument goes through Cor 4, whose
literal port `port_corollary4_b` is expected false). -/
def port_optimalLinear_exists_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∃ α, S.IsOptimalCurved lam α

theorem port_optimalLinear_exists_a_verdict : port_optimalLinear_exists_a := by
  sorry

/-- **Port of DRT §4, "an optimal linear contract is well defined" (reading B).** (PORTING
#22(B).) The principal knows `R_a` and `T_a = Φ_a(λ)`: some `α ≥ 0` gives an optimal curved
contract of curvature `λ` under every `F` compatible with `S` and `T`. Hypothesis ported:
`IsAmbiguous` becomes `IsAmbiguousAt lam T`. -/
def port_optimalLinear_exists_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∃ α, S.IsOptimalCurvedAt lam T α

theorem port_optimalLinear_exists_b_verdict : port_optimalLinear_exists_b := by
  sorry

end CurvedContracts
