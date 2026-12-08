/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Theorem 7

Source: DRT Thm 7 (PORTING #30, group G1); with the variant `port_theorem7_a_ge3` (fix pass 2, not
in DRT).
Blueprint: `blueprint/curved/PortTheorem7.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem7_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem7_a_ge3`: **false** (by `mlrp_gap_upper`) (companion/variant table; auditors'
  analysis); see the `-- EXPECTED FALSE` comment.
* `port_theorem7_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: at `n = 2` (PORTING §4, CT), as `port_theorem3_a` (needs `cor_two_value`), and
-- at every `n ≥ 2` by `mlrp_gap_upper` (auditor E, round 2; see `port_theorem7_a_ge3`).
/-- **Port of DRT Thm 7 (sup over λ).** (PORTING #30(a); orchestrator decision 7.) For every `n`
and `ε > 0` there is an MLRP setting with `n` actions and `3` outcomes where curved contracts lose
a factor of at least `n − ε`, and all `n` actions are implemented by curved contracts with
`α ∈ [0, 1]` (`N_cur = n`, the port of DRT's `N = n`). -/
def port_theorem7_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ NcurvedAny M = n

theorem port_theorem7_a_verdict : port_theorem7_a := by
  sorry

-- EXPECTED FALSE: by `mlrp_gap_upper` (auditor E, round 2): on every MLRP setting with
-- `n ≥ 2` actions, `OPT ≤ (n − 1)·CUR`, so `(n − ε)·CUR ≤ OPT` fails for `ε < 1` (take `n = 3`,
-- `ε = 1/2`). The implication "bound ⇒ ¬ this claim" is kernel-checked in auditor E's scratch.
/-- **Variant of port `port_theorem7_a`; not in DRT.** As `port_theorem7_a`, but only for
`n ≥ 3` actions. The original is refuted at `n = 2` (auditors C and E, round 1: main.tex Cor 28's
`CUR = OPT` on two-action MLRP settings). For `n ≥ 3` it is expected false too, by
`mlrp_gap_upper` (auditor E, round 2). -/
def port_theorem7_a_ge3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ NcurvedAny M = n

theorem port_theorem7_a_ge3_verdict : port_theorem7_a_ge3 := by
  sorry

/-- **Port of DRT Thm 7 (fixed λ).** (PORTING #30(b).) For every curvature `λ`, `n` and `ε > 0`
there is an MLRP setting with `n` actions and `3` outcomes where curved contracts of curvature `λ`
lose a factor of at least `n − ε`, and all `n` actions are in `curvedImpl M λ` (`N_λ = n`).

Note (auditor C, round 1): as for `port_theorem3_b`, with `∀ λ ∃ M` this follows from DRT Thm 7
by rescaling (effective curvature `k λ → 0`), so it carries little information beyond DRT; the
order `∃ M ∀ λ` would essentially coincide with the sup port `port_theorem7_a`. -/
def port_theorem7_b : Prop :=
  ∀ lam : ℝ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ Ncurved M lam = n

theorem port_theorem7_b_verdict : port_theorem7_b := by
  sorry

end CurvedContracts
