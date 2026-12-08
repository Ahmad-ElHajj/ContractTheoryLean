/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Theorem 3

Source: DRT Thm 3 (PORTING #29, group G1); with the variant `port_theorem3_a_ge3` (fix pass 2, not
in DRT).
Blueprint: `blueprint/curved/PortTheorem3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem3_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem3_a_ge3`: **false** (by `mlrp_gap_upper`) (companion/variant table; auditors'
  analysis); see the `-- EXPECTED FALSE` comment.
* `port_theorem3_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: at `n = 2`, `ε = 1/2` (PORTING §4, CT): by main.tex Cor 28 (`cor_two`),
-- `CUR = OPT` on every two-action MLRP setting, so `0 < CUR ∧ (3/2) CUR ≤ OPT` is impossible.
-- The refutation needs `cor_two_value` (or `OPT < (3/2) CUR` for `n = 2`). It also fails at every
-- `n ≥ 2` by `mlrp_gap_upper` (auditor E, round 2; see `port_theorem3_a_ge3`).
/-- **Port of DRT Thm 3 (sup over λ).** (PORTING #29(a).) For every `n` and `ε > 0` there is an
MLRP setting with `n` actions and `n` outcomes where curved contracts lose a factor of at least
`n − ε` (`0 < CUR` and `(n − ε) CUR ≤ OPT`), and `MON = OPT`. -/
def port_theorem3_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_a_verdict : port_theorem3_a := by
  sorry

-- EXPECTED FALSE: by `mlrp_gap_upper` (auditor E, round 2): on every MLRP setting with
-- `n ≥ 2` actions, `OPT ≤ (n − 1)·CUR`, so `(n − ε)·CUR ≤ OPT` fails for `ε < 1` (take `n = 3`,
-- `ε = 1/2`). The implication "bound ⇒ ¬ this claim" is kernel-checked in auditor E's scratch.
/-- **Variant of port `port_theorem3_a`; not in DRT.** As `port_theorem3_a`, but only for
`n ≥ 3` actions. The original is refuted at `n = 2` (auditors C and E, round 1: on every
two-action MLRP setting `CUR = OPT`, so `0 < CUR ∧ (3/2) CUR ≤ OPT` is impossible). For `n ≥ 3`
it is expected false too, by `mlrp_gap_upper` (auditor E, round 2); main.tex Open question 1
stays open beyond MLRP settings. -/
def port_theorem3_a_ge3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_a_ge3_verdict : port_theorem3_a_ge3 := by
  sorry

/-- **Port of DRT Thm 3 (fixed λ).** (PORTING #29(b).) For every curvature `λ`, `n` and `ε > 0`
there is an MLRP setting with `n` actions and `n` outcomes where curved contracts of curvature
`λ` lose a factor of at least `n − ε` (`0 < CURat λ` and `(n − ε) CURat λ ≤ OPT`), and
`MON = OPT`.

Note (auditor C, round 1): with the binder order `∀ λ ∃ M`, this follows from DRT Thm 3 by
rescaling (`G_k = (k c, F, k x)` has effective curvature `k λ → 0`) together with upper
semicontinuity of the payoff at `λ = 0`, so it carries little information beyond DRT. The order
`∃ M ∀ λ` would coincide with the sup port `port_theorem3_a`. -/
def port_theorem3_b : Prop :=
  ∀ lam : ℝ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_b_verdict : port_theorem3_b := by
  sorry

end CurvedContracts
