/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# New claim: under MLRP, `OPT ≤ (n − 1) · CUR`

Source: not in main.tex or DRT: found by auditor E in audit round 2 (it refutes
`port_theorem3_a_ge3` and `port_theorem7_a_ge3`).
Blueprint: `blueprint/curved/MlrpGap.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `mlrp_gap_upper`: true (paper proof by auditor E, checked by auditors B, C and D; not yet
  formalized) (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **New claim (not in main.tex or DRT; found by auditor E in audit round 2).** On an MLRP
setting with `n ≥ 2` actions, the optimal contract beats the best curved contract by a factor of
at most `n − 1`: `OPT ≤ (n − 1) · CUR`.

With `port_theorem6` (DRT Thm 6 ported: some MLRP setting has `(n − 1 − ε) · CUR ≤ OPT`), this
would make the worst case of `OPT / CUR` over MLRP settings exactly `n − 1`, settling main.tex
Open question 1 for MLRP settings; linear contracts lose up to `n` there (DRT Thms 3, 7). It
refutes `port_theorem3_a_ge3` and `port_theorem7_a_ge3`.

Paper proof (auditor E; checked independently by auditors B, C and D in audit round 3; not yet
formalized). Let `top` be the action with the largest `R`, which under A1 is strictly the
costliest. (1) Every `a ≠ top` has `welfare a ≤ (n − 1) · ALG`, argued **in the full setting**:
if `N ≤ n − 1`, by DRT Thm 2 (welfare); if `N = n`, `top` is the last action of `I_N`, and DRT
Lemma 4 on the prefix `e₀ … e_k` (`k ≤ n − 2`) bounds the welfare by `k + 1` linear payoffs
(Cors 1, 3), each at most `ALG`. (Deleting `top` and re-applying Thm 2 would need
`ALG (M − top) ≤ ALG M` and a version of Thm 2 without A2, which can fail once `top` is removed.)
(2) `CUR ≥ R_top − minpay(top)`: MLRP, reachability and A1 give `F_{top,ℓ} > F_{b,ℓ}` at the top
outcome `ℓ` for every `b ≠ top`; a one-line dual bound shows `top`'s minimal payment is a bonus on
`ℓ`; and as `λ → ∞` curved contracts keep `top` a best response with payment tending to it, which
needs `StrictMono M.reward` (a unique top outcome; with tied top rewards, `x = (0, 1, 1)`, the bound
fails at `n = 2`). (3) An optimal contract implements some `a ≠ top` (bound (1) and `ALG ≤ CUR`)
or `top` (bound (2), and `n − 1 ≥ 1`).

Numerics (audit round 3): no violation of the bound anywhere. Step (1) in exact rationals on
tens of thousands of settings (ratio at most 1, with equality cases). On DRT's Thm 6 family,
`OPT / CUR` approaches `n − 1` from below (1.98, 2.96, 3.94 at `n = 3, 4, 5`); adversarial
hill-climbing on `OPT / ((n − 1) · CUR)` peaks at about 0.97. `2 ≤ n` is needed: with one action,
A3 forces `c = 0`, so `OPT = R > 0` is possible while `(n − 1) · CUR = 0`. -/
def mlrp_gap_upper : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsMLRPSetting M → 2 ≤ n →
    OPT M ≤ ((n : ℝ) - 1) * CUR M

theorem mlrp_gap_upper_verdict : mlrp_gap_upper := by
  sorry

end CurvedContracts
