/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Theorem 4

Source: DRT Thm 4 (PORTING #31, group G1).
Blueprint: `blueprint/curved/PortTheorem4.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem4_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem4_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: PORTING §4 instance S with `H = 16`, at `λ = ln 2`: `K = 2`, and
-- `W_1 = 7 > 4 = 2K · CURat`.
/-- **Port of DRT Thm 4 (fixed λ).** (PORTING #31(a).) If every expected reward lies in `[1, H)`,
then for every curvature `λ`: `R_a − c_a ≤ 2K · CURat λ` for every action, `OPT ≤ 2K · CURat λ`,
and `K ≤ ⌈log₂ H⌉`. The bucket count `K` (`rewardBuckets`) is of expected rewards, a revenue
role: it keeps `R`. -/
def port_theorem4_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ H : ℝ, (∀ a, expReward M a ∈ Set.Ico 1 H) → ∀ lam : ℝ,
      (∀ a, welfare M a ≤ 2 * rewardBuckets M * CURat M lam) ∧
        OPT M ≤ 2 * rewardBuckets M * CURat M lam ∧ rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊

theorem port_theorem4_a_verdict : port_theorem4_a := by
  sorry

/-- **Port of DRT Thm 4 (sup over λ).** (PORTING #31(b).) If every expected reward lies in
`[1, H)`, then `R_a − c_a ≤ 2K · CUR` for every action, `OPT ≤ 2K · CUR`, and `K ≤ ⌈log₂ H⌉`. -/
def port_theorem4_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ H : ℝ, (∀ a, expReward M a ∈ Set.Ico 1 H) →
      (∀ a, welfare M a ≤ 2 * rewardBuckets M * CUR M) ∧
        OPT M ≤ 2 * rewardBuckets M * CUR M ∧ rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊

theorem port_theorem4_b_verdict : port_theorem4_b := by
  sorry

end CurvedContracts
