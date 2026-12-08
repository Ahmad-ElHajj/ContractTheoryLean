/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Theorem 5

Source: DRT Thm 5 (PORTING #33, group G1).
Blueprint: `blueprint/curved/PortTheorem5.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem5_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem5_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: PORTING §4 instance S′ (no A3; `IsCostRangeSetting` with `C = 4`) at
-- `λ = ln 2`: `L = 2`, `CURat = 1` and `W_1 = 10 > 8 = 4L · CURat`.
/-- **Port of DRT Thm 5 (fixed λ).** (PORTING #33(a).) If every cost lies in `[1, C)`
(`IsCostRangeSetting`: A1, A2, no A3), then for every curvature `λ`: `R_a − c_a ≤ 4L · CURat λ`
for every action, `OPT ≤ 4L · CURat λ`, and `L ≤ ⌈log₂ C⌉`. -/
def port_theorem5_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (C : ℝ), IsCostRangeSetting M C →
    ∀ lam : ℝ,
      (∀ a, welfare M a ≤ 4 * costBuckets M * CURat M lam) ∧
        OPT M ≤ 4 * costBuckets M * CURat M lam ∧ costBuckets M ≤ ⌈Real.logb 2 C⌉₊

theorem port_theorem5_a_verdict : port_theorem5_a := by
  sorry

/-- **Port of DRT Thm 5 (sup over λ).** (PORTING #33(b).) If every cost lies in `[1, C)`, then
`R_a − c_a ≤ 4L · CUR` for every action, `OPT ≤ 4L · CUR`, and `L ≤ ⌈log₂ C⌉`. -/
def port_theorem5_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (C : ℝ), IsCostRangeSetting M C →
    (∀ a, welfare M a ≤ 4 * costBuckets M * CUR M) ∧
      OPT M ≤ 4 * costBuckets M * CUR M ∧ costBuckets M ≤ ⌈Real.logb 2 C⌉₊

theorem port_theorem5_b_verdict : port_theorem5_b := by
  sorry

end CurvedContracts
