/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT §2, "an optimal contract exists"

Source: DRT §2 and App. A.3, "an optimal contract exists, and it is a min-pay contract" (PORTING #4,
group G2).
Blueprint: `blueprint/curved/PortOptimalContractExists.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_optimalContract_exists_a`: true (PORTING).
* `port_optimalContract_exists_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT §2, "an optimal contract exists, and it is a min-pay contract" (fixed λ;
attained).** (PORTING #4(a); orchestrator decision 5.) For every curvature `λ`, some curved
contract `(α, λ)`, `α ≥ 0`, implements an action `a` at the minimal payment `P_a(λ)`
(`minCurvedPayment`) and attains the best payoff `CURat λ` of curvature `λ`. Both ports of this
row are attainment claims: this one at a fixed curvature, `port_optimalContract_exists_b` over
all curvatures (neither is a supremum reading). -/
def port_optimalContract_exists_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    ∃ (a : A) (α : ℝ), 0 ≤ α ∧ Implements M (curvedWage M α lam) a ∧
      α * expTransfer M lam a = minCurvedPayment M lam a ∧
      payoff M (curvedWage M α lam) = CURat M lam

theorem port_optimalContract_exists_a_verdict : port_optimalContract_exists_a := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): `CUR = 5/3` is not attained.
/-- **Port of DRT §2, "an optimal contract exists, and it is a min-pay contract" (sup over λ;
attained).** (PORTING #4(b); orchestrator decision 5.) Some curved contract `(α, λ)`, `α ≥ 0`,
implements an action `a` at the least payment of all curved contracts making `a` a best
response, and attains `CUR`. -/
def port_optimalContract_exists_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∃ (a : A) (α lam : ℝ), 0 ≤ α ∧ Implements M (curvedWage M α lam) a ∧
      M.payment (curvedWage M α lam) a =
        sInf {M.payment (curvedWage M β l) a |
          (β : ℝ) (l : ℝ) (_ : 0 ≤ β ∧ M.BestResponse (curvedWage M β l) a)} ∧
      payoff M (curvedWage M α lam) = CUR M

theorem port_optimalContract_exists_b_verdict : port_optimalContract_exists_b := by
  sorry

end CurvedContracts
