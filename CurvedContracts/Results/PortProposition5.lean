/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Proposition 5

Source: DRT Prop 5 (PORTING #43, group G2).
Blueprint: `blueprint/curved/PortProposition5.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition5_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_proposition5_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness E5 (PORTING §4; the PAPER_ERRATA §5 instance, not MLRP): `OPT = 5/4`,
-- while `CUR ≤ MON = 1`.
/-- **Port of DRT Prop 5 (sup over λ; `CUR = OPT`).** (PORTING #43(a); orchestrator decision 5.)
With two actions, if an optimal contract implements the costly action `a₂`, curved contracts are
optimal in the limit: `CUR = OPT`. (DRT's optimal contract pays on one outcome only; curved
contracts approach paying on the top outcome only as `λ → ∞`.) -/
def port_proposition5_a : Prop :=
  ∀ {O : Type} [Fintype O] (M : Model (Fin 2) O), IsSetting M → M.cost 0 = 0 →
    (∃ t, IsOptimalContract M t ∧ Implements M t 1) → CUR M = OPT M

theorem port_proposition5_a_verdict : port_proposition5_a := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): `CUR = OPT = 5/3` is not attained.
/-- **Port of DRT Prop 5 (sup over λ; attained).** (PORTING #43(b); orchestrator decision 5.) With
two actions, if an optimal contract implements the costly action `a₂`, some curved contract
(`α ≥ 0`) is optimal and implements `a₂`. -/
def port_proposition5_b : Prop :=
  ∀ {O : Type} [Fintype O] (M : Model (Fin 2) O), IsSetting M → M.cost 0 = 0 →
    (∃ t, IsOptimalContract M t ∧ Implements M t 1) →
      ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam) ∧
        Implements M (curvedWage M α lam) 1

theorem port_proposition5_b_verdict : port_proposition5_b := by
  sorry

end CurvedContracts
