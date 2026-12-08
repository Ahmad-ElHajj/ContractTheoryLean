/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.LinImplEnum

/-!
# Port of DRT §3, the enumeration of `I_N`

Source: DRT §3, the enumeration of `I_N` (PORTING #11, group G1).
Blueprint: `blueprint/curved/PortLinImplEnum.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_exists_linImplEnum`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT §3, the enumeration of `I_N` (fixed λ).** (PORTING #11.) For every curvature
`λ`, the actions of `curvedImpl M λ` can be indexed `e 0, …, e (N_λ − 1)` by increasing `Φ(λ)`
(the slope of the agent's line). -/
def port_exists_linImplEnum : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam : ℝ, ∃ e : ℕ → A, IsCurvedImplEnum M lam e

theorem port_exists_linImplEnum_verdict : port_exists_linImplEnum := by
  intro A O _ _ M hM lam
  obtain ⟨z, -⟩ := hM.hasZeroCostAction
  have : Nonempty A := ⟨z⟩
  refine LinImplEnum.exists_strictMonoOn_enum (Set.toFinite _) ?_
  rintro a ⟨α, -, ha⟩ b ⟨β, -, hb⟩ hab
  exact hM.noDominatedActions.cost_injective
    (cost_eq_of_bestResponse_curvedWage ha.1.1 hb.1.1 hab)

end CurvedContracts
