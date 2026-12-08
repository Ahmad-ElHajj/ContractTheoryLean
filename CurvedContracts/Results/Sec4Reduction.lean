/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction

/-!
# main.tex §4, opening paragraph: the reduction to linear contracts on `G_λ`

Source: main.tex §4, opening paragraph.
Blueprint: `blueprint/curved/Sec4Reduction.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `sec4_reduction`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex §4, opening paragraph.** The curved contract `(α, λ)` on `G` is the linear contract
`α` on `G_λ`, and the agent's utility is identical in both; the principal's is not: it is
`R_a − α Φ_a(λ)` on `G`, while it would be `(1 − α) Φ_a(λ)` on `G_λ`. -/
def sec4_reduction : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (a : A),
      curvedWage M α lam = linearWage (transformedModel M lam) α ∧
      M.agentUtility (curvedWage M α lam) a =
        (transformedModel M lam).agentUtility (linearWage (transformedModel M lam) α) a ∧
      M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a ∧
      (transformedModel M lam).profit (linearWage (transformedModel M lam) α) a =
        (1 - α) * expTransfer M lam a

theorem sec4_reduction_verdict : sec4_reduction := by
  intro A O _ _ M _ α lam a
  refine ⟨curvedWage_eq_linearWage M α lam, rfl, profit_curvedWage M α lam a, ?_⟩
  rw [profit_linearWage, expReward_transformedModel]

end CurvedContracts
