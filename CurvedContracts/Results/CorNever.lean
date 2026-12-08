/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Cor 22: never-implementable actions (§5)

Source: main.tex §5, Corollary 22.
Blueprint: `blueprint/curved/CorNever.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_never`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

open Classical in
/-- **main.tex Cor 22 (never-implementable actions).** If some mixture of the other actions has
strictly lower cost and a reward distribution that first-order dominates that of `i`, then
`Λ_i = ∅` (indeed no monotone contract makes `i` a best response; "monotone" is monotone in the
reward). More generally `Λ_i = ∅` iff for every `λ` there is a mixture as in Prop 13(d). -/
def cor_never : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i : A,
    ((∃ μ : StdSimplex ℝ {j : A // j ≠ i},
        expectedUtility (fun j => M.cost j.val) μ < M.cost i ∧
          ∀ s : ℝ, survival M i s ≤ expectedUtility (fun j => survival M j.val s) μ) →
      curvatureSet M i = ∅ ∧
        ∀ t : O → ℝ, Model.LimitedLiability t → IsRewardMonotone M.reward t →
          ¬ M.BestResponse t i) ∧
    (curvatureSet M i = ∅ ↔ ∀ lam : ℝ, ∃ μ : StdSimplex ℝ {j : A // j ≠ i},
      expTransfer M lam i ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
        expectedUtility (fun j => M.cost j.val) μ < M.cost i)

theorem cor_never_verdict : cor_never := by
  sorry

end CurvedContracts
