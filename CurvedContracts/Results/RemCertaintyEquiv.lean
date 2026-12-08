/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Remark 8: certainty equivalents (§3)

Source: main.tex §3, Remark 8 (both parts).
Blueprint: `blueprint/curved/RemCertaintyEquiv.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `rem_certainty_equiv`: not flagged (main.tex's claim).
* `rem_certainty_equiv_monotone`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Remark 8 (certainty equivalents), first part.** `Φ_a(λ) = φ_λ(κ_a(λ))`, so for fixed
`λ` the ranking of actions by expected transfer is the ranking by `κ_a(λ)`. -/
def rem_certainty_equiv : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    (∀ lam, expTransfer M lam a = curvedTransform lam (certaintyEquiv M lam a)) ∧
    ∀ (lam : ℝ) (b : A),
      expTransfer M lam a ≤ expTransfer M lam b ↔ certaintyEquiv M lam a ≤ certaintyEquiv M lam b

theorem rem_certainty_equiv_verdict : rem_certainty_equiv := by
  sorry

/-- **main.tex Remark 8, second part.** `κ_a` is non-decreasing in `λ` and moves from `min supp`
(`λ → −∞`) through the mean (`λ = 0`, by definition) to `max supp` (`λ → +∞`) of the reward
distribution of `a`. -/
def rem_certainty_equiv_monotone : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    Monotone (fun l => certaintyEquiv M l a) ∧
      Tendsto (fun l => certaintyEquiv M l a) atBot (𝓝 (bottomReward M a)) ∧
      Tendsto (fun l => certaintyEquiv M l a) atTop (𝓝 (topReward M a))

theorem rem_certainty_equiv_monotone_verdict : rem_certainty_equiv_monotone := by
  sorry

end CurvedContracts
