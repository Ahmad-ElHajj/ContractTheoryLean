/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Thm 16: the structure of `Λ_a` (§5)

Source: main.tex §5, Theorem 16.
Blueprint: `blueprint/curved/ThmFinite.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_finite`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Thm 16 (structure of `Λ_a`).** For every action `a`, `Λ_a` is a finite union of
intervals with at most `(m − 2) C(n, 2) + 1` connected components: the union of that many
intervals (`OrdConnected` sets, possibly empty). For `m = 1` the truncated `m − 2 = 0` gives the
bound `1`. -/
def thm_finite : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    ∃ I : Fin ((Fintype.card O - 2) * (Fintype.card A).choose 2 + 1) → Set ℝ,
      (∀ q, (I q).OrdConnected) ∧ curvatureSet M a = ⋃ q, I q

theorem thm_finite_verdict : thm_finite := by
  sorry

end CurvedContracts
