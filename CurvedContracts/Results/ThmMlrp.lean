/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Thm 26: under MLRP, convexity makes every action cheaper (§6)

Source: main.tex §6, Theorem 26.
Blueprint: `blueprint/curved/ThmMlrp.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_mlrp`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Thm 26 (under MLRP, convexity makes every action cheaper).** Let `F` satisfy MLRP
(TP₂) with distinct rows. For `k < i`, `ρ_{ki}(λ)` is non-increasing in `λ`. Hence for every
action `i` the payment `P_i(λ)` is non-increasing, and `U_i(λ)` non-decreasing, on `Λ_i`. -/
def thm_mlrp : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsTP2Setting M →
    (∀ k i : Fin n, k < i → Antitone (fun lam => transferRatio M lam k i)) ∧
    ∀ i : Fin n,
      AntitoneOn (fun lam => minCurvedPayment M lam i) (curvatureSet M i) ∧
        MonotoneOn (fun lam => curvedUtility M lam i) (curvatureSet M i)

theorem thm_mlrp_verdict : thm_mlrp := by
  sorry

end CurvedContracts
