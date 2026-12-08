/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Thm 18: monotone implementability under TP₃ (§5)

Source: main.tex §5, Theorem 18.
Blueprint: `blueprint/curved/ThmTp3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_tp3`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Thm 18 (monotone implementability under TP₃).** Let `F` be TP₃ with distinct rows
and `0 = c_1 < ⋯ < c_n` (outcomes sorted by increasing reward). Then for all `λ`,
`Φ_1(λ) < ⋯ < Φ_n(λ)`, and for all `k < i < l` the ratio
`r_{kil}(λ) = (Φ_l(λ) − Φ_i(λ))/(Φ_i(λ) − Φ_k(λ))` is non-decreasing in `λ`. Consequently
`Λ_i = {λ : r_{kil}(λ) ≤ (c_l − c_i)/(c_i − c_k) ∀ k < i < l}` is a closed down-set,
`Λ_i = (−∞, λ̄_i]` for some `λ̄_i ∈ [−∞, +∞]`, and the set of implementable actions is
non-increasing in `λ`. -/
def thm_tp3 : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsTP3Setting M →
    (∀ lam : ℝ, StrictMono (fun i => expTransfer M lam i)) ∧
    (∀ k i l : Fin n, k < i → i < l →
      Monotone (fun lam => (expTransfer M lam l - expTransfer M lam i) /
        (expTransfer M lam i - expTransfer M lam k))) ∧
    (∀ i : Fin n, curvatureSet M i =
      {lam | ∀ k l : Fin n, k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)}) ∧
    (∀ i : Fin n, IsClosed (curvatureSet M i) ∧
      curvatureSet M i = {lam : ℝ | (lam : EReal) ≤ curvatureThreshold M i}) ∧
    Antitone (fun lam => {i | lam ∈ curvatureSet M i})

theorem thm_tp3_verdict : thm_tp3 := by
  sorry

end CurvedContracts
