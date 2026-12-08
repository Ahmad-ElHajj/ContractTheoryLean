/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Cor 27: a finite candidate set under TP₃ (§6)

Source: main.tex §6, Corollary 27.
Blueprint: `blueprint/curved/CorCandidates.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_candidates`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Cor 27 (finite candidate set under TP₃).** Under the assumptions of Thm 18, the best
curvature for implementing `i` is the threshold `λ̄_i` (when it is finite). Thus
`CUR = max {max_{i : |λ̄_i| < ∞} U_i(λ̄_i), max_{i : λ̄_i = +∞} lim_{λ→∞} U_i(λ)}` (the limits
exist). For the top action `n` with `F_{nm} > 0`,
`lim_{λ→∞} P_n(λ) = max_{k<n} (c_n − c_k)/(1 − F_{km}/F_{nm})`, the cost of the best contract
that pays only on the top outcome. Actions are `Fin (n + 1)` and outcomes `Fin (m + 1)`, so that
the top ones are `Fin.last`. (The root-finding remark is not stated.) -/
def cor_candidates : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin (n + 1)) (Fin (m + 1))), IsTP3Setting M →
    (∀ (i : Fin (n + 1)) (r : ℝ), curvatureThreshold M i = r →
      r ∈ curvatureSet M i ∧ ∀ lam ∈ curvatureSet M i, curvedUtility M lam i ≤ curvedUtility M r i) ∧
    (∃ L : Fin (n + 1) → ℝ,
      (∀ i, curvatureThreshold M i = ⊤ →
        Tendsto (fun lam => curvedUtility M lam i) atTop (𝓝 (L i))) ∧
      CUR M = max
        (⨆ i : {i : Fin (n + 1) // ∃ r : ℝ, curvatureThreshold M i = r},
          curvedUtility M (curvatureThreshold M i).toReal i)
        (⨆ i : {i : Fin (n + 1) // curvatureThreshold M i = ⊤}, L i)) ∧
    (0 < (M.law (Fin.last n)).weights (Fin.last m) →
      Tendsto (fun lam => minCurvedPayment M lam (Fin.last n)) atTop
        (𝓝 (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)))) ∧
      (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m))) =
        sInf {M.payment (Pi.single (Fin.last m) β) (Fin.last n) | (β : ℝ)
          (_ : 0 ≤ β ∧ M.BestResponse (Pi.single (Fin.last m) β) (Fin.last n))})

theorem cor_candidates_verdict : cor_candidates := by
  sorry

end CurvedContracts
