/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex §5.2, opening paragraph: TP₂ and TP₃ examples

Source: main.tex §5.2, opening paragraph (exponential families, deterministic technologies).
Blueprint: `blueprint/curved/TpExamples.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `tp_exponential_family`: not flagged (main.tex's claim).
* `tp3_deterministic`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex §5.2, opening paragraph (exponential families).** "Exponential families
`F_{ij} ∝ b_j e^{θ_i s_j}` with `θ_i, s_j` increasing are TP_k for every `k`": every ordered minor,
of every order, of the law matrix is nonnegative. (`b_j ≥ 0`; the law fixes the normalizing
constant. A fact about laws, so no setting is assumed.) "Increasing" is read as strictly
increasing (fix pass 2, reading convention); here it strengthens a hypothesis. -/
def tp_exponential_family : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)) (b s : Fin m → ℝ) (θ : Fin n → ℝ),
    (∀ j, 0 ≤ b j) → StrictMono θ → StrictMono s →
    (∀ i j, (M.law i).weights j =
      b j * Real.exp (θ i * s j) / ∑ j' : Fin m, b j' * Real.exp (θ i * s j')) →
      ∀ p : ℕ, MinorsNonneg p (lawMatrix M)

theorem tp_exponential_family_verdict : tp_exponential_family := by
  sorry

/-- **main.tex §5.2, opening paragraph (deterministic technologies).** "Deterministic technologies
with increasing `y_i` are TP₃ as well" (outcomes sorted by increasing reward, as in §5.2). A fact
about laws, so no setting is assumed. "Increasing `y_i`" is read as strictly increasing (fix
pass 2, reading convention); here it strengthens a hypothesis. -/
def tp3_deterministic : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)) (y : Fin n → ℝ),
    StrictMono M.reward → IsDeterministic M y → StrictMono y → IsTP3 M

theorem tp3_deterministic_verdict : tp3_deterministic := by
  sorry

end CurvedContracts
