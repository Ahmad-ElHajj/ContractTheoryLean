/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Example 20: a disconnected `Λ_a` (§5)

Source: main.tex §5, Example 20.
Blueprint: `blueprint/curved/ExDisconnected.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `ex_disconnected`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Example 20 (a disconnected `Λ_a` with two actions)** (weak setting: A2, A3, no A1;
user decision). Both actions have mean `1.3`; `S_2 − S_1 = 0.1 · (2, −3, 1)` on `[0, 1)`, `[1, 2)`,
`[2, 3)`; with `u = e^λ`, `Φ_2(λ) − Φ_1(λ) = 0.1 φ_λ(1) (u − 1)(u − 2)`; hence
`Λ_2 = (−∞, 0) ∪ (log 2, ∞)`, which is not closed. -/
def ex_disconnected : Prop :=
  ∀ M : Model (Fin 2) (Fin 4), IsDisconnectedExample M →
    IsWeakSetting M ∧ expReward M 0 = 13/10 ∧ expReward M 1 = 13/10 ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1, survival M 1 s - survival M 0 s = 2/10) ∧
    (∀ s ∈ Set.Ico (1 : ℝ) 2, survival M 1 s - survival M 0 s = -3/10) ∧
    (∀ s ∈ Set.Ico (2 : ℝ) 3, survival M 1 s - survival M 0 s = 1/10) ∧
    (∀ lam : ℝ, expTransfer M lam 1 - expTransfer M lam 0 =
      1/10 * curvedTransform lam 1 * (Real.exp lam - 1) * (Real.exp lam - 2)) ∧
    curvatureSet M 1 = Set.Iio 0 ∪ Set.Ioi (Real.log 2) ∧ ¬ IsClosed (curvatureSet M 1)

theorem ex_disconnected_verdict : ex_disconnected := by
  sorry

end CurvedContracts
