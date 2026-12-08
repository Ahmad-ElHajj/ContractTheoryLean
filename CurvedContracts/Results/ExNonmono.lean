/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Example 37: raising `α` lowers the expected reward (§8)

Source: main.tex §8, Example 37.
Blueprint: `blueprint/curved/ExNonmono.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `ex_nonmono`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Example 37 (raising `α` lowers the expected reward)** (weak setting: A2, A3, no A1;
user decision). At `λ = 1/2`, `Φ = (0, 3.44, 5.11)` (exactly `(0, 2(e − 1), (4/5)(e² − 1))`) while
`R = (0, 2, 1.6)`. The agent chooses `O` for `α < 0.058`, `A` for `α ∈ [0.058, 0.179]` and `G` for
`α > 0.179`, the thresholds being exactly `α₁ = 1/(10(e − 1))` and `α₂ = 3/(4(e − 1)(2e − 3))`:
increasing the commission beyond `α₂` makes the agent switch to a costlier action with a lower
expected reward. With `λ = 0` action `G` is never chosen. -/
def ex_nonmono : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsNonmonoExample M →
    IsWeakSetting M ∧
    expTransfer M (1/2) 0 = 0 ∧ expTransfer M (1/2) 1 = 2 * (Real.exp 1 - 1) ∧
    expTransfer M (1/2) 2 = 4/5 * (Real.exp 2 - 1) ∧
    |expTransfer M (1/2) 1 - 344/100| < 5/1000 ∧ |expTransfer M (1/2) 2 - 511/100| < 5/1000 ∧
    expReward M 0 = 0 ∧ expReward M 1 = 2 ∧ expReward M 2 = 8/5 ∧
    (∀ α : ℝ, 0 ≤ α →
      (Implements M (curvedWage M α (1/2)) 0 ↔ α < 1 / (10 * (Real.exp 1 - 1))) ∧
      (Implements M (curvedWage M α (1/2)) 1 ↔ 1 / (10 * (Real.exp 1 - 1)) ≤ α ∧
        α ≤ 3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3))) ∧
      (Implements M (curvedWage M α (1/2)) 2 ↔ 3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3)) < α)) ∧
    |1 / (10 * (Real.exp 1 - 1)) - 58/1000| < 5/10000 ∧
    |3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3)) - 179/1000| < 5/10000 ∧
    ∀ α : ℝ, 0 ≤ α → ¬ Implements M (curvedWage M α 0) 2

theorem ex_nonmono_verdict : ex_nonmono := by
  sorry

end CurvedContracts
