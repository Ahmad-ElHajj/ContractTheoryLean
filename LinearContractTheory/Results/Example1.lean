/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 1: a non-monotone optimal contract (§1, App. A.1)

Blueprint: `blueprint/Example1.md`.
The statement is identical to `example1` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **Example 1** (DRT §1 and App. A.1). The unique optimal contract is
`t = (0, 0, 8/55, 216/55, 112/55, 0)`, DRT's `t ≈ (0, 0, 0.15, 3.93, 2.04, 0)`; it implements
`a₃` and only `a₃`, with expected payment `112/55 ≈ 2.04` and payoff `2597/880 ≈ 2.95`, and
"all IC constraints in the LP are tight" (every action gives the agent `2/55`). "If the
payments are constrained to be monotone, or if the number of positive payments is constrained to
be `< 3`, then `a₃` can no longer be implemented for expected payment of merely `2.04`."

The exact values were computed by solving DRT's LP for each action in rational arithmetic. -/
theorem example1 (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) :
    OPT M = 2597 / 880 ∧
      (∀ t, IsOptimalContract M t ↔ t = ![0, 0, 8/55, 216/55, 112/55, 0]) ∧
      (∀ a, Implements M ![0, 0, 8/55, 216/55, 112/55, 0] a ↔ a = 2) ∧
      (∀ a, M.agentUtility ![0, 0, 8/55, 216/55, 112/55, 0] a = 2/55) ∧
      ∀ t, Model.LimitedLiability t → M.BestResponse t 2 →
        (Monotone t ∨ Set.ncard {o | 0 < t o} < 3) → 112 / 55 < M.payment t 2 := by
  sorry

end

end LinearContractTheory
