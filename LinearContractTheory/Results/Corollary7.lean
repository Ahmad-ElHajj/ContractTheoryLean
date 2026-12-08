/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Corollary 7: the Ω(log C) lower bound (§5.3, App. F.3)

Blueprint: `blueprint/Corollary7.md`.
The statement is identical to `corollary7` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **DRT Corollary 7.** For every range `[1, C)` with `log₂(2C) ≥ 3`, there is a setting with
`n = ⌊log₂(2C)⌋` actions and `n` outcomes, satisfying MLRP, with all costs in `[1, C)`, where
linear contracts lose a factor of at least `(n − 1)/2 = Ω(log C)`. (`1 < C` is part of "the range
`[1, C)`"; without it, Mathlib's `Real.logb` of a negative number would satisfy `hC`.)

DRT claim the factor `n/2`, but their construction (Theorem 3's with `ε = 1/2`) has costs
`c_1 = 0` and `c_2 = 1/2`, outside `[1, C)`. Shifting every cost up by `1` puts the costs in
`[1, C)` and lowers the bound to `(n − 1)/2`, which keeps the `Ω(log C)` claim. As in Theorem 5,
the settings satisfy A1–A2 but not A3. -/
theorem corollary7 (C : ℝ) (hC₁ : 1 < C) (hC : 3 ≤ Real.logb 2 (2 * C)) (n : ℕ)
    (hn : n = ⌊Real.logb 2 (2 * C)⌋₊) :
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < ALG M ∧ ((n - 1) / 2) * ALG M ≤ OPT M := by
  sorry

end

end LinearContractTheory
