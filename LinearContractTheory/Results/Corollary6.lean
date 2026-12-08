/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Corollary 6: the Ω(log H) lower bound (§5.2)

Blueprint: `blueprint/Corollary6.md`.
The statement is identical to `corollary6` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **DRT Corollary 6.** For every range `[1, H)` there is a setting with `n = ⌈log₂ H⌉` actions
and `n` outcomes, satisfying MLRP, with all expected rewards in `[1, H)`, where linear contracts
lose a factor of at least `n / 2 = Ω(log H)`. (DRT write `n = log H`; the ceiling matches their
`⌈log H⌉` buckets, one action per bucket.) -/
theorem corollary6 (H : ℝ) (hH : 1 < H) (n : ℕ) (hn : n = ⌈Real.logb 2 H⌉₊) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧
        (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < ALG M ∧ (n / 2) * ALG M ≤ OPT M := by
  sorry

end

end LinearContractTheory
