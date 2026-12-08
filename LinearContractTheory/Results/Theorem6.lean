/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Theorem 6: monotone contracts lose a factor n − 1 (§6, App. G)

Blueprint: `blueprint/Theorem6.md`.
The statement is identical to `theorem6` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **DRT Theorem 6.** For every `n` and `ε > 0` there is a setting with `n` actions (and `4`
outcomes, as in DRT's construction), satisfying MLRP, where *monotone* contracts lose a factor of
at least `n − 1 − ε`. (DRT: the loss "approaches `n − 1`".) -/
theorem theorem6 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 4),
      IsMLRPSetting M ∧
        0 < MON M ∧ (n - 1 - ε) * MON M ≤ OPT M := by
  sorry

end

end LinearContractTheory
