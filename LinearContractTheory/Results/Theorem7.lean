/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Theorem 7: Theorem 3 with three outcomes (App. F.2)

Blueprint: `blueprint/Theorem7.md`.
The statement is identical to `theorem7` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **DRT Theorem 7** (Appendix F.2: Theorem 3 with only `m = 3` outcomes). For every `n` and
`ε > 0` there is a setting with `n` actions and `3` outcomes, satisfying MLRP, where linear
contracts lose a factor of at least `n − ε`.

DRT state "at least `n`", but their proof shows `OPT/ALG → n` along a family of settings, and
Theorem 2 gives `OPT ≤ n · ALG`; the statement is the `n − ε` version the proof establishes. It
also gives DRT's summary claim (d): with `m ≥ 3` outcomes the loss can be arbitrarily large. As
DRT remark, all `n` actions are linearly implementable even with only three outcomes (`N = n`). -/
theorem theorem7 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M ∧ N M = n := by
  sorry

end

end LinearContractTheory
