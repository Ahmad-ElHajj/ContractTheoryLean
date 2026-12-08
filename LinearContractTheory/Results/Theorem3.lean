/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Theorem 3: the factor n is tight, even under MLRP (§5.1)

Blueprint: `blueprint/Theorem3.md`.
The statement is identical to `theorem3` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **DRT Theorem 3.** For every `n` and `ε > 0` there is a setting with `n` actions and `n`
outcomes (sorted by increasing reward, each reachable), satisfying MLRP, where linear contracts
lose a factor of at least `n − ε`. Moreover, as DRT remark after the theorem, the optimal
contract in this setting is monotone (`MON = OPT`). -/
theorem theorem3 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M ∧ MON M = OPT M := by
  sorry

end

end LinearContractTheory
