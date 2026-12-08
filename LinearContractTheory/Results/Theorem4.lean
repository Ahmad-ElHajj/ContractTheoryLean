/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Theorem 4: the O(log H) bound in the range of expected rewards (§5.2)

Blueprint: `blueprint/Theorem4.md`.
The statement is identical to `theorem4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O] (M : Model A O)

/-- **DRT Theorem 4.** If every expected reward lies in `[1, H)`, linear contracts lose at most a
factor `2K = O(log H)`, even against the welfare of every action. (`K` counts the buckets of
all actions, as in DRT's statement; their proof only needs the buckets of `I_N`.) -/
theorem theorem4 [Fintype A] (hM : IsSetting M) {H : ℝ}
    (hR : ∀ a, expReward M a ∈ Set.Ico 1 H) :
    (∀ a, welfare M a ≤ 2 * rewardBuckets M * ALG M) ∧ OPT M ≤ 2 * rewardBuckets M * ALG M ∧
      rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊ := by
  sorry

end

end LinearContractTheory
