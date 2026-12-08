/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Lemma 1: monotonicity of the upper envelope (§3)

Blueprint: `blueprint/Lemma1.md`.
The statement is identical to `lemma1` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 1.** For `0 ≤ α < α' ≤ 1`, if `u(α) = a`, then `u(α')` is some action `a'`, and
either `a' = a` or `R_a < R_{a'}`, `c_a < c_{a'}` and `R_a − c_a ≤ R_{a'} − c_{a'}`.

DRT state the three inequalities with no case `a' = a`; they fail when `u(α) = u(α')`, which
can happen, so that case is allowed here. -/
theorem lemma1 (hM : IsSetting M) {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α < α') (hα' : α' ≤ 1) {a : A}
    (ha : OnUpperEnvelope (expReward M) M.cost α a) :
    (∃ a', OnUpperEnvelope (expReward M) M.cost α' a') ∧
      ∀ a', OnUpperEnvelope (expReward M) M.cost α' a' →
        a' = a ∨ (expReward M a < expReward M a' ∧ M.cost a < M.cost a' ∧
          welfare M a ≤ welfare M a') := by
  sorry

end

end LinearContractTheory
