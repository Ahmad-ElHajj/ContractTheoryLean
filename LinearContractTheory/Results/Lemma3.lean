/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Lemma 3: restricting to affine contracts (§4)

Blueprint: `blueprint/Lemma3.md`.
The statement is identical to `lemma3` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- **Lemma 3.** In an ambiguous setting, for every limited-liability contract `t` there are
compatible distributions `F` and an affine contract with `α₀, α₁ ≥ 0` whose payoff under `F` is
at least that of `t`. -/
theorem lemma3 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) (t : O → ℝ)
    (ht : Model.LimitedLiability t) :
    ∃ F, S.Compatible F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
      payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineContract α₀ α₁) := by
  sorry

end

end LinearContractTheory
