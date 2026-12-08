/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Lemma 4: the telescoping welfare bound (§5.1)

Blueprint: `blueprint/Lemma4.md`.
The statement is identical to `lemma4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 4.** For every `k ≤ N`: `R_k − c_k ≤ ∑_{i ≤ k} (1 − α_{i−1,i}) R_i`. -/
theorem lemma4 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {k : ℕ} (hk : k < N M) :
    welfare M (e k) ≤
      ∑ i ∈ Finset.range (k + 1), (1 - chainShare M e i) * expReward M (e i) := by
  sorry

end

end LinearContractTheory
