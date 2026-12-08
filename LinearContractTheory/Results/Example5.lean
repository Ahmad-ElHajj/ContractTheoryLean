/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 5: binomial distributions satisfy MLRP (App. B.1)

Blueprint: `blueprint/Example5.md`.
The statement is identical to `example5` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O] [LinearOrder O]

/-- **Example 5** (binomial distributions). If outcome `j` is the number of successes in `m − 1`
Bernoulli trials with success probability `p_a`, and costlier actions have higher `p_a`, MLRP
holds. -/
theorem example5 {m : ℕ} (M : Model A (Fin m)) (p : A → ℝ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hlaw : ∀ a (j : Fin m), (M.law a).weights j =
      (m - 1).choose j * p a ^ (j : ℕ) * (1 - p a) ^ (m - 1 - j))
    (hc : ∀ a a', M.cost a < M.cost a' → p a < p a') : MLRP M := by
  sorry

end

end LinearContractTheory
