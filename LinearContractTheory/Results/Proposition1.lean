/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 1: MLR implies FOSD, not conversely (§2)

Blueprint: `blueprint/Proposition1.md`.
The statements are identical to `proposition1`, `proposition1_converse_fails` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O]
variable [LinearOrder O]

/-- **Proposition 1** (MLR ⟹ FOSD). -/
theorem proposition1 (F G : StdSimplex ℝ O)
    (h : LikelihoodRatioMonotone F.weights G.weights) :
    FirstOrderDominates F.weights G.weights := by
  sorry

end

section

variable {A O : Type*}

/-- **Proposition 1**, second part: the converse does not hold. -/
theorem proposition1_converse_fails :
    ∃ F G : StdSimplex ℝ (Fin 3),
      FirstOrderDominates F.weights G.weights ∧ ¬ LikelihoodRatioMonotone F.weights G.weights := by
  sorry

end

end LinearContractTheory
