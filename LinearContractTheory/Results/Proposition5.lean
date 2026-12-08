/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 5: the optimal contract with two actions (App. C)

Blueprint: `blueprint/Proposition5.md`.
The statement is identical to `proposition5` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

open Classical in
/-- **Proposition 5.** With `n = 2` actions, if an optimal contract implements the costly action
`a₂` rather than the zero-cost `a₁`, then the contract paying `c₂ / (F_{2,j} − F_{1,j})` only for
an outcome `j` maximizing the likelihood ratio `F_{2,j} / F_{1,j}` is optimal. -/
theorem proposition5 (M : Model (Fin 2) O) (hM : IsSetting M) (h₀ : M.cost 0 = 0)
    (hopt : ∃ t, IsOptimalContract M t ∧ Implements M t 1) :
    ∃ j, (∀ j', (M.law 1).weights j' * (M.law 0).weights j ≤
        (M.law 1).weights j * (M.law 0).weights j') ∧
      IsOptimalContract M (Pi.single j (M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j))) ∧
      Implements M (Pi.single j (M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j))) 1 := by
  sorry

end

end LinearContractTheory
