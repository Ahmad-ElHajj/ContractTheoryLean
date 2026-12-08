/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 2: implementability (App. A.2)

Blueprint: `blueprint/Proposition2.md`.
The statement is identical to `proposition2` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Proposition 2** (implementability). An action is implementable up to tie-breaking iff no
convex combination of the other actions has the same distribution at a lower cost.
(Proved in atlas-lean as `Model.weaklyImplementable_iff_no_cheaperRivalMixture`.) -/
theorem proposition2 (a : A) : M.WeaklyImplementable a ↔ ¬ M.HasCheaperRivalMixture a := by
  exact M.weaklyImplementable_iff_no_cheaperRivalMixture a

end

end LinearContractTheory
