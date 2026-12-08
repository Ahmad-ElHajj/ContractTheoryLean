/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# Shared preliminaries for the proofs of DRT's claims

Basic lemmas about the definitions of `Definition.lean` that several result files use: payments
of linear, affine and point-mass contracts, implementation by linear contracts in terms of
`(R, c)`, invariance of implementation and payoff, bounds on `OPT`, `ALG` and `MON`, and facts
about MLR and first-order dominance. See `blueprint/README.md` for the list.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

variable {A O : Type*}

end LinearContractTheory
