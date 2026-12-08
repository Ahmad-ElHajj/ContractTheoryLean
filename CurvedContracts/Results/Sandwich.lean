/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex eq. (1): the sandwich `LIN ≤ CUR ≤ MON ≤ OPT ≤ W` (§1)

Source: main.tex §1, eq. (1).
Blueprint: `blueprint/curved/Sandwich.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `sandwich`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex §1, eq. (1).** "Since linear ⊂ curved ⊂ monotone, `LIN ≤ CUR ≤ MON ≤ OPT ≤ W`."
Monotone contracts (`MON`) are monotone in the outcome order, which `Monotone M.reward` ties to
the rewards. -/
def sandwich : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsSetting M → Monotone M.reward →
      ALG M ≤ CUR M ∧ CUR M ≤ MON M ∧ MON M ≤ OPT M ∧ OPT M ≤ maxWelfare M

theorem sandwich_verdict : sandwich := by
  sorry

end CurvedContracts
