/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Theorem 6

Source: DRT Thm 6 (PORTING #35, group G3; it strengthens the lower half of main.tex Thm 31(b),
`thm_gaps_b`, in `ThmGaps.lean`).
Blueprint: `blueprint/curved/PortTheorem6.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem6`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Thm 6 (sup over λ).** (PORTING #35; kept beside main.tex Thm 31(b),
`thm_gaps_b`, whose lower half it strengthens: MLRP and `4` outcomes.) For every `n` and `ε > 0`
there is an MLRP setting with `n` actions and `4` outcomes where curved contracts lose a factor of
at least `n − 1 − ε` (`0 < CUR` and `(n − 1 − ε) CUR ≤ OPT`). -/
def port_theorem6 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 4), IsMLRPSetting M ∧ 0 < CUR M ∧ (n - 1 - ε) * CUR M ≤ OPT M

theorem port_theorem6_verdict : port_theorem6 := by
  sorry

end CurvedContracts
