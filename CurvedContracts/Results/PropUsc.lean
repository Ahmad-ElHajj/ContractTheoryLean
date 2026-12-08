/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Prop 29: existence on compact curvature ranges (§6)

Source: main.tex §6, Proposition 29 and its last clause.
Blueprint: `blueprint/curved/PropUsc.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_usc`: not flagged (main.tex's claim).
* `prop_usc_not_attained`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 29 (existence on compact curvature ranges).** `U*(λ)` is upper semicontinuous
on `ℝ`. Hence for every `L < ∞` an optimal curved contract with `|λ| ≤ L` exists. (`0 ≤ L` is
assumed: for `L < 0` no curvature is allowed.) -/
def prop_usc : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    UpperSemicontinuous (bestCurvedValue M) ∧
      ∀ L : ℝ, 0 ≤ L → ∃ α lam : ℝ, 0 ≤ α ∧ |lam| ≤ L ∧
        ∀ β μ : ℝ, 0 ≤ β → |μ| ≤ L → payoff M (curvedWage M β μ) ≤ payoff M (curvedWage M α lam)

theorem prop_usc_verdict : prop_usc := by
  sorry

/-- **main.tex Prop 29, last clause.** "Over all of `ℝ` the supremum may fail to be attained": in
some setting no curved contract has payoff `CUR`. -/
def prop_usc_not_attained : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧
    ¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M

theorem prop_usc_not_attained_verdict : prop_usc_not_attained := by
  sorry

end CurvedContracts
