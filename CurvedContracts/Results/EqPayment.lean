/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex eq. (3): the minimal payment `P_i(λ)` (§6)

Source: main.tex §6, eq. (3) and the paragraph after it.
Blueprint: `blueprint/curved/EqPayment.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `eq_payment`: not flagged (main.tex's claim).
* `eq_payment_value`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex §6, eq. (3).** For `λ ∈ Λ_i`, the minimal expected payment implementing `i` with
curvature `λ` is `P_i(λ) = max_{k : Φ_k(λ) < Φ_i(λ)} (c_i − c_k)/(1 − ρ_{ki}(λ)) ∨ 0`. (An empty
maximum is Lean's `0`, which the `∨ 0` absorbs.) -/
def eq_payment : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (i : A) (lam : ℝ), lam ∈ curvatureSet M i →
      minCurvedPayment M lam i =
        max (⨆ k : {k : A // expTransfer M lam k < expTransfer M lam i},
          (M.cost i - M.cost k) / (1 - transferRatio M lam k i)) 0

theorem eq_payment_verdict : eq_payment := by
  sorry

/-- **main.tex §6, after eq. (3).** `U*(λ) = max_{i : λ ∈ Λ_i} U_i(λ)` is the value of the best
contract with curvature `λ`, and `CUR = sup_λ U*(λ)`. -/
def eq_payment_value : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    (∀ lam : ℝ, CURat M lam = bestCurvedValue M lam) ∧ CUR M = ⨆ lam : ℝ, bestCurvedValue M lam

theorem eq_payment_value_verdict : eq_payment_value := by
  sorry

end CurvedContracts
