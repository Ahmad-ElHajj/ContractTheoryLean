/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Corollary 1

Source: DRT Cor 1 (PORTING #14, group G1).
Blueprint: `blueprint/curved/PortCorollary1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary1`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`, `i = 0`, `α = α* = 3 ln 2/13`: action 0
-- is implemented at `α*`, but `α* < α_{e 1}(λ) = α*` fails.
/-- **Port of DRT Cor 1 (fixed λ).** (PORTING #14.) Along an enumeration `e` of `curvedImpl M λ`
by increasing `Φ(λ)`, for `α ∈ [0, 1]`: if `i + 1 < N_λ`, the curved contract `(α, λ)` implements
`e i` iff `α_{e i}(λ) ≤ α < α_{e (i+1)}(λ)`; for the last action, iff `α_{e i}(λ) ≤ α`. -/
def port_corollary1 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i < Ncurved M lam →
      ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        (i + 1 < Ncurved M lam → (Implements M (curvedWage M α lam) (e i) ↔
          minShareCurved M lam (e i) ≤ α ∧ α < minShareCurved M lam (e (i + 1)))) ∧
        (i + 1 = Ncurved M lam → (Implements M (curvedWage M α lam) (e i) ↔
          minShareCurved M lam (e i) ≤ α))

theorem port_corollary1_verdict : port_corollary1 := by
  sorry

end CurvedContracts
