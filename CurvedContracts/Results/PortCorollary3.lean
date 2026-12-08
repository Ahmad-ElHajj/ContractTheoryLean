/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction

/-!
# Port of DRT Corollary 3

Source: DRT Cor 3 (PORTING #16, group G1).
Blueprint: `blueprint/curved/PortCorollary3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary3`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Cor 3 (fixed λ).** (PORTING #16.) Along an enumeration `e` of `curvedImpl M λ`,
the least implementing share is the indifference share with the previous action,
`α_{e i}(λ) = α_{e (i−1), e i}(λ)`, and `α_{e 0}(λ) = c_{e 0}/Φ_{e 0}(λ)`. -/
def port_corollary3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i < Ncurved M lam →
      minShareCurved M lam (e i) = chainShareCurved M lam e i

theorem port_corollary3_verdict : port_corollary3 := by
  intro A O _ _ M hM lam e he i hi
  exact minShareCurved_eq_chainShareCurved hM he hi

end CurvedContracts
