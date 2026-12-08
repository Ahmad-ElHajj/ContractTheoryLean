/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Lemma 4

Source: DRT Lemma 4 (PORTING #25, group G1).
Blueprint: `blueprint/curved/PortLemma4.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma4`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness P (PORTING §4) at `λ = ln 2`, `k = 1`: `W_{e 1} = 11/10`, while the sum
-- is `1 − 71/65 = −6/65`.
/-- **Port of DRT Lemma 4 (fixed λ).** (PORTING #25.) Along an enumeration `e` of
`curvedImpl M λ`, for every `k < N_λ`,
`R_{e k} − c_{e k} ≤ ∑_{i ≤ k} (R_{e i} − α_{e (i−1), e i}(λ) Φ_{e i}(λ))`. -/
def port_lemma4 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ k : ℕ, k < Ncurved M lam →
      welfare M (e k) ≤
        ∑ i ∈ Finset.range (k + 1),
          (expReward M (e i) - chainShareCurved M lam e i * expTransfer M lam (e i))

theorem port_lemma4_verdict : port_lemma4 := by
  sorry

end CurvedContracts
