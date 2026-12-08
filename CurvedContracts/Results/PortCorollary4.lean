/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Corollary 4

Source: DRT Cor 4 (PORTING #17, group G1).
Blueprint: `blueprint/curved/PortCorollary4.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary4_a`: true (PORTING).
* `port_corollary4_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Cor 4 (fixed λ; both roles of `R` preserved).** (PORTING #17(a).) Two settings
whose actions correspond by a bijection `b` preserving expected rewards (the revenue), costs and
expected transfers `Φ(λ)` (the slope) have the same implementability and the same principal
payoff under every curved contract `(α, λ)` with `α ∈ [0, 1]`. Hypothesis added: `b` preserves
`Φ(λ)` (DRT's "same `R`" carries both roles of `R`). -/
def port_corollary4_a : Prop :=
  ∀ {A O A' O' : Type} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O'), IsSetting M → IsSetting M' → ∀ b : A ≃ A',
    (∀ a, expReward M' (b a) = expReward M a) → (∀ a, M'.cost (b a) = M.cost a) →
    ∀ lam : ℝ, (∀ a, expTransfer M' lam (b a) = expTransfer M lam a) →
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      (∀ a, Implements M (curvedWage M α lam) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧
        payoff M (curvedWage M α lam) = payoff M' (curvedWage M' α lam)

theorem port_corollary4_a_verdict : port_corollary4_a := by
  sorry

-- EXPECTED FALSE: witness C4 (PORTING §4) at `λ = ln 2`, `α = ln 2/5`: both settings have
-- `R = (0, 2)` and the same costs, but `M` implements action 0 and `M′` action 1. (DRT: "This
-- property is special to linear contracts.")
/-- **Port of DRT Cor 4 (fixed λ; literal).** (PORTING #17(b).) As `port_corollary4_a`, but `b`
preserves only expected rewards and costs, as in DRT. -/
def port_corollary4_b : Prop :=
  ∀ {A O A' O' : Type} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O'), IsSetting M → IsSetting M' → ∀ b : A ≃ A',
    (∀ a, expReward M' (b a) = expReward M a) → (∀ a, M'.cost (b a) = M.cost a) →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      (∀ a, Implements M (curvedWage M α lam) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧
        payoff M (curvedWage M α lam) = payoff M' (curvedWage M' α lam)

theorem port_corollary4_b_verdict : port_corollary4_b := by
  sorry

end CurvedContracts
