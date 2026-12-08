/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Lemma 1

Source: DRT Lemma 1 (PORTING #12, group G1).
Blueprint: `blueprint/curved/PortLemma1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma1_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_lemma1_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`: the envelope action is 0 at `α = 0` and
-- 1 at `α' = 1/2`, with welfare `1` then `1/2`.
/-- **Port of DRT Lemma 1 (fixed λ; welfare `R − c`).** (PORTING #12(a); orchestrator
decision 2.) Envelope of the agent's lines `α Φ_b(λ) − c_b` (ties to the highest slope). For
`0 ≤ α < α' ≤ 1`, if `a` is on the envelope at `α`, then some `a'` is on it at `α'`, and every such
`a'` is `a` or has `Φ_a(λ) < Φ_{a'}(λ)`, `c_a < c_{a'}` and `R_a − c_a ≤ R_{a'} − c_{a'}`
(welfare is revenue minus cost: it keeps `R`). -/
def port_lemma1_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α α' : ℝ, 0 ≤ α → α < α' → α' ≤ 1 → ∀ a : A,
      OnUpperEnvelope (expTransfer M lam) M.cost α a →
        (∃ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a') ∧
        ∀ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a' →
          a' = a ∨ (expTransfer M lam a < expTransfer M lam a' ∧ M.cost a < M.cost a' ∧
            welfare M a ≤ welfare M a')

theorem port_lemma1_a_verdict : port_lemma1_a := by
  sorry

/-- **Port of DRT Lemma 1 (fixed λ; welfare `Φ − c`).** (PORTING #12(b); orchestrator
decision 2.) As `port_lemma1_a`, with the welfare of `G_λ`, `Φ_a(λ) − c_a`, in the last
inequality. -/
def port_lemma1_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α α' : ℝ, 0 ≤ α → α < α' → α' ≤ 1 → ∀ a : A,
      OnUpperEnvelope (expTransfer M lam) M.cost α a →
        (∃ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a') ∧
        ∀ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a' →
          a' = a ∨ (expTransfer M lam a < expTransfer M lam a' ∧ M.cost a < M.cost a' ∧
            expTransfer M lam a - M.cost a ≤ expTransfer M lam a' - M.cost a')

theorem port_lemma1_b_verdict : port_lemma1_b := by
  sorry

end CurvedContracts
