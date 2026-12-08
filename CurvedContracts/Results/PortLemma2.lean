/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Lemma 2

Source: DRT Lemma 2 (PORTING #13, group G1); with the variant `port_lemma2_welfare` (fix pass 2, not
in DRT).
Blueprint: `blueprint/curved/PortLemma2.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma2`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_lemma2_welfare`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`, `α* = 3 ln 2/13`: actions 0 and 1 tie
-- for the agent (`3/13`) and the principal prefers 0 (`10/13 > 7/26`), so 0 is implemented, but
-- the envelope (ties to the highest slope) selects 1.
/-- **Port of DRT Lemma 2 (fixed λ).** (PORTING #13.) For `α ∈ [0, 1]`, the curved contract
`(α, λ)` implements `a` iff `a` is on the upper envelope of the lines `α Φ_b(λ) − c_b` (ties to
the highest slope).

The envelope's tie-break uses the slope `Φ(λ)` (orchestrator decision 3). DRT's "highest `R_a`"
carries both roles of `R`, and DRT justify it by the principal's choice (Lemma 2's proof). Under
curved contracts the principal breaks agent ties by welfare `R − c` (at a tie, maximizing
`R − αΦ` is maximizing `R − c`), which can differ from the highest slope; that difference is the
whole reason this port is expected false. The "principal tie-break" reading is stated as
`port_lemma2_welfare` (auditor D, round 1, S3; C3 decision). -/
def port_lemma2 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ a : A,
      (Implements M (curvedWage M α lam) a ↔ OnUpperEnvelope (expTransfer M lam) M.cost α a)

theorem port_lemma2_verdict : port_lemma2 := by
  sorry

/-- **Variant of port `port_lemma2`; not in DRT.** DRT Lemma 2 ported with the **principal's**
tie-break: for `α ∈ [0, 1]`, the curved contract `(α, λ)` implements `a` iff `a` is on the upper
envelope of the lines `α Φ_b(λ) − c_b`, with ties going to the highest welfare `R_b − c_b`
(`OnUpperEnvelopeWelfare`), which is what `Implements` selects. Hypotheses and the range of `α`
are those of `port_lemma2`.

It is definitional: the equivalence holds for every `α` and every model, with no setting
hypothesis (proved in Lean by auditors A and C, round 2); at `λ = 0`, under A2 and
`α ∈ [0, 1]`, `OnUpperEnvelopeWelfare` coincides with DRT's `OnUpperEnvelope` (auditor C,
round 2), so this is exactly DRT Lemma 2 at `λ = 0` (unfold `Implements`: at an agent tie, the principal's
`R_b − α Φ_b(λ)` differs from `R_b − c_b` by the common envelope value). It isolates the envelope's
slope tie-break as the only failure of `port_lemma2` (auditor C's witness W at `λ = ln 2`: actions
0 and 1 tie for the agent, the principal prefers 0, the slope tie-break selects 1; auditor D,
round 1, S3). -/
def port_lemma2_welfare : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ a : A,
      (Implements M (curvedWage M α lam) a ↔
        OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a)

theorem port_lemma2_welfare_verdict : port_lemma2_welfare := by
  sorry

end CurvedContracts
