/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Lemma 7

Source: DRT Lemma 7 (PORTING #44, group G2); with the variant `port_lemma7_a_strict` (fix pass 2,
not in DRT).
Blueprint: `blueprint/curved/PortLemma7.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma7_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_lemma7_a_strict`: true (likely) (companion/variant table; auditors' analysis).
* `port_lemma7_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: witness T (PORTING §4; tied top rewards, which `IsOrderedSetting` allows): the
-- minimum payment is `1/10`, the curved infimum `3/20`. (Likely true under
-- `StrictMono M.reward`: that variant is `port_lemma7_a_strict`.)
/-- **Port of DRT Lemma 7 (sup over λ; infimum).** (PORTING #44(a); orchestrator decisions 5
and 8.) Under MLRP, if the highest-cost action `a` is implementable, curved contracts reach its
minimum payment in the limit: the infimum of the payments of the curved contracts (`α ≥ 0`, any
`λ`) that make `a` a best response with participation equals the payment of a min-pay contract
for `a`. (The infimum is written directly, not via `minCurvedPayment`.) -/
def port_lemma7_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ t, M.IsMinPay 0 t a ∧
          sInf {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
            (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
              M.Participates 0 (curvedWage M α lam) a)} = M.payment t a

theorem port_lemma7_a_verdict : port_lemma7_a := by
  sorry

/-- **Variant of port `port_lemma7_a`; not in DRT.** As `port_lemma7_a`, plus
`StrictMono M.reward` (`IsOrderedSetting` gives only `Monotone M.reward`). It excludes the
counterexample of auditors C and E (round 1, witness T): tied top rewards `x = (0, 1, 1)`, where
curved contracts must pay equally on the two top outcomes (minimum payment `1/10`, curved
infimum `3/20`). -/
def port_lemma7_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ t, M.IsMinPay 0 t a ∧
          sInf {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
            (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
              M.Participates 0 (curvedWage M α lam) a)} = M.payment t a

theorem port_lemma7_a_strict_verdict : port_lemma7_a_strict := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): the minimum payment `4/3` for `a₂` is
-- never attained, since curved contracts pay `φ_λ(1) α > 0` at `x = 1`.
/-- **Port of DRT Lemma 7 (sup over λ; attained).** (PORTING #44(b); orchestrator decision 5.)
Under MLRP, if the highest-cost action `a` is implementable, some curved contract (`α ≥ 0`) is a
min-pay contract for `a`. -/
def port_lemma7_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ α lam : ℝ, 0 ≤ α ∧ M.IsMinPay 0 (curvedWage M α lam) a

theorem port_lemma7_b_verdict : port_lemma7_b := by
  sorry

end CurvedContracts
