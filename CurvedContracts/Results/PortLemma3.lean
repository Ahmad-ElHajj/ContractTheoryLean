/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT Lemma 3

Source: DRT Lemma 3 (PORTING #20, group G1; readings A and B).
Blueprint: `blueprint/curved/PortLemma3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma3_a`: true (PORTING).
* `port_lemma3_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Lemma 3 (reading A).** (PORTING #20(A).) DRT's ambiguity set (the principal
knows only `R_a`) and curved contracts of a fixed curvature `λ`: for every limited-liability
contract `t` there are compatible distributions `F` and an affine-curved contract with
`α₀, α₁ ≥ 0` whose payoff under `F` is at least that of `t`. -/
def port_lemma3_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∀ t : O → ℝ, Model.LimitedLiability t →
      ∃ F, S.Compatible F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
        payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)

theorem port_lemma3_a_verdict : port_lemma3_a := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S, as an ambiguous setting with `T = Φ(ln 2)` (`m = 3`, so
-- the compatible `F` is unique): `t = linearWage (1/7)` earns `48/7`, while every affine-curved
-- contract of curvature `ln 2` earns at most `CURat = 1`. The witness does not depend on
-- `m = 3`: with a fourth, unused outcome (e.g. `x = 20`) the refutation is unchanged, since strict
-- convexity of `2^x` still forces the second action's law (auditor C, round 1). So it is not an
-- artifact of `IsAmbiguous`'s `3 ≤ card O`.
/-- **Port of DRT Lemma 3 (reading B).** (PORTING #20(B).) The principal knows `R_a` and
`T_a = Φ_a(λ)` for a fixed curvature `λ`: for every limited-liability contract `t` there are
distributions `F` compatible with `S` and `T` and an affine-curved contract with `α₀, α₁ ≥ 0`
whose payoff under `F` is at least that of `t`. Hypothesis ported: `IsAmbiguous` becomes
`IsAmbiguousAt lam T` (PORTING §1.3). -/
def port_lemma3_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ t : O → ℝ, Model.LimitedLiability t →
      ∃ F, S.CompatibleAt lam T F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
        payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)

theorem port_lemma3_b_verdict : port_lemma3_b := by
  sorry

end CurvedContracts
