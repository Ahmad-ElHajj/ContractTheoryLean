/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Cor 25: linear contracts are generically not locally optimal (§6)

Source: main.tex §6, Corollary 25; with the companion `cor_local_near_zero` (fix pass 2, not in
main.tex).
Blueprint: `blueprint/curved/CorLocal.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_local`: **suspect**, the `R_k = 0` part only: probably false (see the `-- SUSPECT` comment).
* `cor_local_near_zero`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- SUSPECT (the `R_k = 0` part only): "`P_i = c_i − c_k` for every `λ`" fails away from `λ = 0`,
-- where another constraint can bind. Counterexample: `x = (0, 1, 2)`; `k = δ_0` (cost 0),
-- `k' = 0.8 δ_0 + 0.2 δ_2` (cost 0.3), `i = δ_1` (cost 0.5); A1–A3 hold, the optimal linear
-- contract `α = 0.5` implements `i` with the unique binding constraint against `k`, but for
-- `λ ∈ (log 2, log 4)`, `i ∈ Λ_i` and the constraint against `k'` gives
-- `P_i(λ) = 0.2/(1 − 0.2(e^λ + 1)) > 0.5` (e.g. `P_i(log 3) = 1`).
/-- **main.tex Cor 25 (linear contracts are generically not locally optimal).** Let the optimal
linear contract implement `i` with a unique binding constraint against `k`. If `R_k > 0`: when
`μ_{i,2}/R_i > μ_{k,2}/R_k` a slightly convex contract is strictly better (every small enough
`λ > 0` has `CURat M λ > LIN`); when `μ_{i,2}/R_i < μ_{k,2}/R_k` a slightly concave one is; and
`λ = 0` can be locally optimal only if `μ_{i,2}/R_i = μ_{k,2}/R_k`. If instead `R_k = 0`, then
`ρ_{ki} ≡ 0` and `P_i = c_i − c_k` for every `λ` (read: every `λ ∈ Λ_i`, where `P_i` is defined),
so curvature is irrelevant. -/
def cor_local : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, (∃ α : ℝ, 0 ≤ α ∧ Implements M (linearWage M α) i ∧
        payoff M (linearWage M α) = ALG M) →
      UniqueBindingConstraint M 0 i k →
      (0 < expReward M k →
        (moment M 2 k / expReward M k < moment M 2 i / expReward M i →
          ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam) ∧
        (moment M 2 i / expReward M i < moment M 2 k / expReward M k →
          ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam) ∧
        ((∀ᶠ lam in 𝓝 0, CURat M lam ≤ CURat M 0) →
          moment M 2 i / expReward M i = moment M 2 k / expReward M k)) ∧
      (expReward M k = 0 →
        (∀ lam : ℝ, transferRatio M lam k i = 0) ∧
          ∀ lam ∈ curvatureSet M i, minCurvedPayment M lam i = M.cost i - M.cost k)

theorem cor_local_verdict : cor_local := by
  sorry

/-- **Companion (repaired variant) of `cor_local`; not in main.tex.** As `cor_local`, with the
`R_k = 0` part made local: `λ ∈ Λ_i` and `P_i(λ) = c_i − c_k` for every `λ` in some
neighbourhood `|λ| < δ` of `0` (the unique binding constraint persists near `0`). The `R_k > 0`
first-order part and `ρ_{ki} ≡ 0` are kept as in the original. It excludes the counterexample of
auditors B, D and E (round 1, F6/F7): `x = (0, 1, 2)`, `k = δ_0` (cost 0),
`k' = 0.8 δ_0 + 0.2 δ_2` (cost 0.3), `i = δ_1` (cost 0.5), where `P_i(log 3) = 1 ≠ 1/2`: away from
`0` another constraint binds. -/
def cor_local_near_zero : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, (∃ α : ℝ, 0 ≤ α ∧ Implements M (linearWage M α) i ∧
        payoff M (linearWage M α) = ALG M) →
      UniqueBindingConstraint M 0 i k →
      (0 < expReward M k →
        (moment M 2 k / expReward M k < moment M 2 i / expReward M i →
          ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam) ∧
        (moment M 2 i / expReward M i < moment M 2 k / expReward M k →
          ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam) ∧
        ((∀ᶠ lam in 𝓝 0, CURat M lam ≤ CURat M 0) →
          moment M 2 i / expReward M i = moment M 2 k / expReward M k)) ∧
      (expReward M k = 0 →
        (∀ lam : ℝ, transferRatio M lam k i = 0) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, |lam| < δ →
            lam ∈ curvatureSet M i ∧ minCurvedPayment M lam i = M.cost i - M.cost k)

theorem cor_local_near_zero_verdict : cor_local_near_zero := by
  sorry

end CurvedContracts
