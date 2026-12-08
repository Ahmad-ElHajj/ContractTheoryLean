/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Prop 9: stochastic orders (§3)

Source: main.tex §3, Proposition 9 (a)–(c).
Blueprint: `blueprint/curved/PropOrders.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_orders_a`: not flagged (main.tex's claim).
* `prop_orders_b`: not flagged (main.tex's claim).
* `prop_orders_c`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 9(a) (stochastic orders).** If the reward of `i` first-order stochastically
dominates that of `k`, then `Φ_i(λ) ≥ Φ_k(λ)` for all `λ`, and `Φ_i − Φ_k` is non-decreasing,
convex and log-convex in `λ`. (If the two reward laws coincide, `Φ_i − Φ_k ≡ 0`, which counts as
log-convex; Lean's `log 0 = 0` agrees.) -/
def prop_orders_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i k : A,
    RewardDominates M i k →
      (∀ lam, expTransfer M lam k ≤ expTransfer M lam i) ∧
      Monotone (fun l => expTransfer M l i - expTransfer M l k) ∧
      ConvexOn ℝ Set.univ (fun l => expTransfer M l i - expTransfer M l k) ∧
      ConvexOn ℝ Set.univ (fun l => Real.log (expTransfer M l i - expTransfer M l k))

theorem prop_orders_a_verdict : prop_orders_a := by
  sorry

/-- **main.tex Prop 9(b)** (weak setting: A2, A3, no A1; orchestrator decision). If the reward of
`i` is a mean-preserving spread of that of `k`, then `Φ_i(λ) ≥ Φ_k(λ)` for `λ ≥ 0`,
`Φ_i(λ) ≤ Φ_k(λ)` for `λ ≤ 0`, with equality at `λ = 0`.

Under A1 the claim would be vacuous: a mean-preserving spread has the same mean, and A1 makes
expected rewards injective, so only `i = k` would satisfy the hypothesis. -/
def prop_orders_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    IsMeanPreservingSpread M i k →
      (∀ lam, 0 ≤ lam → expTransfer M lam k ≤ expTransfer M lam i) ∧
      (∀ lam, lam ≤ 0 → expTransfer M lam i ≤ expTransfer M lam k) ∧
      expTransfer M 0 i = expTransfer M 0 k

theorem prop_orders_b_verdict : prop_orders_b := by
  sorry

/-- **main.tex Prop 9(c) (separation)** (weak setting: A2, A3, no A1; orchestrator decision, audit
round 1). If the reward distributions of `i` and `k` differ, `Φ_i(λ) = Φ_k(λ)` for at most `m − 2`
values of `λ`, counted with multiplicity; more precisely, at most the number of sign changes of
`s ↦ S_i(s) − S_k(s)`.

"Counted with multiplicity" is the sum, over any finite set of curvatures, of the orders of
vanishing (`analyticOrderAt`, in `ℕ∞`) of `Φ_i − Φ_k`; the refinement is read with multiplicity
too (main.tex's "the number of such `λ`" refers to the same count). `m − 2` is written as
`sum + 2 ≤ m` to avoid truncated subtraction.

Stated under `IsWeakSetting`, the sixth weak-setting exception: A1 makes expected rewards
distinct, which would exclude the pairs with equal means (`Φ_i(0) = Φ_k(0)`), exactly the case
main.tex highlights after Prop 9 ("a linear contract cannot tell apart two actions with equal
means"). -/
def prop_orders_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    RewardLawsDiffer M i k →
      (∀ Z : Finset ℝ,
        ∑ lam ∈ Z, analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) lam + 2 ≤
          (Fintype.card O : ℕ∞)) ∧
      ∀ Z : Finset ℝ,
        ∑ lam ∈ Z, analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) lam ≤
          signChanges (fun s => survival M i s - survival M k s)

theorem prop_orders_c_verdict : prop_orders_c := by
  sorry

end CurvedContracts
