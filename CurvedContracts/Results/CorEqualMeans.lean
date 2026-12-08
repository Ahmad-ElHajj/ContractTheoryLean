/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Cor 21: equal means (§5)

Source: main.tex §5, Corollary 21 and its parenthesis; with the companion
`cor_equal_means_nontrivial` (fix pass 2, not in main.tex).
Blueprint: `blueprint/curved/CorEqualMeans.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_equal_means`: **suspect**, the mean-preserving-spread conjuncts only: probably false (see the
  `-- SUSPECT` comment).
* `cor_equal_means_nontrivial`: true (companion/variant table; auditors' analysis).
* `cor_equal_means_empty`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- SUSPECT (the mean-preserving-spread conjuncts only): false when `i` and `k` have the same
-- reward distribution (a trivial spread, allowed by the convex order): then `Φ_i ≡ Φ_k`, so
-- `Φ_k < Φ_i` holds for no `λ`. True for a non-trivial spread.
/-- **main.tex Cor 21 (equal means)** (weak setting: A2, A3, no A1; user decision). Let `R_i = R_k`
and `c_i > c_k`. Then `i` is not implementable by any linear contract. The constraint "`i` against
`k`" is satisfiable exactly at the curvatures with `Φ_i(λ) > Φ_k(λ)`. Since
`Φ_i(λ) − Φ_k(λ) = (λ/2)(μ_{i,2} − μ_{k,2}) + O(λ²)`, this holds for small `λ > 0` if `i` has the
larger variance and for small `λ < 0` if it has the smaller one; it holds for all `λ > 0` if `i`
is a mean-preserving spread of `k`, and for all `λ < 0` if `k` is a mean-preserving spread of
`i`.

Note: `IsMeanPreservingSpread` is the convex order, which is reflexive, so it includes the trivial
spread (identical reward laws). For a trivial spread `Φ_i ≡ Φ_k`, so the two strict
spread conjuncts fail; this is expected to be refuted (see the SUSPECT comment, auditors B, D
and E, round 1). A companion claim restricted to non-trivial spreads (adding
`RewardLawsDiffer M i k`, resp. `RewardLawsDiffer M k i`) is a candidate for the user. -/
def cor_equal_means : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    expReward M i = expReward M k → M.cost k < M.cost i →
      0 ∉ curvatureSet M i ∧
      (∀ lam : ℝ, (∃ α : ℝ, 0 ≤ α ∧
          α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i) ↔
        expTransfer M lam k < expTransfer M lam i) ∧
      (fun lam => expTransfer M lam i - expTransfer M lam k -
          lam / 2 * (moment M 2 i - moment M 2 k)) =O[𝓝 0] (fun lam => lam ^ 2) ∧
      (variance M k < variance M i →
        ∀ᶠ lam in 𝓝[>] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (variance M i < variance M k →
        ∀ᶠ lam in 𝓝[<] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M i k → ∀ lam : ℝ, 0 < lam →
        expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M k i → ∀ lam : ℝ, lam < 0 →
        expTransfer M lam k < expTransfer M lam i)

theorem cor_equal_means_verdict : cor_equal_means := by
  sorry

/-- **Companion (repaired variant) of `cor_equal_means`; not in main.tex.** As `cor_equal_means`
(weak setting kept), with `RewardLawsDiffer M i k` added to the first spread conjunct and
`RewardLawsDiffer M k i` to the second: the spread must be non-trivial. It excludes the
counterexample of auditors B, D and E (round 1): two actions with identical reward laws, a
trivial spread under the (reflexive) convex order, where `Φ_i ≡ Φ_k`. -/
def cor_equal_means_nontrivial : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    expReward M i = expReward M k → M.cost k < M.cost i →
      0 ∉ curvatureSet M i ∧
      (∀ lam : ℝ, (∃ α : ℝ, 0 ≤ α ∧
          α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i) ↔
        expTransfer M lam k < expTransfer M lam i) ∧
      (fun lam => expTransfer M lam i - expTransfer M lam k -
          lam / 2 * (moment M 2 i - moment M 2 k)) =O[𝓝 0] (fun lam => lam ^ 2) ∧
      (variance M k < variance M i →
        ∀ᶠ lam in 𝓝[>] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (variance M i < variance M k →
        ∀ᶠ lam in 𝓝[<] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M i k → RewardLawsDiffer M i k → ∀ lam : ℝ, 0 < lam →
        expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M k i → RewardLawsDiffer M k i → ∀ lam : ℝ, lam < 0 →
        expTransfer M lam k < expTransfer M lam i)

theorem cor_equal_means_nontrivial_verdict : cor_equal_means_nontrivial := by
  sorry

/-- **main.tex Cor 21, parenthesis** (weak setting; user decision). "If the variances are also
equal the set can be empty: `Φ_i − Φ_k` may have a double zero at `0` and be negative elsewhere."
-/
def cor_equal_means_empty : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsWeakSetting M ∧ ∃ i k : Fin n,
    expReward M i = expReward M k ∧ variance M i = variance M k ∧ M.cost k < M.cost i ∧
      analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) 0 = 2 ∧
      (∀ lam : ℝ, lam ≠ 0 → expTransfer M lam i < expTransfer M lam k) ∧
      ∀ lam : ℝ, ¬ ∃ α : ℝ, 0 ≤ α ∧
        α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i

theorem cor_equal_means_empty_verdict : cor_equal_means_empty := by
  sorry

end CurvedContracts
