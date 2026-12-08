/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims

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

namespace CorEqualMeans

/-! ### Helpers for the refutation of `cor_equal_means`

Ported from auditor B (`blueprint/curved/audit/lean/B_Refute1.lean`). -/

/-- Two actions with the same (point-mass, reward-`0`) law and costs `0 < 1`. -/
noncomputable def twinModel : Model (Fin 2) Unit where
  law _ := StdSimplex.single ()
  cost := ![0, 1]
  cost_nonneg i := by fin_cases i <;> simp
  reward _ := 0

theorem twin_payment (a : Fin 2) (t : Unit → ℝ) : twinModel.payment t a = t () :=
  payment_eq_of_law_eq_single rfl t

theorem twin_expReward (a : Fin 2) : expReward twinModel a = 0 := twin_payment a _

theorem twin_weak : IsWeakSetting twinModel := by
  refine ⟨fun _ => le_rfl, ⟨0, fun a' => ?_, fun y hy => ?_⟩, ⟨0, rfl⟩⟩
  · rw [twin_expReward, twin_expReward]
    fin_cases a' <;> simp [twinModel]
  · have := hy 0
    rw [twin_expReward, twin_expReward] at this
    by_contra hne
    have hy1 : y = 1 := by fin_cases y <;> simp_all
    subst hy1
    simp [twinModel] at this
    linarith

end CorEqualMeans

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

theorem cor_equal_means_verdict : ¬ cor_equal_means := by
  -- Witness (auditor B): two actions with identical laws (reward `0` surely) and costs `0 < 1`,
  -- `i = 1`, `k = 0`. The trivial spread `IsMeanPreservingSpread M 1 0` holds, but
  -- `Φ_1 ≡ Φ_0`, so the sixth conjunct fails at `λ = 1`.
  intro h
  have h1 := h CorEqualMeans.twinModel CorEqualMeans.twin_weak 1 0
    (by rw [CorEqualMeans.twin_expReward, CorEqualMeans.twin_expReward])
    (by simp [CorEqualMeans.twinModel])
  have hmps : IsMeanPreservingSpread CorEqualMeans.twinModel 1 0 := fun f _ => by
    simp [CorEqualMeans.twin_payment]
  have h2 := h1.2.2.2.2.2.1 hmps 1 one_pos
  simp [expTransfer, CorEqualMeans.twin_payment] at h2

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
