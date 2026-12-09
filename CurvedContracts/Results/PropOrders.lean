/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Results.ThmFinite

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

namespace PropOrders

variable {A O : Type*} [Fintype O] (M : Model A O)

/-- `E_a[∫_0^{x} (s + t)² e^{λs} ds] = t² Φ_a^{(0)} + 2t Φ_a^{(1)} + Φ_a^{(2)}`. -/
theorem payment_integral_sq_add (lam t : ℝ) (a : A) :
    M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, (s + t) ^ 2 * Real.exp (lam * s)) a =
      transferDeriv M 0 lam a * (t * t) + 2 * transferDeriv M 1 lam a * t +
        transferDeriv M 2 lam a := by
  have hj : ∀ j, ∫ s in (0 : ℝ)..M.reward j, (s + t) ^ 2 * Real.exp (lam * s) =
      (t * t) * (∫ s in (0 : ℝ)..M.reward j, s ^ 0 * Real.exp (lam * s)) +
      (2 * t) * (∫ s in (0 : ℝ)..M.reward j, s ^ 1 * Real.exp (lam * s)) +
      ∫ s in (0 : ℝ)..M.reward j, s ^ 2 * Real.exp (lam * s) := by
    intro j
    have hi : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ => s ^ k * Real.exp (lam * s))
        MeasureTheory.volume 0 (M.reward j) := fun k =>
      (by fun_prop : Continuous fun s : ℝ => s ^ k * Real.exp (lam * s)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi 0).const_mul _) ((hi 1).const_mul _),
      ← intervalIntegral.integral_add (((hi 0).const_mul _).add ((hi 1).const_mul _)) (hi 2)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  simp only [hj, transferDeriv, Model.payment, expectedUtility]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {M}

/-- **Cauchy–Schwarz for the difference** under first-order dominance:
`(D')² ≤ D D''` for `D = Φ_i − Φ_k`. -/
theorem transferDeriv_sub_sq_le (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (hd : RewardDominates M i k) (lam : ℝ) :
    (transferDeriv M 1 lam i - transferDeriv M 1 lam k) ^ 2 ≤
      (transferDeriv M 0 lam i - transferDeriv M 0 lam k) *
        (transferDeriv M 2 lam i - transferDeriv M 2 lam k) := by
  refine sq_le_mul_of_quadratic_nonneg fun t => ?_
  have h := payment_integral_mono_of_rewardDominates hr hd
    (h := fun s => (s + t) ^ 2 * Real.exp (lam * s)) (by fun_prop)
    (fun s _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  rw [payment_integral_sq_add, payment_integral_sq_add] at h
  linarith

end PropOrders

theorem prop_orders_a_verdict : prop_orders_a := by
  intro A O _ _ M hM i k hd
  have hr := hM.1
  set D : ℝ → ℝ := fun l => expTransfer M l i - expTransfer M l k with hD
  have hD0 : ∀ x, HasDerivAt D (transferDeriv M 1 x i - transferDeriv M 1 x k) x :=
    fun x => (hasDerivAt_expTransfer M x i).sub (hasDerivAt_expTransfer M x k)
  have hD1 : ∀ x, HasDerivAt (fun l => transferDeriv M 1 l i - transferDeriv M 1 l k)
      (transferDeriv M 2 x i - transferDeriv M 2 x k) x :=
    fun x => (hasDerivAt_transferDeriv M 1 x i).sub (hasDerivAt_transferDeriv M 1 x k)
  have hderiv : deriv D = fun x => transferDeriv M 1 x i - transferDeriv M 1 x k :=
    funext fun x => (hD0 x).deriv
  have hdiff : Differentiable ℝ D := fun x => (hD0 x).differentiableAt
  refine ⟨expTransfer_le_of_rewardDominates hd, ?_, ?_, ?_⟩
  · refine monotone_of_deriv_nonneg hdiff fun x => ?_
    rw [hderiv]
    exact sub_nonneg.2 (transferDeriv_le_of_rewardDominates hr hd 1 x)
  · refine Monotone.convexOn_univ_of_deriv hdiff ?_
    rw [hderiv]
    refine monotone_of_deriv_nonneg (fun x => (hD1 x).differentiableAt) fun x => ?_
    rw [(hD1 x).deriv]
    exact sub_nonneg.2 (transferDeriv_le_of_rewardDominates hr hd 2 x)
  · by_cases hne : RewardLawsDiffer M i k
    · refine (convexOn_log_of_sq_deriv_le hD0 hD1
        (fun x => sub_pos.2 (expTransfer_lt_of_rewardDominates hd hne x)) fun x => ?_).1
      have h := PropOrders.transferDeriv_sub_sq_le hr hd x
      rwa [transferDeriv_zero, transferDeriv_zero] at h
    · have hki : RewardDominates M k i := fun s => by
        by_contra h
        exact hne ⟨s, fun h' => h (le_of_eq h')⟩
      have h0 : (fun l => Real.log (expTransfer M l i - expTransfer M l k)) = fun _ => 0 := by
        funext l
        rw [le_antisymm (expTransfer_le_of_rewardDominates hki l)
          (expTransfer_le_of_rewardDominates hd l), sub_self, Real.log_zero]
      rw [h0]
      exact convexOn_const 0 convex_univ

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
  intro A O _ _ M _ i k h
  have hpos : ∀ lam, 0 ≤ lam → expTransfer M lam k ≤ expTransfer M lam i := fun lam hl =>
    h (curvedTransform lam) (convexOn_curvedTransform hl)
  have hneg : ∀ lam, lam ≤ 0 → expTransfer M lam i ≤ expTransfer M lam k := by
    intro lam hl
    have h1 := h (fun y => -curvedTransform lam y) (concaveOn_curvedTransform hl).neg
    have hn : ∀ b, M.payment (fun j => -curvedTransform lam (M.reward j)) b =
        -expTransfer M lam b := fun b => by
      simp [expTransfer, Model.payment, expectedUtility, Finset.sum_neg_distrib]
    rw [hn, hn] at h1
    exact neg_le_neg_iff.1 h1
  exact ⟨hpos, hneg, le_antisymm (hneg 0 le_rfl) (hpos 0 le_rfl)⟩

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
  intro A O _ _ M _ i k hdiff
  classical
  set c : A → ℝ := fun b => (if b = i then 1 else 0) - (if b = k then 1 else 0) with hcdef
  have hΦ : ∀ lam, ∑ b, c b * expTransfer M lam b = expTransfer M lam i - expTransfer M lam k := by
    intro lam
    simp [c, sub_mul, Finset.sum_sub_distrib]
  have hS : ∀ s, ∑ b, c b * survival M b s = survival M i s - survival M k s := by
    intro s
    simp [c, sub_mul, Finset.sum_sub_distrib]
  have hc : ∑ b, c b = 0 := by simp [c, Finset.sum_sub_distrib]
  obtain ⟨K, hK, hKm, hKs⟩ := ThmFinite.comb_zerosLE hc (by
    obtain ⟨s, hs⟩ := hdiff
    exact ⟨s, by rw [hS]; exact sub_ne_zero.2 hs⟩)
  have hK' : ThmFinite.ZerosLE (fun l => expTransfer M l i - expTransfer M l k) K := by
    convert hK using 1
    funext l
    exact (hΦ l).symm
  have han : ∀ z, AnalyticAt ℝ (fun l => expTransfer M l i - expTransfer M l k) z := fun z =>
    (analyticAt_expTransfer M i z).sub (analyticAt_expTransfer M k z)
  have hsum := hK'.sum_analyticOrderAt_le han
  refine ⟨fun Z => ?_, fun Z => ?_⟩
  · calc _ ≤ (K : ℕ∞) + 2 := by gcongr; exact hsum Z
      _ ≤ _ := by exact_mod_cast hKm
  · refine (hsum Z).trans ?_
    convert hKs using 2
    funext s
    exact (hS s).symm

end CurvedContracts
