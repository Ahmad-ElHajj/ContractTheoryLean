/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Reduction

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

/-! ### Helpers for the proof of `cor_equal_means_nontrivial` -/

section Helpers

variable {A O : Type*} [Fintype O] (M : Model A O)

/-- The hinge `y ↦ (y − s)⁺` is convex. -/
theorem convexOn_hinge (s : ℝ) : ConvexOn ℝ Set.univ (fun y : ℝ => max (y - s) 0) :=
  ((convexOn_id convex_univ).sub (concaveOn_const s convex_univ)).sup
    (convexOn_const 0 convex_univ)

/-- `∫_0^y (y − s) e^{λs} ds = ∫_0^B (y − s)⁺ e^{λs} ds` for `0 ≤ y ≤ B`. -/
theorem integral_hinge (lam : ℝ) {y B : ℝ} (hy : 0 ≤ y) (hyB : y ≤ B) :
    ∫ s in (0 : ℝ)..y, (y - s) * Real.exp (lam * s) =
      ∫ s in (0 : ℝ)..B, max (y - s) 0 * Real.exp (lam * s) := by
  have hc : Continuous fun s : ℝ => max (y - s) 0 * Real.exp (lam * s) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y) (hc.intervalIntegrable 0 y)
    (hc.intervalIntegrable y B)]
  have h1 : ∫ s in y..B, max (y - s) 0 * Real.exp (lam * s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    intro s hs
    rw [Set.uIcc_of_le hyB] at hs
    simp [max_eq_right (by linarith [hs.1] : y - s ≤ 0)]
  rw [h1, add_zero]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hy] at hs
  simp only [max_eq_left (by linarith [hs.2] : 0 ≤ y - s)]

/-- **O6** (strict convex order): if the reward of `i` is a mean-preserving spread of that of `k`
and the two reward laws differ, then `Φ_i(λ) − Φ_k(λ) = λ I(λ)` with `I(λ) > 0`, where
`I(λ) = ∫_0^B e^{λs} Ψ(s) ds` and `Ψ(s) = E_i (x − s)⁺ − E_k (x − s)⁺`. -/
theorem exists_expTransfer_sub_eq_mul (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (hR : expReward M i = expReward M k) (h : IsMeanPreservingSpread M i k)
    (hne : RewardLawsDiffer M i k) (lam : ℝ) :
    ∃ I > 0, expTransfer M lam i - expTransfer M lam k = lam * I := by
  set q : O → ℝ := fun j => (M.law i).weights j - (M.law k).weights j with hq
  set x := M.reward with hx
  set Ψ : ℝ → ℝ := fun s => ∑ j, q j * max (x j - s) 0 with hΨ
  set B : ℝ := ∑ j, x j + 1 with hB
  have hxB : ∀ j, x j ≤ B := fun j => by
    have := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ j)
    linarith
  have hB0 : 0 < B := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hr j)
    linarith
  have hqsum : ∑ j, q j = 0 := by
    simp only [q, Finset.sum_sub_distrib, StdSimplex.total_of_fintype, sub_self]
  have hqx : ∑ j, q j * x j = 0 := by
    have : expReward M i - expReward M k = ∑ j, q j * x j := by
      simp only [expReward, Model.payment, expectedUtility, q, sub_mul, Finset.sum_sub_distrib, x]
    rw [← this, hR, sub_self]
  -- `Ψ ≥ 0` (convex order, hinge test functions)
  have hΨpay : ∀ s, Ψ s = M.payment (fun j => max (x j - s) 0) i -
      M.payment (fun j => max (x j - s) 0) k := by
    intro s
    simp only [Ψ, q, Model.payment, expectedUtility, sub_mul, Finset.sum_sub_distrib]
  have hΨ0 : ∀ s, 0 ≤ Ψ s := fun s => by
    rw [hΨpay]
    exact sub_nonneg.2 (h _ (convexOn_hinge s))
  have hΨcont : Continuous Ψ := by
    simp only [Ψ]
    fun_prop
  -- `Ψ` vanishes outside `(0, B)`
  have hΨneg : ∀ s, s ≤ 0 → Ψ s = 0 := by
    intro s hs
    have : Ψ s = ∑ j, q j * (x j - s) := Finset.sum_congr rfl fun j _ => by
      rw [max_eq_left (by linarith [hr j] : 0 ≤ x j - s)]
    rw [this]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqx, hqsum, zero_mul, sub_zero]
  have hΨbig : ∀ s, B ≤ s → Ψ s = 0 := by
    intro s hs
    exact Finset.sum_eq_zero fun j _ => by rw [max_eq_right (by linarith [hxB j]), mul_zero]
  -- **O6a**: `Ψ` is positive somewhere, since the reward laws differ
  have hpos : ∃ s₀, 0 < Ψ s₀ := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ s, Ψ s = 0 := fun s => le_antisymm (hcon s) (hΨ0 s)
    obtain ⟨s, hs⟩ := hne
    apply hs
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, s < x j → s + t ≤ x j := by
      rw [eventually_all]
      intro j
      by_cases hj : s < x j
      · have : ∀ᶠ t in 𝓝 (0 : ℝ), t < x j - s := eventually_lt_nhds (sub_pos.2 hj)
        exact (eventually_nhdsWithin_of_eventually_nhds this).mono fun t ht _ => by linarith
      · exact Eventually.of_forall fun _ h' => absurd h' hj
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht0' : 0 < t := ht0
    have hj : ∀ j, max (x j - s) 0 - max (x j - (s + t)) 0 = t * (if s < x j then 1 else 0) := by
      intro j
      split_ifs with hsj
      · rw [max_eq_left (by linarith), max_eq_left (by linarith [ht j hsj])]
        ring
      · rw [max_eq_right (by linarith [not_lt.1 hsj]),
          max_eq_right (by linarith [not_lt.1 hsj])]
        ring
    have hkey : Ψ s - Ψ (s + t) = t * (survival M i s - survival M k s) := by
      calc Ψ s - Ψ (s + t) = ∑ j, q j * (max (x j - s) 0 - max (x j - (s + t)) 0) := by
            simp only [Ψ, ← Finset.sum_sub_distrib, mul_sub]
        _ = ∑ j, t * (if s < x j then q j else 0) :=
            Finset.sum_congr rfl fun j _ => by rw [hj j]; split_ifs <;> ring
        _ = t * (survival M i s - survival M k s) := by
            rw [← Finset.mul_sum, ← Finset.sum_filter]
            simp only [survival, q, Finset.sum_sub_distrib, x]
    rw [hz, hz, sub_zero] at hkey
    have := (mul_eq_zero.1 hkey.symm).resolve_left ht0'.ne'
    linarith
  obtain ⟨s₀, hs₀⟩ := hpos
  have hs₀0 : 0 < s₀ := by
    by_contra hc
    rw [hΨneg s₀ (not_lt.1 hc)] at hs₀
    exact lt_irrefl _ hs₀
  have hs₀B : s₀ < B := by
    by_contra hc
    rw [hΨbig s₀ (not_lt.1 hc)] at hs₀
    exact lt_irrefl _ hs₀
  refine ⟨∫ s in (0 : ℝ)..B, Ψ s * Real.exp (lam * s), ?_, ?_⟩
  · have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0 : ℝ)) (g := fun s => Ψ s * Real.exp (lam * s)) hB0 continuousOn_const
      (by fun_prop : Continuous fun s => Ψ s * Real.exp (lam * s)).continuousOn
      (fun s _ => mul_nonneg (hΨ0 s) (Real.exp_pos _).le)
      ⟨s₀, ⟨hs₀0.le, hs₀B.le⟩, mul_pos hs₀ (Real.exp_pos _)⟩
    simpa using this
  · have e1 : ∫ s in (0 : ℝ)..B, Ψ s * Real.exp (lam * s) =
        ∑ j, q j * ∫ s in (0 : ℝ)..B, max (x j - s) 0 * Real.exp (lam * s) := by
      simp only [Ψ, Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum fun j _ => (by fun_prop : Continuous fun s =>
        q j * max (x j - s) 0 * Real.exp (lam * s)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by ring
    have e2 : expTransfer M lam i - expTransfer M lam k =
        ∑ j, q j * (curvedTransform lam (x j) - x j) := by
      have : ∑ j, q j * (curvedTransform lam (x j) - x j) =
          ∑ j, q j * curvedTransform lam (x j) - ∑ j, q j * x j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hqx, sub_zero, expTransfer_eq_sum, expTransfer_eq_sum]
      simp only [q, sub_mul, Finset.sum_sub_distrib, x]
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [curvedTransform_sub_self_eq, integral_hinge lam (hr j) (hxB j)]
    ring

end Helpers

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
  intro A O _ _ M hM i k hR hc
  have hr := hM.1
  set q : O → ℝ := fun j => (M.law i).weights j - (M.law k).weights j with hq
  have hqx : ∑ j, q j * M.reward j = 0 := by
    have : expReward M i - expReward M k = ∑ j, q j * M.reward j := by
      simp only [expReward, Model.payment, expectedUtility, q, sub_mul, Finset.sum_sub_distrib]
    rw [← this, hR, sub_self]
  -- `D = Φ_i − Φ_k`, with `D(0) = 0` and `D'(0) = (μ_{i,2} − μ_{k,2})/2`
  have hD : HasDerivAt (fun l => expTransfer M l i - expTransfer M l k)
      (moment M 2 i / 2 - moment M 2 k / 2) 0 :=
    (hasDerivAt_expTransfer_zero M i).sub (hasDerivAt_expTransfer_zero M k)
  have hD0 : expTransfer M 0 i - expTransfer M 0 k = 0 := by
    rw [expTransfer_zero, expTransfer_zero, hR, sub_self]
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hD
  simp only [zero_add, hD0, sub_zero, smul_eq_mul] at hslope
  have hvar : variance M i - variance M k = moment M 2 i - moment M 2 k := by
    simp only [variance, hR]
    ring
  refine ⟨?_, fun lam => ?_, ?_, fun hv => ?_, fun hv => ?_, fun hmps hne lam hl => ?_,
    fun hmps hne lam hl => ?_⟩
  · -- `0 ∉ Λ_i`
    rintro ⟨α, -, hbr⟩
    have := (bestResponse_curvedWage_iff M 0).1 hbr k
    rw [expTransfer_zero, expTransfer_zero, hR] at this
    linarith
  · -- the constraint against `k` is satisfiable iff `Φ_k < Φ_i`
    constructor
    · rintro ⟨α, hα, hcon⟩
      by_contra hle
      push Not at hle
      have := mul_le_mul_of_nonneg_left hle hα
      linarith
    · intro hlt
      refine ⟨(M.cost i - M.cost k) / (expTransfer M lam i - expTransfer M lam k),
        div_nonneg (by linarith) (by linarith), ?_⟩
      have hne : expTransfer M lam i - expTransfer M lam k ≠ 0 := by linarith
      have : (M.cost i - M.cost k) / (expTransfer M lam i - expTransfer M lam k) *
          (expTransfer M lam i - expTransfer M lam k) = M.cost i - M.cost k :=
        div_mul_cancel₀ _ hne
      nlinarith
  · -- the second-order expansion at `0`
    have e : ∀ l : ℝ, expTransfer M l i - expTransfer M l k - l / 2 * (moment M 2 i - moment M 2 k)
        = ∑ j, q j * (curvedTransform l (M.reward j) - M.reward j - l / 2 * M.reward j ^ 2) := by
      intro l
      have h1 : ∑ j, q j * (curvedTransform l (M.reward j) - M.reward j - l / 2 * M.reward j ^ 2)
          = ∑ j, q j * curvedTransform l (M.reward j) - ∑ j, q j * M.reward j -
            l / 2 * ∑ j, q j * M.reward j ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hqx, sub_zero, expTransfer_eq_sum, expTransfer_eq_sum]
      simp only [moment, Model.payment, expectedUtility, q, sub_mul, Finset.sum_sub_distrib]
    have hsum := Asymptotics.IsBigO.sum (s := Finset.univ) (l := 𝓝 (0 : ℝ))
      (g := fun l : ℝ => l ^ 2)
      (A := fun j (l : ℝ) => q j * (curvedTransform l (M.reward j) - M.reward j -
        l / 2 * M.reward j ^ 2))
      fun j _ => (curvedTransform_sub_taylor_isBigO (M.reward j)).const_mul_left (q j)
    refine hsum.congr_left fun l => ?_
    rw [Finset.sum_apply, e l]
  · -- `Var_k < Var_i`: positive for small `λ > 0`
    have hpos : 0 < moment M 2 i / 2 - moment M 2 k / 2 := by linarith
    have h1 := (hslope.mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ)
      fun t ht => Set.mem_compl_singleton_iff.2 (ne_of_gt ht))).eventually
      (lt_mem_nhds hpos)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have : 0 < t * (t⁻¹ * (expTransfer M t i - expTransfer M t k)) := mul_pos ht0' ht
    rw [← mul_assoc, mul_inv_cancel₀ ht0'.ne', one_mul] at this
    linarith
  · -- `Var_i < Var_k`: positive for small `λ < 0`
    have hneg : moment M 2 i / 2 - moment M 2 k / 2 < 0 := by linarith
    have h1 := (hslope.mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Iio 0) (t := {0}ᶜ)
      fun t ht => Set.mem_compl_singleton_iff.2 (ne_of_lt ht))).eventually
      (gt_mem_nhds hneg)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t < (0 : ℝ) := ht0
    have : 0 < t * (t⁻¹ * (expTransfer M t i - expTransfer M t k)) := mul_pos_of_neg_of_neg ht0' ht
    rw [← mul_assoc, mul_inv_cancel₀ ht0'.ne, one_mul] at this
    linarith
  · -- non-trivial spread of `k` by `i`, `λ > 0`
    obtain ⟨I, hI, hEq⟩ := CorEqualMeans.exists_expTransfer_sub_eq_mul M hr hR hmps hne lam
    have := mul_pos hl hI
    linarith
  · -- non-trivial spread of `i` by `k`, `λ < 0`
    obtain ⟨I, hI, hEq⟩ := CorEqualMeans.exists_expTransfer_sub_eq_mul M hr hR.symm hmps hne lam
    have := mul_neg_of_neg_of_pos hl hI
    linarith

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

namespace CorEqualMeans

/-! ### The witness for `cor_equal_means_empty`

Rewards `x = (0, 1, 2, 3)`; action `0` (`k`): law `(1/10, 2/5, 1/10, 2/5)`, cost `0`; action `1`
(`i`): law `(1/5, 1/10, 2/5, 3/10)`, cost `1`. Equal means `9/5`, equal second moments `22/5`, and
`F_1 − F_0 = (1/10)(1, −3, 3, −1)`, so `Φ_1 − Φ_0 = −(1/10) λ² φ_λ(1)³` (D_round1). -/

/-- The law of action `0`. -/
noncomputable def emptyLaw0 : StdSimplex ℝ (Fin 4) :=
  simplexOfFun ![1/10, 2/5, 1/10, 2/5] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)

/-- The law of action `1`. -/
noncomputable def emptyLaw1 : StdSimplex ℝ (Fin 4) :=
  simplexOfFun ![1/5, 1/10, 2/5, 3/10] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)

/-- The witness model. -/
noncomputable def emptyModel : Model (Fin 2) (Fin 4) where
  law := ![emptyLaw0, emptyLaw1]
  cost := ![0, 1]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 1, 2, 3]

theorem payment_emptyModel (t : Fin 4 → ℝ) :
    emptyModel.payment t 0 = 1/10 * t 0 + 2/5 * t 1 + 1/10 * t 2 + 2/5 * t 3 ∧
      emptyModel.payment t 1 = 1/5 * t 0 + 1/10 * t 1 + 2/5 * t 2 + 3/10 * t 3 := by
  constructor
  · rw [Model.payment, show emptyModel.law 0 = emptyLaw0 from rfl, emptyLaw0,
      expectedUtility_simplexOfFun, Fin.sum_univ_four]
    norm_num
  · rw [Model.payment, show emptyModel.law 1 = emptyLaw1 from rfl, emptyLaw1,
      expectedUtility_simplexOfFun, Fin.sum_univ_four]
    norm_num

/-- `e^λ − 1 = λ φ_λ(1)` (every `λ`). -/
theorem exp_sub_one_eq_mul (lam : ℝ) : Real.exp lam - 1 = lam * curvedTransform lam 1 := by
  rcases eq_or_ne lam 0 with rfl | h
  · simp
  · rw [curvedTransform_of_ne h, mul_one, mul_div_cancel₀ _ h]

/-- `Φ_1(λ) − Φ_0(λ) = λ² · (−(1/10) φ_λ(1)³)` (every `λ`). -/
theorem expTransfer_sub_emptyModel (lam : ℝ) :
    expTransfer emptyModel lam 1 - expTransfer emptyModel lam 0 =
      lam ^ 2 * (-(1/10) * curvedTransform lam 1 ^ 3) := by
  obtain ⟨h0, h1⟩ := payment_emptyModel (fun j => curvedTransform lam (emptyModel.reward j))
  rw [expTransfer, expTransfer, h0, h1]
  have h2 := curvedTransform_two_mul lam 1
  have h3 := curvedTransform_three_mul lam 1
  rw [mul_one, mul_one] at h2 h3
  have r0 : emptyModel.reward 0 = 0 := rfl
  have r1 : emptyModel.reward 1 = 1 := rfl
  have r2 : emptyModel.reward 2 = 2 := rfl
  have r3 : emptyModel.reward 3 = 3 := rfl
  rw [r0, r1, r2, r3, curvedTransform_zero_right, h2, h3]
  have he := exp_sub_one_eq_mul lam
  have : Real.exp lam = lam * curvedTransform lam 1 + 1 := by linarith
  rw [this]
  ring

theorem expReward_emptyModel (a : Fin 2) : expReward emptyModel a = 9/5 := by
  obtain ⟨h0, h1⟩ := payment_emptyModel emptyModel.reward
  fin_cases a
  · simp only [Fin.zero_eta, expReward, h0]
    simp [emptyModel]
    norm_num
  · simp only [Fin.mk_one, expReward, h1]
    simp [emptyModel]
    norm_num

theorem moment_two_emptyModel (a : Fin 2) : moment emptyModel 2 a = 22/5 := by
  obtain ⟨h0, h1⟩ := payment_emptyModel (fun j => emptyModel.reward j ^ 2)
  fin_cases a
  · simp only [Fin.zero_eta, moment, h0]
    simp [emptyModel]
    norm_num
  · simp only [Fin.mk_one, moment, h1]
    simp [emptyModel]
    norm_num

theorem isWeakSetting_emptyModel : IsWeakSetting emptyModel := by
  refine ⟨fun j => by fin_cases j <;> simp [emptyModel], ⟨0, fun a => ?_, fun a ha => ?_⟩,
    ⟨0, rfl⟩⟩
  · rw [expReward_emptyModel, expReward_emptyModel]
    fin_cases a <;> simp [emptyModel]
  · have := ha 0
    rw [expReward_emptyModel, expReward_emptyModel] at this
    fin_cases a
    · rfl
    · simp [emptyModel] at this
      norm_num at this

end CorEqualMeans

theorem cor_equal_means_empty_verdict : cor_equal_means_empty := by
  refine ⟨2, 4, CorEqualMeans.emptyModel, CorEqualMeans.isWeakSetting_emptyModel, 1, 0,
    by rw [CorEqualMeans.expReward_emptyModel, CorEqualMeans.expReward_emptyModel], ?_,
    by simp [CorEqualMeans.emptyModel], ?_, fun lam hl => ?_, fun lam => ?_⟩
  · simp only [variance, CorEqualMeans.expReward_emptyModel, CorEqualMeans.moment_two_emptyModel]
  · have hfun : (fun l => expTransfer CorEqualMeans.emptyModel l 1 -
        expTransfer CorEqualMeans.emptyModel l 0) =
        fun l => (l - 0) ^ 2 • (-(1/10) * curvedTransform l 1 ^ 3) := by
      funext l
      rw [CorEqualMeans.expTransfer_sub_emptyModel, sub_zero, smul_eq_mul]
    have han : AnalyticAt ℝ (fun l => expTransfer CorEqualMeans.emptyModel l 1 -
        expTransfer CorEqualMeans.emptyModel l 0) 0 :=
      (analyticAt_expTransfer _ 1 0).sub (analyticAt_expTransfer _ 0 0)
    have h := (han.analyticOrderAt_eq_natCast (n := 2)).2
      ⟨fun l => -(1/10) * curvedTransform l 1 ^ 3,
        analyticAt_const.mul ((analyticAt_curvedTransform 1 0).pow 3),
        by simp [curvedTransform_zero_left], Eventually.of_forall fun l => congrFun hfun l⟩
    exact_mod_cast h
  · have h := CorEqualMeans.expTransfer_sub_emptyModel lam
    have h1 : 0 < lam ^ 2 := by positivity
    have h2 : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
    have h3 : 0 < lam ^ 2 * (curvedTransform lam 1 ^ 3) := by positivity
    nlinarith
  · rintro ⟨α, hα, hcon⟩
    have h := CorEqualMeans.expTransfer_sub_emptyModel lam
    have h2 : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
    have h3 : 0 ≤ lam ^ 2 * (curvedTransform lam 1 ^ 3) := by positivity
    have h4 : α * (expTransfer CorEqualMeans.emptyModel lam 1 -
        expTransfer CorEqualMeans.emptyModel lam 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα (by rw [h]; nlinarith)
    have hc : CorEqualMeans.emptyModel.cost 1 - CorEqualMeans.emptyModel.cost 0 = 1 := by
      simp [CorEqualMeans.emptyModel]
    nlinarith

end CurvedContracts
