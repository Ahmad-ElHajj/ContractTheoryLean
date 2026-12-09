/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Phi

/-!
# main.tex Cor 22: never-implementable actions (§5)

Source: main.tex §5, Corollary 22.
Blueprint: `blueprint/curved/CorNever.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_never`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace CorNever

/-- **O1** (first-order dominance in reward survival, signed form): if `d` has total mass `0` and
nonnegative mass on every reward upper set `{j | s < x j}`, then `∑ d_j t_j ≥ 0` for every
reward-monotone `t` (of any sign). Induction on the number of values of `t`. -/
theorem sum_mul_nonneg_of_survival {O : Type*} [Fintype O] (x d : O → ℝ)
    (hsum : ∑ j, d j = 0) (hS : ∀ s, 0 ≤ ∑ j with s < x j, d j) :
    ∀ (n : ℕ) (t : O → ℝ), (Finset.univ.image t).card ≤ n → IsRewardMonotone x t →
      0 ≤ ∑ j, d j * t j := by
  classical
  intro n
  induction n with
  | zero =>
    intro t hn _
    have h1 : Finset.univ.image t = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    have hO : (Finset.univ : Finset O) = ∅ := Finset.image_eq_empty.1 h1
    simp [hO]
  | succ n ih =>
    intro t hn ht
    rcases isEmpty_or_nonempty O with hO | hO
    · simp
    have hne : (Finset.univ.image t).Nonempty := Finset.univ_nonempty.image t
    set τ₀ := (Finset.univ.image t).min' hne with hτ₀
    have hτ₀le : ∀ j, τ₀ ≤ t j := fun j =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem t (Finset.mem_univ j))
    obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
    have hj₀' : t j₀ = τ₀ := hj₀
    by_cases hU : ∃ j, τ₀ < t j
    · set U := Finset.univ.filter (fun j => τ₀ < t j) with hUdef
      have hUne : (U.image t).Nonempty := by
        obtain ⟨j, hj⟩ := hU
        exact ⟨t j, Finset.mem_image_of_mem t (by simp [U, hj])⟩
      set τ₁ := (U.image t).min' hUne with hτ₁
      have hτ₁le : ∀ j, τ₀ < t j → τ₁ ≤ t j := fun j hj =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem t (by simp [U, hj]))
      obtain ⟨j₁, hj₁U, hj₁⟩ := Finset.mem_image.1 (Finset.min'_mem _ hUne)
      have hj₁' : t j₁ = τ₁ := hj₁
      have hτ₀₁ : τ₀ < τ₁ := by
        rw [← hj₁']
        simpa [U] using hj₁U
      set F : ℝ → ℝ := fun τ => if τ₀ < τ then τ - (τ₁ - τ₀) else τ with hF
      set t' : O → ℝ := fun j => F (t j) with ht'def
      have ht' : IsRewardMonotone x t' := by
        intro j j' hjj'
        have h := ht j j' hjj'
        simp only [t', F]
        split_ifs with h1 h2 h2
        · linarith
        · exact absurd (h1.trans_le h) h2
        · have := hτ₁le j' h2
          linarith [not_lt.1 h1]
        · exact h
      have hcard : (Finset.univ.image t').card ≤ n := by
        have e : Finset.univ.image t' = (Finset.univ.image t).image F := by
          rw [Finset.image_image]
          rfl
        have hFτ : F τ₁ = F τ₀ := by
          simp only [F, ite_eq_left hτ₀₁, lt_irrefl, ite_false]
          ring
        have hτ₁mem : τ₁ ∈ Finset.univ.image t :=
          Finset.mem_image.2 ⟨j₁, Finset.mem_univ _, hj₁'⟩
        have e2 : (Finset.univ.image t).image F = ((Finset.univ.image t).erase τ₁).image F := by
          ext y
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨τ, hτ, rfl⟩
            by_cases hτ1 : τ = τ₁
            · exact ⟨τ₀, ⟨hτ₀₁.ne, j₀, Finset.mem_univ _, hj₀'⟩, by rw [hτ1, hFτ]⟩
            · exact ⟨τ, ⟨hτ1, hτ⟩, rfl⟩
          · rintro ⟨τ, ⟨_, hτ⟩, rfl⟩
            exact ⟨τ, hτ, rfl⟩
        rw [e, e2]
        calc _ ≤ ((Finset.univ.image t).erase τ₁).card := Finset.card_image_le
          _ = (Finset.univ.image t).card - 1 := Finset.card_erase_of_mem hτ₁mem
          _ ≤ n := by omega
      -- the upper set `{t > τ₀}` is a reward upper set `{x > x_k}`
      obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => t j = τ₀) x
        ⟨j₀, by simp [hj₀']⟩
      have hk' : t k = τ₀ := by simpa using hk
      have hset : U = Finset.univ.filter (fun j => x k < x j) := by
        ext j
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          by_contra hxj
          have := ht j k (not_lt.1 hxj)
          linarith
        · intro hxj
          by_contra htj
          have h1 : t j = τ₀ := le_antisymm (not_lt.1 htj) (hτ₀le j)
          have := hkmax j (by simp [h1])
          linarith
      have hdec : ∑ j, d j * t j = ∑ j, d j * t' j + (τ₁ - τ₀) * ∑ j ∈ U, d j := by
        rw [hUdef, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [t', F]
        split_ifs <;> ring
      rw [hdec]
      have h1 := ih t' hcard ht'
      have h2 : 0 ≤ ∑ j ∈ U, d j := by rw [hset]; exact hS (x k)
      exact add_nonneg h1 (mul_nonneg (by linarith) h2)
    · push Not at hU
      have h1 : ∀ j, t j = τ₀ := fun j => le_antisymm (hU j) (hτ₀le j)
      simp only [h1, ← Finset.sum_mul, hsum, zero_mul, le_refl]

end CorNever

open Classical in
/-- **main.tex Cor 22 (never-implementable actions).** If some mixture of the other actions has
strictly lower cost and a reward distribution that first-order dominates that of `i`, then
`Λ_i = ∅` (indeed no monotone contract makes `i` a best response; "monotone" is monotone in the
reward). More generally `Λ_i = ∅` iff for every `λ` there is a mixture as in Prop 13(d). -/
def cor_never : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i : A,
    ((∃ μ : StdSimplex ℝ {j : A // j ≠ i},
        expectedUtility (fun j => M.cost j.val) μ < M.cost i ∧
          ∀ s : ℝ, survival M i s ≤ expectedUtility (fun j => survival M j.val s) μ) →
      curvatureSet M i = ∅ ∧
        ∀ t : O → ℝ, Model.LimitedLiability t → IsRewardMonotone M.reward t →
          ¬ M.BestResponse t i) ∧
    (curvatureSet M i = ∅ ↔ ∀ lam : ℝ, ∃ μ : StdSimplex ℝ {j : A // j ≠ i},
      expTransfer M lam i ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
        expectedUtility (fun j => M.cost j.val) μ < M.cost i)

open Classical in
theorem cor_never_verdict : cor_never := by
  intro A O _ _ M hM i
  -- (1b): no reward-monotone contract makes `i` a best response
  have hb : (∃ μ : StdSimplex ℝ {j : A // j ≠ i},
      expectedUtility (fun j => M.cost j.val) μ < M.cost i ∧
        ∀ s : ℝ, survival M i s ≤ expectedUtility (fun j => survival M j.val s) μ) →
      ∀ t : O → ℝ, IsRewardMonotone M.reward t → ¬ M.BestResponse t i := by
    rintro ⟨μ, hc, hS⟩ t ht hbr
    -- the mixture law `q`
    set q : O → ℝ := fun o => ∑ j, μ.weights j * (M.law j.val).weights o with hq
    have hμ := μ.total_of_fintype
    have hqsum : ∑ o, q o = 1 := by
      simp only [q]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one, hμ]
    have hqS : ∀ s, ∑ o with s < M.reward o, q o =
        expectedUtility (fun j => survival M j.val s) μ := by
      intro s
      simp only [q, expectedUtility, survival]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
    have hqt : ∑ o, q o * t o = ∑ j, μ.weights j * M.payment t j.val := by
      simp only [q, Model.payment, expectedUtility, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
    -- O1 with `d = q − F_i`
    have hO1 := CorNever.sum_mul_nonneg_of_survival M.reward
      (fun o => q o - (M.law i).weights o)
      (by rw [Finset.sum_sub_distrib, hqsum, (M.law i).total_of_fintype, sub_self])
      (fun s => by
        rw [Finset.sum_sub_distrib, hqS s, sub_nonneg]
        exact hS s)
      _ t le_rfl ht
    simp only [sub_mul, Finset.sum_sub_distrib, hqt, sub_nonneg] at hO1
    -- average the best-response inequalities over `μ`
    have hBR : ∑ j, μ.weights j * (M.payment t j.val - M.cost j.val) ≤
        ∑ j, μ.weights j * (M.payment t i - M.cost i) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbr j.val) (μ.nonneg j)
    rw [← Finset.sum_mul, hμ, one_mul] at hBR
    simp only [mul_sub, Finset.sum_sub_distrib] at hBR
    have hpay : M.payment t i = ∑ o, (M.law i).weights o * t o := rfl
    simp only [expectedUtility] at hc
    linarith
  refine ⟨fun h => ⟨?_, fun t _ ht => hb h t ht⟩, ?_⟩
  · ext lam
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨α, hα, hbr⟩
    refine hb h _ (fun j j' hjj' => ?_) hbr
    exact mul_le_mul_of_nonneg_left (monotone_curvedTransform lam hjj') hα
  · rw [Set.eq_empty_iff_forall_notMem]
    exact forall_congr' fun lam => notMem_curvatureSet_iff M lam i

end CurvedContracts
