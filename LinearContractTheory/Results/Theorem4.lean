/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.LinImplEnum
public import LinearContractTheory.Results.Lemma2

/-!
# DRT Theorem 4: the O(log H) bound in the range of expected rewards (§5.2)

Blueprint: `blueprint/Theorem4.md`.
The statement is identical to `theorem4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

/-! ## Shared machinery for Theorems 4 and 5

Everything below is stated without A3 (and mostly without A1), so that `Theorem5.lean` can reuse
it in the cost-range setting.

* Bucket arithmetic: `bucketIdx`, `mem_Ico_bucketIdx`, `lt_two_mul_of_mem_Ico`, `bucketSet`,
  `bucketSet_finite`, `ncard_bucketSet_le`, and the telescoping `le_mul_card_image_of_sub_le`.
* The chain of shares `α_i = chainShare M e i`: `implements_chainShare` (B3),
  `welfare_sub_le_chainShare` (B4, Claim 5 with the first-bucket repair),
  `chainShare_mul_le_ALG` (B5), `welfare_le_welfare_top`, and the assembly
  `welfare_le_and_OPT_le_of_buckets`.
* For Theorem 5: `chainShare_mul_le_four_ALG` (Claim 7) and `exists_linImplEnum_of_injective`.
-/

namespace Theorem4

/-- The bucket index `k` of `x ≥ 1`: `x ∈ [2^k, 2^{k+1})`. -/
noncomputable def bucketIdx (x : ℝ) : ℕ :=
  Nat.log 2 ⌊x⌋₊

/-- `x ≥ 1` lies in its bucket `[2^k, 2^{k+1})`, `k = bucketIdx x`. -/
theorem mem_Ico_bucketIdx {x : ℝ} (hx : 1 ≤ x) :
    x ∈ Set.Ico ((2 : ℝ) ^ bucketIdx x) (2 ^ (bucketIdx x + 1)) := by
  have hx0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  constructor
  · have h := Nat.pow_log_le_self 2 (x := ⌊x⌋₊) (by omega)
    calc (2 : ℝ) ^ bucketIdx x = ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by
          simp [bucketIdx]
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
      _ ≤ x := Nat.floor_le hx0
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊x⌋₊
    have h' : ⌊x⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := h
    calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ ≤ ((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h'
      _ = (2 : ℝ) ^ (bucketIdx x + 1) := by simp [bucketIdx]

/-- Two values in the same bucket `[2^k, 2^{k+1})` are within a factor `2`. -/
theorem lt_two_mul_of_mem_Ico {k : ℕ} {x y : ℝ} (hx : x ∈ Set.Ico ((2 : ℝ) ^ k) (2 ^ (k + 1)))
    (hy : y ∈ Set.Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))) : y < 2 * x := by
  have := hy.2
  rw [pow_succ] at this
  linarith [hx.1]

/-- The nonempty buckets `[2^k, 2^{k+1})` of the values of `f`. -/
def bucketSet {ι : Type*} (f : ι → ℝ) : Set ℕ :=
  {k | ∃ i, f i ∈ Set.Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))}

/-- If `f < H`, every bucket of `f` is below `⌈log₂ H⌉`. -/
theorem bucketSet_subset_Iio {ι : Type*} {f : ι → ℝ} {H : ℝ} (hf : ∀ i, f i < H) :
    bucketSet f ⊆ Set.Iio ⌈Real.logb 2 H⌉₊ := by
  rintro k ⟨i, hi⟩
  have hkH : (2 : ℝ) ^ k < H := hi.1.trans_lt (hf i)
  have hH : 0 < H := lt_of_le_of_lt (by positivity) hkH
  refine Nat.lt_ceil.2 ((Real.lt_logb_iff_rpow_lt (by norm_num) hH).2 ?_)
  rwa [Real.rpow_natCast]

/-- If `f < H`, `f` has finitely many buckets. -/
theorem bucketSet_finite {ι : Type*} {f : ι → ℝ} {H : ℝ} (hf : ∀ i, f i < H) :
    (bucketSet f).Finite :=
  (Set.finite_Iio _).subset (bucketSet_subset_Iio hf)

/-- If `f < H`, `f` has at most `⌈log₂ H⌉` buckets. -/
theorem ncard_bucketSet_le {ι : Type*} {f : ι → ℝ} {H : ℝ} (hf : ∀ i, f i < H) :
    (bucketSet f).ncard ≤ ⌈Real.logb 2 H⌉₊ := by
  calc (bucketSet f).ncard ≤ (Set.Iio ⌈Real.logb 2 H⌉₊).ncard :=
        Set.ncard_le_ncard (bucketSet_subset_Iio hf) (Set.finite_Iio _)
    _ = ⌈Real.logb 2 H⌉₊ := by rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

/-- Telescoping over buckets: if every "bucket step" `w j − w (l − 1)` (with `w (−1) = 0`) is
at most `B` whenever `l ≤ j` are in the same bucket, then `w j` is at most `B` times the number of
buckets met by `0, …, j`. -/
theorem le_mul_card_image_of_sub_le {N : ℕ} (w : ℕ → ℝ) (b : ℕ → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ l j, l ≤ j → j < N → b l = b j → w j - (if l = 0 then 0 else w (l - 1)) ≤ B) :
    ∀ j < N, w j ≤ B * ((Finset.range (j + 1)).image b).card := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hex : ∃ i, i ≤ j ∧ b i = b j := ⟨j, le_rfl, rfl⟩
    set l := Nat.find hex with hl_def
    have hl : l ≤ j ∧ b l = b j := Nat.find_spec hex
    have hmin : ∀ i < l, b i ≠ b j := fun i hi hbi =>
      (Nat.find_min hex hi) ⟨(hi.trans_le hl.1).le, hbi⟩
    have hstep := h l j hl.1 hj hl.2
    have hjmem : b j ∈ (Finset.range (j + 1)).image b :=
      Finset.mem_image_of_mem b (Finset.mem_range.2 (Nat.lt_succ_self j))
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · simp only [hl0, ↓reduceIte] at hstep
      have hcard : (1 : ℝ) ≤ ((Finset.range (j + 1)).image b).card := by
        exact_mod_cast Finset.card_pos.2 ⟨_, hjmem⟩
      nlinarith
    · simp only [hlpos.ne', ↓reduceIte] at hstep
      have hih := ih (l - 1) (by omega) (by omega)
      have hsub : (Finset.range (l - 1 + 1)).image b ⊂ (Finset.range (j + 1)).image b := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨b j, hjmem, ?_⟩
          simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
          intro i hi
          exact hmin i (by omega)
        · exact Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
      have hcard : (((Finset.range (l - 1 + 1)).image b).card : ℝ) + 1 ≤
          ((Finset.range (j + 1)).image b).card := by
        exact_mod_cast Finset.card_lt_card hsub
      nlinarith

/-! ### The chain of shares `α_i = chainShare M e i` (no A3) -/

section Chain

variable {A O : Type*} [Fintype O] {M : Model A O} {e : ℕ → A}

/-- Without A1 or A3: if `e i` is on the upper envelope at `α' ≤ 1`, and at some
`α ∈ [0, α']` the action `e i` has nonnegative utility and beats every `e k` with `k < i`, then
`e i` is on the upper envelope at `α`. -/
theorem onUpperEnvelope_of_le [Finite A] (h2 : UniqueWelfareMaximizer (expReward M) M.cost)
    (he : IsLinImplEnum M e) {i : ℕ} (hi : i < N M) {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α ≤ α')
    (hα' : α' ≤ 1) (hq' : OnUpperEnvelope (expReward M) M.cost α' (e i))
    (hIR : 0 ≤ α * expReward M (e i) - M.cost (e i))
    (hlow : ∀ k < i, α * expReward M (e k) - M.cost (e k) ≤
      α * expReward M (e i) - M.cost (e i)) :
    OnUpperEnvelope (expReward M) M.cost α (e i) := by
  have hmax : ∀ b, α * expReward M b - M.cost b ≤ α * expReward M (e i) - M.cost (e i) := by
    intro b
    by_contra hb
    push Not at hb
    obtain ⟨b', hb'⟩ := exists_onUpperEnvelope (R := expReward M) (c := M.cost) ⟨e i, hIR⟩
    have hb'impl : Implements M (linearWage M α) b' :=
      (Lemma2.implements_linearWage_iff_onUpperEnvelope_of_le_one h2 (hαα'.trans hα') b').2 hb'
    obtain ⟨k, hk, rfl⟩ := he.exists_eq ⟨α, ⟨hα, hαα'.trans hα'⟩, hb'impl⟩
    have hgt := hb.trans_le (hb'.2.1 b)
    rcases lt_or_ge k i with hki | hik
    · exact absurd (hlow k hki) (not_le.2 hgt)
    · have hR : expReward M (e i) ≤ expReward M (e k) := (he.expReward_le_iff hi hk).2 hik
      have h' := hq'.2.1 (e k)
      nlinarith [mul_nonneg (sub_nonneg.2 hαα') (sub_nonneg.2 hR)]
  refine ⟨hIR, hmax, fun b hb => ?_⟩
  by_contra hlt
  push Not at hlt
  have h' := hq'.2.1 b
  have hge : α' * expReward M (e i) - M.cost (e i) ≤ α' * expReward M b - M.cost b := by
    nlinarith [mul_nonneg (sub_nonneg.2 hαα') (sub_nonneg.2 hlt.le)]
  exact absurd (hq'.2.2 b (le_antisymm h' hge)) (not_le.2 hlt)

/-- **(B3)**, without A1 or A3: `α_i = chainShare M e i` lies in `[0, 1]` and implements `e i`. -/
theorem implements_chainShare [Finite A] (hr : ∀ j, 0 ≤ M.reward j)
    (h2 : UniqueWelfareMaximizer (expReward M) M.cost) (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) :
    chainShare M e i ∈ Set.Icc (0 : ℝ) 1 ∧
      Implements M (linearWage M (chainShare M e i)) (e i) := by
  obtain ⟨α', hα'01, hα'impl⟩ := he.mem_linImpl hi
  have hq' : OnUpperEnvelope (expReward M) M.cost α' (e i) :=
    (Lemma2.implements_linearWage_iff_onUpperEnvelope_of_le_one h2 hα'01.2 _).1 hα'impl
  suffices h : 0 ≤ chainShare M e i ∧ chainShare M e i ≤ α' ∧
      0 ≤ chainShare M e i * expReward M (e i) - M.cost (e i) ∧
      ∀ k < i, chainShare M e i * expReward M (e k) - M.cost (e k) ≤
        chainShare M e i * expReward M (e i) - M.cost (e i) by
    obtain ⟨h0, hle, hIR, hlow⟩ := h
    refine ⟨⟨h0, hle.trans hα'01.2⟩, ?_⟩
    exact (Lemma2.implements_linearWage_iff_onUpperEnvelope_of_le_one h2 (hle.trans hα'01.2)
      _).2 (onUpperEnvelope_of_le h2 he hi h0 hle hα'01.2 hq' hIR hlow)
  have hRq := expReward_nonneg hr (e i)
  have hcq := M.cost_nonneg (e i)
  have hIR' := hq'.1
  rcases i with _ | j
  · simp only [chainShare, ↓reduceIte, not_lt_zero, IsEmpty.forall_iff, implies_true,
      and_true]
    rcases hRq.eq_or_lt with hR0 | hRpos
    · rw [← hR0] at hIR' ⊢
      simp only [div_zero, le_refl, zero_mul, zero_sub, Left.nonneg_neg_iff, true_and]
      exact ⟨hα'01.1, by linarith⟩
    · refine ⟨div_nonneg hcq hRpos.le, (div_le_iff₀ hRpos).2 (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ hRpos.ne']
      simp
  · have hj : j < N M := by omega
    obtain ⟨α'', hα''01, hα''impl⟩ := he.mem_linImpl hj
    have hp'' : OnUpperEnvelope (expReward M) M.cost α'' (e j) :=
      (Lemma2.implements_linearWage_iff_onUpperEnvelope_of_le_one h2 hα''01.2 _).1 hα''impl
    have hlt : expReward M (e j) < expReward M (e (j + 1)) := he.expReward_lt (by omega) hi
    have hpos : 0 < expReward M (e (j + 1)) - expReward M (e j) := sub_pos.2 hlt
    simp only [chainShare, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, indiffShare]
    set α := (M.cost (e (j + 1)) - M.cost (e j)) /
      (expReward M (e (j + 1)) - expReward M (e j)) with hα_def
    have hind : α * (expReward M (e (j + 1)) - expReward M (e j)) =
        M.cost (e (j + 1)) - M.cost (e j) := div_mul_cancel₀ _ hpos.ne'
    have h1 := hq'.2.1 (e j)
    have h2' := hp''.2.1 (e (j + 1))
    have hαα' : α ≤ α' := (div_le_iff₀ hpos).2 (by linarith)
    have hα''α : α'' ≤ α := (le_div_iff₀ hpos).2 (by linarith)
    have hRp := expReward_nonneg hr (e j)
    have hIRp := hp''.1
    refine ⟨hα''01.1.trans hα''α, hαα', ?_, fun k hk => ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hα''α) hRp]
    · have hk' : k < N M := by omega
      have hRk : expReward M (e k) ≤ expReward M (e j) :=
        (he.expReward_le_iff hk' hj).2 (by omega)
      have h3 := hp''.2.1 (e k)
      nlinarith [mul_le_mul_of_nonneg_left hRk (sub_nonneg.2 hα''α)]

/-- At `α_l`, the line of `e l` meets the previous line: that of `e (l − 1)`, or the refusal
line `0` for `l = 0` (where it lies on or below it). -/
theorem chainShare_util_le_prev (hr : ∀ j, 0 ≤ M.reward j) (he : IsLinImplEnum M e) {l : ℕ}
    (hl : l < N M) :
    chainShare M e l * expReward M (e l) - M.cost (e l) ≤
      (if l = 0 then 0 else
        chainShare M e l * expReward M (e (l - 1)) - M.cost (e (l - 1))) := by
  rcases l with _ | j
  · simp only [chainShare, ↓reduceIte]
    rcases (expReward_nonneg hr (e 0)).eq_or_lt with hR0 | hRpos
    · rw [← hR0]
      simp [M.cost_nonneg (e 0)]
    · rw [div_mul_cancel₀ _ hRpos.ne']
      simp
  · have hlt : expReward M (e j) < expReward M (e (j + 1)) := he.expReward_lt (by omega) hl
    have hpos : 0 < expReward M (e (j + 1)) - expReward M (e j) := sub_pos.2 hlt
    simp only [chainShare, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, indiffShare]
    have hind := div_mul_cancel₀ (M.cost (e (j + 1)) - M.cost (e j)) hpos.ne'
    linarith

/-- **(B4)**, Claim 5 in a general form, without A1 or A3: for `l ≤ j < N`,
`W_j − W_{l−1} ≤ (1 − α_l) R_j`, with `W_{−1} = 0` (the refusal "origin"). -/
theorem welfare_sub_le_chainShare [Finite A] (hr : ∀ j, 0 ≤ M.reward j)
    (h2 : UniqueWelfareMaximizer (expReward M) M.cost) (he : IsLinImplEnum M e) {l j : ℕ}
    (hlj : l ≤ j) (hj : j < N M) :
    welfare M (e j) - (if l = 0 then 0 else welfare M (e (l - 1))) ≤
      (1 - chainShare M e l) * expReward M (e j) := by
  have hl : l < N M := hlj.trans_lt hj
  obtain ⟨hα, himpl⟩ := implements_chainShare hr h2 he hl
  have hBR := (implements_linearWage_iff.1 himpl).1.1 (e j)
  have hprev := chainShare_util_le_prev hr he hl
  simp only [welfare]
  split_ifs at hprev ⊢ with hl0
  · nlinarith
  · have hRp := expReward_nonneg hr (e (l - 1))
    nlinarith [mul_nonneg (sub_nonneg.2 hα.2) hRp]

/-- **(B5)**: `(1 − α_i) R_i` is a linear payoff, so it is at most `ALG`. -/
theorem chainShare_mul_le_ALG [Fintype A] (hr : ∀ j, 0 ≤ M.reward j)
    (h2 : UniqueWelfareMaximizer (expReward M) M.cost) (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) : (1 - chainShare M e i) * expReward M (e i) ≤ ALG M := by
  obtain ⟨hα, himpl⟩ := implements_chainShare hr h2 he hi
  rw [← payoff_linearWage_of_implements himpl]
  exact payoff_le_ALG hα.1

/-- Without A1–A3: the top action `e (N − 1)` of `I_N` maximizes welfare. -/
theorem welfare_le_welfare_top [Finite A] (hr : ∀ j, 0 ≤ M.reward j) (he : IsLinImplEnum M e)
    (hN : 0 < N M) (a : A) : welfare M a ≤ welfare M (e (N M - 1)) := by
  have : Nonempty A := ⟨e 0⟩
  have htop : N M - 1 < N M := by omega
  obtain ⟨α, hα01, himpl⟩ := he.mem_linImpl htop
  obtain ⟨⟨hBR, -⟩, hIR⟩ := implements_linearWage_iff.1 himpl
  have hRq := expReward_nonneg hr (e (N M - 1))
  obtain ⟨a', ha'⟩ := exists_welfare_max M
  have hq0 : 0 ≤ welfare M (e (N M - 1)) := by
    simp only [welfare]
    nlinarith [mul_nonneg (sub_nonneg.2 hα01.2) hRq]
  obtain ⟨k, hk, hka'⟩ := he.exists_eq (mem_linImpl_of_welfare_max ha' (hq0.trans (ha' _)))
  have hRk : expReward M a' ≤ expReward M (e (N M - 1)) := by
    rw [← hka']
    exact (he.expReward_le_iff hk htop).2 (by omega)
  have h3 := hBR a'
  refine (ha' a).trans ?_
  simp only [welfare]
  nlinarith [mul_nonneg (sub_nonneg.2 hα01.2) (sub_nonneg.2 hRk)]

/-- Without A1 or A3: if, whenever `l ≤ j < N` lie in the same bucket `b l = b j`, the share
`(1 − α_l) R_j` is at most `B`, then every welfare and `OPT` are at most `B` times the number of
buckets (any finite set `S` containing the buckets of `I_N`). -/
theorem welfare_le_and_OPT_le_of_buckets [Fintype A] (hr : ∀ j, 0 ≤ M.reward j)
    (h2 : UniqueWelfareMaximizer (expReward M) M.cost) (he : IsLinImplEnum M e) (hN : 0 < N M)
    (b : ℕ → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbucket : ∀ l j, l ≤ j → j < N M → b l = b j →
      (1 - chainShare M e l) * expReward M (e j) ≤ B)
    {S : Set ℕ} (hS : S.Finite) (hbS : ∀ i < N M, b i ∈ S) :
    (∀ a, welfare M a ≤ B * S.ncard) ∧ OPT M ≤ B * S.ncard := by
  have htel := le_mul_card_image_of_sub_le (fun i => welfare M (e i)) b hB
    (fun l j hlj hj hb => (welfare_sub_le_chainShare hr h2 he hlj hj).trans
      (hbucket l j hlj hj hb)) (N M - 1) (by omega)
  rw [Nat.sub_add_cancel hN] at htel
  have hcard : ((Finset.range (N M)).image b).card ≤ S.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ hS
    intro k hk
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact hbS i hi
  have htop : welfare M (e (N M - 1)) ≤ B * S.ncard :=
    htel.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hB)
  have hw : ∀ a, welfare M a ≤ B * S.ncard := fun a =>
    (welfare_le_welfare_top hr he hN a).trans htop
  exact ⟨hw, (OPT_le_max_of_welfare_le hw).trans (max_le (by positivity) le_rfl)⟩

/-- **Claim 7** of DRT (App. F.3), reorganized, without A3: if `l ≤ j < N`, `c_l > 0` and
`c_j < 2 c_l` (same cost bucket), then `(1 − α_l) R_j ≤ 4 ALG`. -/
theorem chainShare_mul_le_four_ALG [Fintype A] (hr : ∀ j, 0 ≤ M.reward j)
    (h1 : NoDominatedActions (expReward M) M.cost)
    (h2 : UniqueWelfareMaximizer (expReward M) M.cost) (he : IsLinImplEnum M e) {l j : ℕ}
    (hlj : l ≤ j) (hj : j < N M) (hcl : 0 < M.cost (e l))
    (hcj : M.cost (e j) < 2 * M.cost (e l)) :
    (1 - chainShare M e l) * expReward M (e j) ≤ 4 * ALG M := by
  have hl : l < N M := hlj.trans_lt hj
  obtain ⟨hαl, himpl⟩ := implements_chainShare hr h2 he hl
  have hIRl := (implements_linearWage_iff.1 himpl).2
  have hRl0 := expReward_nonneg hr (e l)
  have hRj0 := expReward_nonneg hr (e j)
  have hcRl : M.cost (e l) ≤ expReward M (e l) := by
    nlinarith [mul_le_mul_of_nonneg_right hαl.2 hRl0]
  -- a step with share above `1/2` raises `R` by at most twice the cost increase
  have hstep : ∀ m, m + 1 < N M → 1 / 2 < chainShare M e (m + 1) →
      expReward M (e (m + 1)) - expReward M (e m) ≤
        2 * (M.cost (e (m + 1)) - M.cost (e m)) := by
    intro m hm hα
    have hpos : 0 < expReward M (e (m + 1)) - expReward M (e m) :=
      sub_pos.2 (he.expReward_lt (by omega) hm)
    simp only [chainShare, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      indiffShare] at hα
    have hind := div_mul_cancel₀ (M.cost (e (m + 1)) - M.cost (e m)) hpos.ne'
    nlinarith
  -- costs increase along `e`
  have hcmono : ∀ m, l ≤ m → m < N M → M.cost (e l) ≤ M.cost (e m) := by
    intro m hlm hm
    rcases hlm.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h1.2 _ _ (he.expReward_lt hlt hm)).le
  -- the last index `i ∈ [l, m]` with `α_i ≤ 1/2` (or `i = l`)
  have hclaim : ∀ m, l ≤ m → m < N M → ∃ i, l ≤ i ∧ i ≤ m ∧
      (chainShare M e i ≤ 1 / 2 ∨ i = l) ∧
      expReward M (e m) - expReward M (e i) ≤ 2 * (M.cost (e m) - M.cost (e i)) := by
    intro m hlm
    induction m, hlm using Nat.le_induction with
    | base => exact fun _ => ⟨l, le_rfl, le_rfl, Or.inr rfl, by simp⟩
    | succ m hlm ih =>
      intro hm
      by_cases hα : chainShare M e (m + 1) ≤ 1 / 2
      · exact ⟨m + 1, by omega, le_rfl, Or.inl hα, by simp⟩
      · obtain ⟨i, hli, him, hor, hle⟩ := ih (by omega)
        have := hstep m hm (not_le.1 hα)
        exact ⟨i, hli, by omega, hor, by linarith⟩
  by_cases hC1 : expReward M (e j) ≤ 4 * expReward M (e l)
  · calc (1 - chainShare M e l) * expReward M (e j)
        ≤ (1 - chainShare M e l) * (4 * expReward M (e l)) :=
          mul_le_mul_of_nonneg_left hC1 (sub_nonneg.2 hαl.2)
      _ = 4 * ((1 - chainShare M e l) * expReward M (e l)) := by ring
      _ ≤ 4 * ALG M := by
          have := chainShare_mul_le_ALG hr h2 he hl
          linarith
  · push Not at hC1
    obtain ⟨i, hli, hij, hor, hle⟩ := hclaim j hlj hj
    have hi : i < N M := hij.trans_lt hj
    have hci := hcmono i hli hi
    have hRi : expReward M (e j) / 2 < expReward M (e i) := by linarith
    have hαi : chainShare M e i ≤ 1 / 2 := by
      rcases hor with h | rfl
      · exact h
      · exfalso
        linarith
    have hRi0 := expReward_nonneg hr (e i)
    have hALG := chainShare_mul_le_ALG hr h2 he hi
    nlinarith [mul_nonneg hαl.1 hRj0, mul_le_mul_of_nonneg_right hαi hRi0]

/-- Without A2 or A3: if expected rewards are injective, `I_N` has an enumeration. -/
theorem exists_linImplEnum_of_injective [Finite A] [Nonempty A]
    (h : Function.Injective (expReward M)) : ∃ e, IsLinImplEnum M e :=
  LinImplEnum.exists_strictMonoOn_enum (Set.toFinite _) h.injOn

end Chain

end Theorem4

section

variable {A O : Type*}
variable [Fintype O] (M : Model A O)

/-- **DRT Theorem 4.** If every expected reward lies in `[1, H)`, linear contracts lose at most a
factor `2K = O(log H)`, even against the welfare of every action. (`K` counts the buckets of
all actions, as in DRT's statement; their proof only needs the buckets of `I_N`.) -/
theorem theorem4 [Fintype A] (hM : IsSetting M) {H : ℝ}
    (hR : ∀ a, expReward M a ∈ Set.Ico 1 H) :
    (∀ a, welfare M a ≤ 2 * rewardBuckets M * ALG M) ∧ OPT M ≤ 2 * rewardBuckets M * ALG M ∧
      rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊ := by
  have hr := hM.reward_nonneg
  have h2 := hM.uniqueWelfareMaximizer
  have hK : rewardBuckets M = (Theorem4.bucketSet (expReward M)).ncard := rfl
  obtain ⟨e, he⟩ := exists_linImplEnum M hM
  have hR1 : ∀ i, 1 ≤ expReward M (e i) := fun i => (hR _).1
  have hbucket : ∀ l j, l ≤ j → j < N M →
      Theorem4.bucketIdx (expReward M (e l)) = Theorem4.bucketIdx (expReward M (e j)) →
      (1 - chainShare M e l) * expReward M (e j) ≤ 2 * ALG M := by
    intro l j hlj hj hb
    have hl : l < N M := hlj.trans_lt hj
    have hlt : expReward M (e j) < 2 * expReward M (e l) :=
      Theorem4.lt_two_mul_of_mem_Ico (Theorem4.mem_Ico_bucketIdx (hR1 l))
        (hb ▸ Theorem4.mem_Ico_bucketIdx (hR1 j))
    have hα := (Theorem4.implements_chainShare hr h2 he hl).1
    have hALG := Theorem4.chainShare_mul_le_ALG hr h2 he hl
    nlinarith [mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hα.2)]
  obtain ⟨hw, hopt⟩ := Theorem4.welfare_le_and_OPT_le_of_buckets hr h2 he (N_pos hM)
    (fun i => Theorem4.bucketIdx (expReward M (e i)))
    (by have := ALG_nonneg hr (M := M); positivity) hbucket
    (Theorem4.bucketSet_finite fun a => (hR a).2)
    (fun i _ => ⟨e i, Theorem4.mem_Ico_bucketIdx (hR1 i)⟩)
  rw [hK]
  refine ⟨fun a => (hw a).trans_eq (by ring), hopt.trans_eq (by ring), ?_⟩
  exact Theorem4.ncard_bucketSet_le fun a => (hR a).2

end

end LinearContractTheory
