/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Lemma 7: under MLRP the top action pays only for the top outcome (App. C)

Blueprint: `blueprint/Lemma7.md`.
The statement is identical to `lemma7` in `Showcase.lean`.

## Proof

DRT reduce the dual LP (12) to the single constraint of the top outcome. We avoid LP duality:
the dual certificate becomes the pointwise inequality `Lemma7.weights_mul_payment_le`. The work
is done in `Lemma7.exists_topOnly_lowerIC` ("weak Lemma 7"), which only looks at rivals of lower
cost; it is reused by Proposition 6, which needs no sub-model construction.

The namespace `LinearContractTheory.Lemma7` also collects small general facts used in App. C:
`payment_single`, `cost_lt_iff`, `cost_injective`, `weights_mul_payment_le`, `mul_le_of_isTop`,
`weights_top_pos`, `eq_of_weights_top_eq`, `le_of_firstOrderDominates_top` and
`profit_le_payoff`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Lemma7

variable {A O : Type*}

section General

variable [Fintype O]

/-- The expected payment of the contract paying `v` only at outcome `j`. -/
theorem payment_single [DecidableEq O] (M : Model A O) (j : O) (v : ℝ) (a : A) :
    M.payment (Pi.single j v) a = (M.law a).weights j * v := by
  simp [Model.payment, expectedUtility, Pi.single_apply]

/-- Under A1, a lower cost is the same as a lower expected reward. -/
theorem cost_lt_iff {R c : A → ℝ} (h : NoDominatedActions R c) {a b : A} :
    c a < c b ↔ R a < R b := by
  refine ⟨fun hc => ?_, h.2 a b⟩
  rcases lt_trichotomy (R a) (R b) with hR | hR | hR
  · exact hR
  · obtain rfl := h.1 hR
    exact absurd hc (lt_irrefl _)
  · exact absurd (h.2 b a hR) (not_lt.2 hc.le)

/-- Under A1, distinct actions have distinct costs. -/
theorem cost_injective {R c : A → ℝ} (h : NoDominatedActions R c) : Function.Injective c := by
  intro a b hab
  rcases lt_trichotomy (R a) (R b) with hR | hR | hR
  · exact absurd (h.2 a b hR) (by rw [hab]; exact lt_irrefl _)
  · exact h.1 hR
  · exact absurd (h.2 b a hR) (by rw [hab]; exact lt_irrefl _)

/-- The one-constraint dual certificate: if `k` maximizes the likelihood ratio `F_a / F_b`
(cross-multiplied), then `F_b(k) · P_a(t) ≤ F_a(k) · P_b(t)` for every limited-liability `t`. -/
theorem weights_mul_payment_le {M : Model A O} {t : O → ℝ}
    (ht : Model.LimitedLiability t) {a b : A} {k : O}
    (hk : ∀ j, (M.law a).weights j * (M.law b).weights k ≤
      (M.law a).weights k * (M.law b).weights j) :
    (M.law b).weights k * M.payment t a ≤ (M.law a).weights k * M.payment t b := by
  simp only [Model.payment, expectedUtility, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (M.law b).weights k * ((M.law a).weights j * t j)
      = ((M.law a).weights j * (M.law b).weights k) * t j := by ring
    _ ≤ ((M.law a).weights k * (M.law b).weights j) * t j :=
        mul_le_mul_of_nonneg_right (hk j) (ht j)
    _ = (M.law a).weights k * ((M.law b).weights j * t j) := by ring

/-- A best response bounds the payoff from below (under A3 and limited liability). -/
theorem profit_le_payoff [Finite A] {M : Model A O} (hz : HasZeroCostAction M.cost)
    {t : O → ℝ} (ht : Model.LimitedLiability t) {b : A} (hb : M.BestResponse t b) :
    M.profit t b ≤ payoff M t := by
  obtain ⟨d, hd⟩ := exists_implements hz ht
  rw [payoff_eq hd]
  exact hd.1.2 b hb

end General

section Order

variable [Fintype O] [LinearOrder O]

omit [Fintype O] in
/-- MLR, compared with a top outcome `k`. -/
theorem mul_le_of_isTop {f g : O → ℝ} (h : LikelihoodRatioMonotone f g) {k : O} (hk : IsTop k)
    (j : O) : f j * g k ≤ f k * g j := by
  rcases (hk j).lt_or_eq with hjk | rfl
  · exact h j k hjk
  · exact le_rfl

/-- Under MLR of `F` over `G`, if `G` reaches the top outcome then so does `F`. -/
theorem weights_top_pos {F G : StdSimplex ℝ O}
    (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
    (hG : 0 < G.weights k) : 0 < F.weights k := by
  by_contra hF
  have hF0 : F.weights k = 0 := le_antisymm (not_lt.1 hF) (F.weights_nonneg k)
  have hall : ∀ j, F.weights j = 0 := by
    intro j
    have h1 := mul_le_of_isTop h hk j
    rw [hF0, zero_mul] at h1
    have h2 := F.weights_nonneg j
    by_contra hj
    have h3 : 0 < F.weights j := lt_of_le_of_ne h2 (Ne.symm hj)
    linarith [mul_pos h3 hG]
  have htot := F.total_of_fintype
  simp [hall] at htot

/-- Under MLR of `F` over `G`, equal (positive) mass at the top outcome forces `F = G`. -/
theorem eq_of_weights_top_eq {F G : StdSimplex ℝ O}
    (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
    (hpos : 0 < F.weights k) (heq : G.weights k = F.weights k) (j : O) :
    F.weights j = G.weights j := by
  have hterm : ∀ i ∈ (Finset.univ : Finset O),
      0 ≤ F.weights k * G.weights i - F.weights i * G.weights k :=
    fun i _ => sub_nonneg.2 (mul_le_of_isTop h hk i)
  have hsum : ∑ i, (F.weights k * G.weights i - F.weights i * G.weights k) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, G.total_of_fintype,
      F.total_of_fintype, heq]
    ring
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum j (Finset.mem_univ j)
  rw [heq] at hj
  have h2 : F.weights k * G.weights j = F.weights k * F.weights j := by
    linarith [mul_comm (F.weights j) (F.weights k)]
  exact (mul_left_cancel₀ hpos.ne' h2).symm

/-- First-order dominance compares the masses at a top outcome. -/
theorem le_of_firstOrderDominates_top {f g : O → ℝ} (h : FirstOrderDominates f g) {k : O}
    (hk : IsTop k) : g k ≤ f k := by
  have hset : (Finset.univ.filter fun j => k ≤ j) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => le_antisymm (hk j) hj, fun hj => hj ▸ le_rfl⟩
  have := h k
  rwa [hset, Finset.sum_singleton, Finset.sum_singleton] at this

/-- **Weak Lemma 7.** DRT's Lemma 7 for the sub-model of actions of cost at most `c_a`, stated
without building the sub-model: only incentive compatibility against lower-cost rivals is
required. If `a` can be made IC against its lower-cost rivals, some contract `v` paid only at the
top outcome `k` does so with minimum expected payment among such contracts, and (if there is a
lower-cost rival) some lower-cost rival ties with `a`. -/
theorem exists_topOnly_lowerIC [Fintype A] {M : Model A O} {a : A} {k : O} (hk : IsTop k)
    (hlr : ∀ b, M.cost b < M.cost a →
      LikelihoodRatioMonotone (M.law a).weights (M.law b).weights)
    (hpos : (∃ b, M.cost b < M.cost a) → 0 < (M.law a).weights k)
    (himpl : ∃ t, Model.LimitedLiability t ∧
      ∀ b, M.cost b < M.cost a → M.agentUtility t b ≤ M.agentUtility t a) :
    ∃ v, 0 ≤ v ∧
      (∀ b, M.cost b < M.cost a →
        M.agentUtility (Pi.single k v) b ≤ M.agentUtility (Pi.single k v) a) ∧
      (∀ t, Model.LimitedLiability t →
        (∀ b, M.cost b < M.cost a → M.agentUtility t b ≤ M.agentUtility t a) →
        (M.law a).weights k * v ≤ M.payment t a) ∧
      (∀ b, M.cost b < M.cost a → ∃ b', M.cost b' < M.cost a ∧
        M.agentUtility (Pi.single k v) b' = M.agentUtility (Pi.single k v) a) := by
  classical
  set L := Finset.univ.filter (fun b => M.cost b < M.cost a) with hL
  have memL : ∀ b, b ∈ L ↔ M.cost b < M.cost a := fun b => by simp [hL]
  rcases L.eq_empty_or_nonempty with hLe | hLne
  · -- No lower-cost rival: the zero contract.
    have hno : ∀ b, ¬ M.cost b < M.cost a := fun b hb => by
      have := (memL b).2 hb
      rw [hLe] at this
      exact absurd this (Finset.notMem_empty _)
    refine ⟨0, le_rfl, fun b hb => absurd hb (hno b), fun t ht _ => ?_,
      fun b hb => absurd hb (hno b)⟩
    rw [mul_zero]
    exact M.payment_nonneg ht a
  obtain ⟨b₀, hb₀⟩ := hLne
  have hFa : 0 < (M.law a).weights k := hpos ⟨b₀, (memL b₀).1 hb₀⟩
  obtain ⟨t₀, -, hic₀⟩ := himpl
  -- Every lower-cost rival puts strictly less mass on the top outcome.
  have hgap : ∀ b, M.cost b < M.cost a → (M.law b).weights k < (M.law a).weights k := by
    intro b hb
    have hle : (M.law b).weights k ≤ (M.law a).weights k := by
      have := weights_mul_payment_le (M := M) (t := fun _ => 1) (fun _ => zero_le_one)
        (mul_le_of_isTop (hlr b hb) hk)
      rwa [M.payment_const, M.payment_const, mul_one, mul_one] at this
    refine lt_of_le_of_ne hle fun heq => ?_
    have hFeq := eq_of_weights_top_eq (hlr b hb) hk hFa heq
    have hpay : M.payment t₀ b = M.payment t₀ a := by
      simp only [Model.payment, expectedUtility, hFeq]
    have := hic₀ b hb
    simp only [Model.agentUtility, hpay] at this
    linarith
  -- The rival with the largest ratio `(c_a − c_b) / (F_a(k) − F_b(k))`.
  set r : A → ℝ := fun b =>
    (M.cost a - M.cost b) / ((M.law a).weights k - (M.law b).weights k) with hr
  obtain ⟨bs, hbsL, hbsmax⟩ := Finset.exists_max_image L r ⟨b₀, hb₀⟩
  have hbs : M.cost bs < M.cost a := (memL bs).1 hbsL
  have hΔs : 0 < (M.law a).weights k - (M.law bs).weights k := sub_pos.2 (hgap bs hbs)
  set v := r bs with hv_def
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.2 hbs.le) hΔs.le
  have hvbs : ((M.law a).weights k - (M.law bs).weights k) * v = M.cost a - M.cost bs := by
    rw [hv_def, hr]
    field_simp
  have hU : ∀ b, M.agentUtility (Pi.single k v) b = (M.law b).weights k * v - M.cost b := by
    intro b
    rw [Model.agentUtility, payment_single]
  refine ⟨v, hv, fun b hb => ?_, fun t ht hic => ?_, fun _ _ => ⟨bs, hbs, ?_⟩⟩
  · -- IC against the lower-cost rivals.
    have hΔ : 0 < (M.law a).weights k - (M.law b).weights k := sub_pos.2 (hgap b hb)
    have hrb : r b ≤ v := hbsmax b ((memL b).2 hb)
    have h1 : M.cost a - M.cost b ≤ v * ((M.law a).weights k - (M.law b).weights k) :=
      (div_le_iff₀ hΔ).1 hrb
    rw [hU, hU]
    linarith
  · -- Minimality, from the certificate at `bs`.
    have h5 := weights_mul_payment_le ht (mul_le_of_isTop (hlr bs hbs) hk)
    have hic' := hic bs hbs
    simp only [Model.agentUtility] at hic'
    have h6 := mul_le_mul_of_nonneg_left hic' hFa.le
    have key : ((M.law a).weights k - (M.law bs).weights k) * ((M.law a).weights k * v) ≤
        ((M.law a).weights k - (M.law bs).weights k) * M.payment t a := by
      calc ((M.law a).weights k - (M.law bs).weights k) * ((M.law a).weights k * v)
          = (M.law a).weights k * (((M.law a).weights k - (M.law bs).weights k) * v) := by ring
        _ = (M.law a).weights k * (M.cost a - M.cost bs) := by rw [hvbs]
        _ ≤ ((M.law a).weights k - (M.law bs).weights k) * M.payment t a := by linarith
    exact le_of_mul_le_mul_left key hΔs
  · -- The tie at `bs`.
    rw [hU, hU]
    linarith

end Order

end Lemma7

open Lemma7

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]
variable [LinearOrder O] (M : Model A O)

/-- **Lemma 7.** Under MLRP, if the highest-cost action is implementable, some minimum-payment
contract implementing it pays only for the highest outcome. -/
theorem lemma7 (hM : IsOrderedSetting M) (hmlrp : MLRP M) {a : A}
    (htop : ∀ b, M.cost b ≤ M.cost a) (ha : M.WeaklyImplementable a) :
    ∃ t, M.IsMinPay 0 t a ∧ PaysOnlyTop t := by
  obtain ⟨⟨-, hA1, -, z, hz⟩, -, hreach⟩ := hM
  have hO : Nonempty O := (M.law a).nonempty
  obtain ⟨k, hk⟩ := Finite.exists_max (id : O → O)
  have hk' : IsTop k := hk
  have hinj := cost_injective hA1
  have hlower : ∀ b, b ≠ a → M.cost b < M.cost a := fun b hb =>
    lt_of_le_of_ne (htop b) (fun h => hb (hinj h))
  -- Reachability: the top outcome has positive probability under `a`.
  have hpos : (∃ b, M.cost b < M.cost a) → 0 < (M.law a).weights k := by
    intro _
    obtain ⟨a', ha'⟩ := hreach k
    by_cases h : a' = a
    · exact h ▸ ha'
    · exact weights_top_pos (hmlrp a' a (hlower a' h)) hk' ha'
  obtain ⟨w, hw, hbr⟩ := ha
  obtain ⟨v, hv, hriv, hmin, -⟩ := exists_topOnly_lowerIC hk' (fun b hb => hmlrp b a hb) hpos
    ⟨w, hw, fun b _ => hbr b⟩
  have hLL : Model.LimitedLiability (Pi.single k v) := fun o => by
    by_cases ho : o = k
    · subst ho
      simp [hv]
    · simp [ho]
  have hBR : M.BestResponse (Pi.single k v) a := by
    intro b
    by_cases hb : b = a
    · rw [hb]
    · exact hriv b (hlower b hb)
  refine ⟨Pi.single k v, ⟨⟨hLL, hBR, M.participates_of_zero_cost hLL hz hBR⟩,
    fun t ht htb _ => ?_⟩, ?_⟩
  · rw [payment_single]
    exact hmin t ht fun b _ => htb b
  · intro o ho
    by_cases h : o = k
    · rw [h]
      exact hk'
    · exact absurd (by simp [h]) ho

end

end LinearContractTheory
