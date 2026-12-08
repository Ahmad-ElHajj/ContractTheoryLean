/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Observation2

/-!
# DRT Corollary 1: the intervals of α implementing each action (§3)

Blueprint: `blueprint/Corollary1.md`.
The statement is identical to `corollary1` in `Showcase.lean`.

## Helpers (namespace `LinearContractTheory.Corollary1`)

* `implements_minShare`, `minShare_mem`: for `a ∈ I_N`, the infimum `α_a` is attained, i.e. the
  linear contract `α_a` implements `a`.
* `exists_index_implements`: for `α ∈ [0, 1]`, the implemented action is `e k` for some `k < N`.
* `index_le_of_implements`, `index_eq_of_implements`: the index of the implemented action is
  monotone in `α`.
* `minShare_lt_minShare`: `α_i` is strictly increasing along the enumeration.

The unique implemented action (helper (U)) is `Observation2.existsUnique_implements_linearWage`,
and the monotonicity of its expected reward (helper (B)) is
`expReward_le_of_implements_linearWage` in `Prelims`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Corollary1

variable {A O : Type*} [Fintype O] {M : Model A O}

/-- **Attainment of `α_a`.** In a setting, for `a ∈ I_N` the linear contract `α_a = minShare M a`
implements `a`: the set of implementing shares is not closed in general, but its left end is
attained. -/
theorem implements_minShare [Finite A] (hM : IsSetting M) {a : A} (ha : a ∈ linImpl M) :
    Implements M (linearWage M (minShare M a)) a := by
  have hm : minShare M a ∈ Set.Icc (0 : ℝ) 1 := minShare_mem_Icc ha
  obtain ⟨b, hb⟩ := exists_implements hM.2.2.2 (limitedLiability_linearWage M hm.1 hM.1)
  by_contra hna
  obtain ⟨α₀, hα₀, hα₀a⟩ := id ha
  have hba : b ≠ a := fun h => hna (h ▸ hb)
  -- Every share in `[0, 1]` implementing `a` lies strictly above `α_a`.
  have hgt : ∀ α ∈ Set.Icc (0 : ℝ) 1, Implements M (linearWage M α) a → minShare M a < α :=
    fun α hα hαa => lt_of_le_of_ne (minShare_le hα hαa) fun h => hna (by rw [h]; exact hαa)
  have hm1 : minShare M a < 1 := (hgt α₀ hα₀ hα₀a).trans_le hα₀.2
  -- So `R_b < R_a`.
  have hRlt : expReward M b < expReward M a :=
    lt_of_le_of_ne (expReward_le_of_implements_linearWage hM (hgt α₀ hα₀ hα₀a).le hα₀.2 hb hα₀a)
      fun h => hba (hM.2.1.1 h)
  have hpos : 0 < expReward M a - expReward M b := sub_pos.2 hRlt
  -- The indifference share `(c_a − c_b) / (R_a − R_b)` is a lower bound of the implementing
  -- shares, hence at most `α_a`.
  have hsm : (M.cost a - M.cost b) / (expReward M a - expReward M b) ≤ minShare M a := by
    refine le_minShare ha fun α _ hαa => ?_
    have := (bestResponse_linearWage_iff.1 hαa.1.1) b
    rw [div_le_iff₀ hpos]
    linarith
  rw [div_le_iff₀ hpos] at hsm
  -- Hence `a` is also a best response at `α_a`, and the tie-break favours `a` over `b`.
  have hbr_b := bestResponse_linearWage_iff.1 hb.1.1
  have hbr_a : M.BestResponse (linearWage M (minShare M a)) a :=
    bestResponse_linearWage_iff.2 fun c => (hbr_b c).trans (by linarith)
  have hsel := hb.1.2 a hbr_a
  rw [profit_linearWage, profit_linearWage] at hsel
  have := le_of_mul_le_mul_left hsel (sub_pos.2 hm1)
  linarith

/-- **Attainment of `α_a`.** In a setting, for `a ∈ I_N`, `α_a ∈ [0, 1]` and the linear contract
`α_a` implements `a`. -/
theorem minShare_mem [Finite A] (hM : IsSetting M) {a : A} (ha : a ∈ linImpl M) :
    minShare M a ∈ Set.Icc (0 : ℝ) 1 ∧ Implements M (linearWage M (minShare M a)) a :=
  ⟨minShare_mem_Icc ha, implements_minShare hM ha⟩

variable {e : ℕ → A}

/-- In a setting, for `α ∈ [0, 1]` the linear contract `α` implements `e k` for some `k < N`. -/
theorem exists_index_implements [Finite A] (hM : IsSetting M) (he : IsLinImplEnum M e) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : ∃ k < N M, Implements M (linearWage M α) (e k) := by
  obtain ⟨a, ha⟩ := exists_implements hM.2.2.2 (limitedLiability_linearWage M hα.1 hM.1)
  obtain ⟨k, hk, rfl⟩ := he.exists_eq ⟨α, hα, ha⟩
  exact ⟨k, hk, ha⟩

/-- **Index monotonicity.** In a setting, if `e j` is implemented at `α` and `e k` at
`α' ∈ [α, 1]`, then `j ≤ k`. -/
theorem index_le_of_implements (hM : IsSetting M) (he : IsLinImplEnum M e) {j k : ℕ}
    (hj : j < N M) (hk : k < N M) {α α' : ℝ} (hαα' : α ≤ α') (hα' : α' ≤ 1)
    (hjα : Implements M (linearWage M α) (e j)) (hkα' : Implements M (linearWage M α') (e k)) :
    j ≤ k :=
  (he.expReward_le_iff hj hk).1 (expReward_le_of_implements_linearWage hM hαα' hα' hjα hkα')

/-- In a setting, two enumerated actions implemented by the same linear contract `α ≤ 1` have
the same index. -/
theorem index_eq_of_implements (hM : IsSetting M) (he : IsLinImplEnum M e) {j k : ℕ}
    (hj : j < N M) (hk : k < N M) {α : ℝ} (hα : α ≤ 1)
    (hjα : Implements M (linearWage M α) (e j)) (hkα : Implements M (linearWage M α) (e k)) :
    j = k :=
  le_antisymm (index_le_of_implements hM he hj hk le_rfl hα hjα hkα)
    (index_le_of_implements hM he hk hj le_rfl hα hkα hjα)

/-- In a setting, `α_i` is strictly increasing along the enumeration of `I_N`. -/
theorem minShare_lt_minShare [Finite A] (hM : IsSetting M) (he : IsLinImplEnum M e) {i j : ℕ}
    (hij : i < j) (hj : j < N M) : minShare M (e i) < minShare M (e j) := by
  have hi := hij.trans hj
  by_contra h
  have := index_le_of_implements hM he hj hi (not_lt.1 h)
    (minShare_mem_Icc (he.mem_linImpl hi)).2 (implements_minShare hM (he.mem_linImpl hj))
    (implements_minShare hM (he.mem_linImpl hi))
  omega

end Corollary1

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Corollary 1.** Along the enumeration `a_1, …, a_N` of `I_N`: for `i < N`, `a(α) = a_i` iff
`α_i ≤ α < α_{i+1}`, and `a(α) = a_N` iff `α_N ≤ α ≤ 1`. -/
theorem corollary1 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (i + 1 < N M → (Implements M (linearWage M α) (e i) ↔
      minShare M (e i) ≤ α ∧ α < minShare M (e (i + 1)))) ∧
    (i + 1 = N M → (Implements M (linearWage M α) (e i) ↔ minShare M (e i) ≤ α)) := by
  obtain ⟨k, hk, hkα⟩ := Corollary1.exists_index_implements hM he hα
  -- If `α_i ≤ α`, the index `k` of the action implemented at `α` is at least `i`.
  have hik : minShare M (e i) ≤ α → i ≤ k := fun h =>
    Corollary1.index_le_of_implements hM he hi hk h hα.2
      (Corollary1.implements_minShare hM (he.mem_linImpl hi)) hkα
  refine ⟨fun hi1 => ⟨fun h => ⟨minShare_le hα h, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩,
    fun hi1 => ⟨fun h => minShare_le hα h, fun h1 => ?_⟩⟩
  · -- `α < α_{i+1}`: otherwise `e (i+1)` is implemented at `α_{i+1} ≤ α`.
    by_contra h'
    have := Corollary1.index_le_of_implements hM he hi1 hi (not_lt.1 h') hα.2
      (Corollary1.implements_minShare hM (he.mem_linImpl hi1)) h
    omega
  · -- `k ≤ i + 1` since `α < α_{i+1}`, and `k ≠ i + 1` since `α < α_{i+1}`.
    have hk1 : k ≤ i + 1 := Corollary1.index_le_of_implements hM he hk hi1 h2.le
      (minShare_mem_Icc (he.mem_linImpl hi1)).2 hkα
      (Corollary1.implements_minShare hM (he.mem_linImpl hi1))
    have hki : k ≠ i + 1 := by
      rintro rfl
      exact absurd (minShare_le hα hkα) (not_le.2 h2)
    have hki' : k = i := by
      have := hik h1
      omega
    rwa [hki'] at hkα
  · have hki' : k = i := by
      have := hik h1
      omega
    rwa [hki'] at hkα

end

end LinearContractTheory
