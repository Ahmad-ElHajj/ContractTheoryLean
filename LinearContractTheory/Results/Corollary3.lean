/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Corollary1

/-!
# DRT Corollary 3: α_i = α_{i−1,i} (§3)

Blueprint: `blueprint/Corollary3.md`.
The statement is identical to `corollary3` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Corollary3

variable {A O : Type*} [Fintype A] [Fintype O] {M : Model A O} {e : ℕ → A}

/-- In a setting, the first action `e 0` of the enumeration of `I_N` is implemented by the zero
linear contract. -/
theorem implements_linearWage_zero (hM : IsSetting M) (he : IsLinImplEnum M e) :
    Implements M (linearWage M 0) (e 0) := by
  obtain ⟨a, ha⟩ := exists_implements hM.2.2.2 (limitedLiability_linearWage M le_rfl hM.1)
  obtain ⟨k, hk, rfl⟩ := he.exists_eq ⟨0, ⟨le_rfl, zero_le_one⟩, ha⟩
  obtain ⟨α₀, hα₀, h₀⟩ := he.mem_linImpl (N_pos hM)
  have := (he.expReward_le_iff hk (N_pos hM)).1
    (expReward_le_of_implements_linearWage hM hα₀.1 hα₀.2 ha h₀)
  obtain rfl : k = 0 := by omega
  exact ha

/-- In a setting, the first action `e 0` of the enumeration of `I_N` has zero cost. -/
theorem cost_zero (hM : IsSetting M) (he : IsLinImplEnum M e) : M.cost (e 0) = 0 := by
  have := participates_linearWage_iff.1 (implements_linearWage_zero hM he).2
  exact le_antisymm (by linarith) (M.cost_nonneg _)

/-- In a setting, `α_1 = 0` for the first action `e 0` of the enumeration of `I_N`. -/
theorem minShare_zero (hM : IsSetting M) (he : IsLinImplEnum M e) : minShare M (e 0) = 0 :=
  le_antisymm (minShare_le ⟨le_rfl, zero_le_one⟩ (implements_linearWage_zero hM he))
    (minShare_nonneg M _)

/-- In a setting, `α_{j+1} = α_{j,j+1}` along the enumeration of `I_N`. -/
theorem minShare_succ (hM : IsSetting M) (he : IsLinImplEnum M e) {j : ℕ} (hj : j + 1 < N M) :
    minShare M (e (j + 1)) = indiffShare M (e j) (e (j + 1)) := by
  have hj' : j < N M := Nat.lt_of_succ_lt hj
  have hR : 0 < expReward M (e (j + 1)) - expReward M (e j) :=
    sub_pos.2 (he.expReward_lt (Nat.lt_succ_self j) hj)
  rw [indiffShare]
  apply le_antisymm
  · -- Every `α ∈ [α_j, α_{j+1})` implements `e j` (Corollary 1), so `α ≤ α_{j,j+1}`.
    obtain ⟨s, hs⟩ : ∃ s, s = (M.cost (e (j + 1)) - M.cost (e j)) /
        (expReward M (e (j + 1)) - expReward M (e j)) := ⟨_, rfl⟩
    rw [← hs]
    by_contra h
    rw [not_le] at h
    obtain ⟨α₀, hα₀, h₀⟩ := he.mem_linImpl hj'
    have h₀' := ((corollary1 M hM he hj' hα₀).1 hj).1 h₀
    have hmj := minShare_nonneg M (e j)
    have hm1 := (minShare_mem_Icc (he.mem_linImpl hj)).2
    have hmax : max s (minShare M (e j)) < minShare M (e (j + 1)) :=
      max_lt h (h₀'.1.trans_lt h₀'.2)
    have hle1 : s ≤ max s (minShare M (e j)) := le_max_left _ _
    have hle2 : minShare M (e j) ≤ max s (minShare M (e j)) := le_max_right _ _
    obtain ⟨α, hα_def⟩ : ∃ α, α = (max s (minShare M (e j)) + minShare M (e (j + 1))) / 2 :=
      ⟨_, rfl⟩
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have himp := ((corollary1 M hM he hj' hα).1 hj).2 ⟨by linarith, by linarith⟩
    have hbr := (bestResponse_linearWage_iff.1 himp.1.1) (e (j + 1))
    have : α ≤ s := by
      rw [hs, le_div_iff₀ hR]
      linarith
    linarith
  · -- Every share implementing `e (j + 1)` makes it a best response against `e j`.
    refine le_minShare (he.mem_linImpl hj) fun α _ hαa => ?_
    have := (bestResponse_linearWage_iff.1 hαa.1.1) (e j)
    rw [div_le_iff₀ hR]
    linarith

end Corollary3

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Corollary 3.** `α_i = α_{i−1,i}` for every `i` (and `α_1 = c_1 / R_1 = 0`). -/
theorem corollary3 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) : minShare M (e i) = chainShare M e i := by
  rcases i with _ | j
  · rw [chainShare, ite_eq_left rfl, Corollary3.cost_zero hM he, zero_div,
      Corollary3.minShare_zero hM he]
  · rw [chainShare, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    exact Corollary3.minShare_succ hM he hi

end

end LinearContractTheory
