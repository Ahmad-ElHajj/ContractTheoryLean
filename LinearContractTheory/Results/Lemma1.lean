/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT Lemma 1: monotonicity of the upper envelope (§3)

Blueprint: `blueprint/Lemma1.md`.
The statement is identical to `lemma1` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Lemma1

variable {A : Type*} {R c : A → ℝ}

/-- The upper envelope with nonnegative slopes stays nonnegative as `α` grows: if `u(α)` exists
and `α ≤ α'`, then `u(α')` exists. -/
theorem exists_onUpperEnvelope_of_le [Finite A] (hR : ∀ a, 0 ≤ R a) {α α' : ℝ} (h : α ≤ α')
    {a : A} (ha : OnUpperEnvelope R c α a) : ∃ a', OnUpperEnvelope R c α' a' := by
  refine exists_onUpperEnvelope ⟨a, ?_⟩
  have : α * R a ≤ α' * R a := mul_le_mul_of_nonneg_right h (hR a)
  linarith [ha.1]

/-- Under A1, along `α < α' ≤ 1` the upper-envelope action either stays the same or moves to an
action with higher expected reward, higher cost and at least the welfare. -/
theorem onUpperEnvelope_lt (h1 : NoDominatedActions R c) {α α' : ℝ} (hαα' : α < α')
    (hα' : α' ≤ 1) {a a' : A} (ha : OnUpperEnvelope R c α a)
    (ha' : OnUpperEnvelope R c α' a') :
    a' = a ∨ (R a < R a' ∧ c a < c a' ∧ R a - c a ≤ R a' - c a') := by
  by_cases heq : a' = a
  · exact Or.inl heq
  refine Or.inr ?_
  have h₁ := ha.2.1 a'
  have h₂ := ha'.2.1 a
  have hle : R a ≤ R a' := by
    by_contra hlt
    have : 0 < (α' - α) * (R a - R a') := mul_pos (sub_pos.2 hαα') (sub_pos.2 (not_le.1 hlt))
    nlinarith
  have hlt : R a < R a' := lt_of_le_of_ne hle fun h => heq (h1.1 h).symm
  have hcost : c a < c a' := h1.2 a a' hlt
  refine ⟨hlt, hcost, ?_⟩
  have : α' * (R a' - R a) ≤ 1 * (R a' - R a) :=
    mul_le_mul_of_nonneg_right hα' (sub_nonneg.2 hle)
  linarith

variable {O : Type*} [Fintype O] {M : Model A O}

/-- For `α ≤ 1`, if some action has nonnegative utility `α R_a − c_a`, the linear contract `α`
implements some action (no assumptions on the setting). -/
theorem exists_implements_linearWage_of_nonneg [Finite A] {α : ℝ} (hα : α ≤ 1) {a : A}
    (ha : 0 ≤ α * expReward M a - M.cost a) : ∃ a', Implements M (linearWage M α) a' := by
  rcases hα.lt_or_eq with hα | rfl
  · obtain ⟨a', ha'⟩ := exists_onUpperEnvelope ⟨a, ha⟩
    exact ⟨a', (implements_linearWage_iff_onUpperEnvelope hα).2 ha'⟩
  · have : Nonempty A := ⟨a⟩
    obtain ⟨a', ha'⟩ := exists_welfare_max M
    refine ⟨a', implements_linearWage_one_iff.2 ⟨ha', ?_⟩⟩
    have := ha' a
    simp only [welfare] at this ⊢
    linarith

/-- The IR region of linear contracts is an up-set in `[0, 1]` (nonnegative rewards only, no
A1–A3): if `α` implements some action and `α ≤ α' ≤ 1`, then `α'` implements some action. -/
theorem exists_implements_linearWage_of_le [Finite A] (hr : ∀ j, 0 ≤ M.reward j) {α α' : ℝ}
    (h : α ≤ α') (hα' : α' ≤ 1) {a : A} (ha : Implements M (linearWage M α) a) :
    ∃ a', Implements M (linearWage M α') a' := by
  have hIR := (implements_linearWage_iff.1 ha).2
  have : α * expReward M a ≤ α' * expReward M a :=
    mul_le_mul_of_nonneg_right h (expReward_nonneg hr a)
  exact exists_implements_linearWage_of_nonneg hα' (a := a) (by linarith)

end Lemma1

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Lemma 1.** For `0 ≤ α < α' ≤ 1`, if `u(α) = a`, then `u(α')` is some action `a'`, and
either `a' = a` or `R_a < R_{a'}`, `c_a < c_{a'}` and `R_a − c_a ≤ R_{a'} − c_{a'}`.

DRT state the three inequalities with no case `a' = a`; they fail when `u(α) = u(α')`, which
can happen, so that case is allowed here. -/
theorem lemma1 (hM : IsSetting M) {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α < α') (hα' : α' ≤ 1) {a : A}
    (ha : OnUpperEnvelope (expReward M) M.cost α a) :
    (∃ a', OnUpperEnvelope (expReward M) M.cost α' a') ∧
      ∀ a', OnUpperEnvelope (expReward M) M.cost α' a' →
        a' = a ∨ (expReward M a < expReward M a' ∧ M.cost a < M.cost a' ∧
          welfare M a ≤ welfare M a') := by
  exact ⟨Lemma1.exists_onUpperEnvelope_of_le hM.expReward_nonneg hαα'.le ha,
    fun _ ha' => Lemma1.onUpperEnvelope_lt hM.noDominatedActions hαα' hα' ha ha'⟩

end

end LinearContractTheory
