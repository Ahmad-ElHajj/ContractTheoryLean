/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi

/-!
# main.tex Prop 4: limits of the curved family (§2)

Source: main.tex §2, Proposition 4 (a)–(c) and its last sentence; with the companions
`prop_limits_b_pos` and `prop_limits_not_closed_iff` (fix pass 2, not in main.tex).
Blueprint: `blueprint/curved/PropLimits.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_limits_a`: not flagged (main.tex's claim).
* `prop_limits_b`: **suspect**: probably false (see the `-- SUSPECT` comment).
* `prop_limits_b_pos`: true (companion/variant table; auditors' analysis).
* `prop_limits_c`: not flagged (main.tex's claim).
* `prop_limits_not_closed`: **suspect**: probably false (see the `-- SUSPECT` comment).
* `prop_limits_not_closed_iff`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropLimits

/-! ### Helpers for the refutations of `prop_limits_b` and `prop_limits_not_closed`

Ported from auditor B (`blueprint/curved/audit/lean/B_Refute1.lean`). -/

theorem curvedTransform_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

/-- On one outcome with reward `0`, `x_max = 0`. -/
theorem maxReward_unit_zero : maxReward (fun _ : Unit => (0 : ℝ)) = 0 := by
  simp [maxReward]

/-- On one outcome with reward `1`, `x_max = 1`. -/
theorem maxReward_unit_one : maxReward (fun _ : Unit => (1 : ℝ)) = 1 := by
  simp [maxReward]

/-! ### Helpers for the proofs -/

/-- Every reward is at most `x_max`. -/
theorem le_maxReward {O : Type*} [Finite O] (x : O → ℝ) (j : O) : x j ≤ maxReward x :=
  le_ciSup (Set.finite_range x).bddAbove j

/-- On a nonempty finite outcome type, `x_max` is attained. -/
theorem exists_eq_maxReward {O : Type*} [Finite O] [Nonempty O] (x : O → ℝ) :
    ∃ j, x j = maxReward x :=
  exists_eq_ciSup_of_finite

/-- `e^{−λc} → 0` as `λ → +∞`, for `c > 0`. -/
theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun l : ℝ => Real.exp (-(l * c))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)


end PropLimits

/-- **main.tex Prop 4(a) (limiting contracts).** For fixed `β ≥ 0`, as `λ → 0`,
`t_j(β, λ) → β x_j` (the linear contract). -/
def prop_limits_a : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => β * curvedTransform lam (x j)) (𝓝 0) (𝓝 (β * x j))

theorem prop_limits_a_verdict : prop_limits_a := by
  intro O _ x _ β _ j
  exact (tendsto_curvedTransform_zero (x j)).const_mul β

-- SUSPECT: false when every reward is `0` (`x_max = 0`) and `β > 0`: then `t_j = 0` for every
-- `λ`, while the claimed limit at the top outcome is `β`. (main.tex's proof divides out
-- `e^{−λ x_max} → 0`, which needs `x_max > 0`.)
/-- **main.tex Prop 4(b).** For fixed `β ≥ 0`, as `λ → +∞` with `α = β λ e^{−λ x_max}`,
`t_j → β 1[x_j = x_max]` (a bonus only for the top outcome). -/
def prop_limits_b : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => (β * lam * Real.exp (-(lam * maxReward x))) * curvedTransform lam (x j))
      atTop (𝓝 (if x j = maxReward x then β else 0))

theorem prop_limits_b_verdict : ¬ prop_limits_b := by
  -- Witness (auditor B): one outcome, `x ≡ 0`, `β = 1`. Then `t ≡ 0`, but the claimed limit at
  -- the top outcome is `β = 1`.
  intro h
  have h1 := h (O := Unit) (fun _ => 0) (fun _ => le_rfl) 1 zero_le_one ()
  simp only [PropLimits.maxReward_unit_zero, PropLimits.curvedTransform_zero_right, mul_zero,
    ite_true] at h1
  exact absurd (tendsto_nhds_unique tendsto_const_nhds h1) (by norm_num)

/-- **Companion (repaired variant) of `prop_limits_b`; not in main.tex.** As `prop_limits_b`, with
the added hypothesis `0 < x_max` (some reward is positive). It excludes the counterexample of
auditors B, D and E (round 1, F1): one outcome with `x ≡ 0` and `β = 1`, where `t ≡ 0` but the
claimed limit is `β`. main.tex's proof divides out `e^{−λ x_max} → 0`, which needs `x_max > 0`. -/
def prop_limits_b_pos : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → 0 < maxReward x → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => (β * lam * Real.exp (-(lam * maxReward x))) * curvedTransform lam (x j))
      atTop (𝓝 (if x j = maxReward x then β else 0))

theorem prop_limits_b_pos_verdict : prop_limits_b_pos := by
  intro O _ x _ hX β _ j
  set X := maxReward x with hXdef
  have hxj : x j ≤ X := PropLimits.le_maxReward x j
  have heq : ∀ᶠ l in atTop, β * (Real.exp (-(l * (X - x j))) - Real.exp (-(l * X))) =
      (β * l * Real.exp (-(l * X))) * curvedTransform l (x j) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    rw [curvedTransform_of_ne hl.ne']
    have h1 : Real.exp (-(l * (X - x j))) = Real.exp (-(l * X)) * Real.exp (l * x j) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1]
    field_simp
  refine Tendsto.congr' heq ?_
  have h0 := PropLimits.tendsto_exp_neg_mul_atTop hX
  split_ifs with h
  · simp only [h, sub_self, mul_zero, neg_zero, Real.exp_zero]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0 |>.const_mul β
  · have h1 := PropLimits.tendsto_exp_neg_mul_atTop (sub_pos.2 (lt_of_le_of_ne hxj h))
    simpa using (h1.sub h0).const_mul β

/-- **main.tex Prop 4(c).** For fixed `β ≥ 0`, as `λ → −∞` with `α = β |λ|`,
`t_j → β 1[x_j > 0]` (a flat bonus for any non-zero outcome). -/
def prop_limits_c : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => (β * |lam|) * curvedTransform lam (x j)) atBot
      (𝓝 (if 0 < x j then β else 0))

theorem prop_limits_c_verdict : prop_limits_c := by
  intro O _ x hx β _ j
  split_ifs with h
  · have heq : ∀ᶠ l in atBot, β * (1 - Real.exp (l * x j)) =
        (β * |l|) * curvedTransform l (x j) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with l hl
      have hl0 := hl.ne
      rw [curvedTransform_of_ne hl0, abs_of_neg hl]
      field_simp
      ring
    refine Tendsto.congr' heq ?_
    have h0 : Tendsto (fun l : ℝ => Real.exp (l * x j)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const h)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul β
  · have h0 : x j = 0 := le_antisymm (not_lt.1 h) (hx j)
    simp only [h0, curvedTransform_zero_right, mul_zero]
    exact tendsto_const_nhds

-- SUSPECT: false in general. For two outcomes with `x = (0, x_2)`, `x_2 > 0`, both limit
-- contracts are `β x / x_2`, which is linear, hence curved (main.tex Prop 5(a) itself says the
-- curved family is then the closed set `{t_1 = 0, t_2 ≥ 0}`). It also fails when every reward is
-- `0` (the "any success" bonus is then the zero contract) and for an empty outcome type.
/-- **main.tex Prop 4, last sentence.** "The family is *not closed*: (b) and (c) are not curved
contracts." Read literally, for every nonnegative reward vector and every `β > 0` (for `β = 0`
both limits are the zero contract, which is curved). -/
def prop_limits_not_closed : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 < β →
    (fun j => if x j = maxReward x then β else 0) ∉ curvedContractSet x ∧
      (fun j => if 0 < x j then β else 0) ∉ curvedContractSet x

theorem prop_limits_not_closed_verdict : ¬ prop_limits_not_closed := by
  -- Witness (auditor B): one outcome with reward `1`, `β = 1`. The top-outcome bonus is the
  -- constant `1 = 1 · φ_0(1)`, a linear (hence curved) contract.
  intro h
  have h1 := (h (O := Unit) (fun _ => 1) (fun _ => zero_le_one) 1 one_pos).1
  apply h1
  refine ⟨1, 0, zero_le_one, ?_⟩
  funext j
  simp [PropLimits.maxReward_unit_one, curvedTransform]

/-- **Companion (repaired variant) of `prop_limits_not_closed`; not in main.tex.** The exact truth
condition (auditors B and E, round 1, F2): for `β > 0` and a nonempty outcome type, neither limit
contract (the top-outcome bonus of Prop 4(b), the any-success bonus of Prop 4(c)) is curved
**iff** `x` takes at least two distinct positive values. The original's universal claim fails for
`x = (0, x_2)` (both limits are linear) and for `x ≡ 0` (the any-success bonus is the zero
contract). The added `[Nonempty O]` excludes the empty outcome type (where both limits are the
empty function, which is curved, and the condition fails, so the iff would hold anyway). -/
def prop_limits_not_closed_iff : Prop :=
  ∀ {O : Type} [Fintype O] [Nonempty O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 < β →
    ((fun j => if x j = maxReward x then β else 0) ∉ curvedContractSet x ∧
        (fun j => if 0 < x j then β else 0) ∉ curvedContractSet x ↔
      ∃ j j', 0 < x j ∧ 0 < x j' ∧ x j ≠ x j')

theorem prop_limits_not_closed_iff_verdict : prop_limits_not_closed_iff := by
  intro O _ _ x hx β hβ
  constructor
  · -- (⇒) by contraposition: if all positive rewards are equal, one limit is curved.
    intro ⟨hT, hS⟩
    by_contra hno
    push Not at hno
    by_cases hpos : ∃ j₀, 0 < x j₀
    · obtain ⟨j₀, hj₀⟩ := hpos
      have hval : ∀ j, x j = 0 ∨ x j = x j₀ := by
        intro j
        rcases (hx j).lt_or_eq with h | h
        · exact Or.inr (hno j j₀ h hj₀)
        · exact Or.inl h.symm
      have hmax : maxReward x = x j₀ := by
        refine le_antisymm (ciSup_le fun j => ?_) (PropLimits.le_maxReward x j₀)
        rcases hval j with h | h
        · rw [h]; exact hj₀.le
        · exact h.le
      apply hT
      refine ⟨β / x j₀, 0, div_nonneg hβ.le hj₀.le, ?_⟩
      funext j
      rw [curvedTransform_zero_left, hmax]
      rcases hval j with h | h
      · rw [h, ite_eq_right hj₀.ne, mul_zero]
      · rw [h, ite_eq_left rfl, div_mul_cancel₀ _ hj₀.ne']
    · push Not at hpos
      apply hS
      refine ⟨0, 0, le_rfl, ?_⟩
      funext j
      rw [ite_eq_right (not_lt.2 (hpos j)), zero_mul]
  · -- (⇐) two distinct positive rewards.
    rintro ⟨j, j', hj, hj', hne⟩
    constructor
    · rintro ⟨α, lam, hα, hT⟩
      obtain ⟨i, hi⟩ := PropLimits.exists_eq_maxReward x
      -- the smaller of `x j`, `x j'` is not the maximum
      have : ∃ v, 0 < x v ∧ x v ≠ maxReward x := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨j, hj, (h.trans_le (PropLimits.le_maxReward x j')).ne⟩
        · exact ⟨j', hj', (h.trans_le (PropLimits.le_maxReward x j)).ne⟩
      obtain ⟨v, hv, hvne⟩ := this
      have h1 := congrFun hT v
      simp only [ite_eq_right hvne] at h1
      have hα0 : α = 0 := by
        rcases (mul_eq_zero.1 h1.symm) with h | h
        · exact h
        · exact absurd h (curvedTransform_pos hv).ne'
      have h2 := congrFun hT i
      simp only [ite_eq_left hi, hα0, zero_mul] at h2
      exact hβ.ne' h2
    · rintro ⟨α, lam, hα, hS⟩
      have h1 := congrFun hS j
      have h2 := congrFun hS j'
      simp only [ite_eq_left hj, ite_eq_left hj'] at h1 h2
      have hα0 : α ≠ 0 := by
        rintro rfl
        simp only [zero_mul] at h1
        exact hβ.ne' h1
      have : curvedTransform lam (x j) = curvedTransform lam (x j') :=
        mul_left_cancel₀ hα0 (h1.symm.trans h2)
      exact hne ((strictMono_curvedTransform lam).injective this)

end CurvedContracts
