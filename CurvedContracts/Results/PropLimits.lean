/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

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

end PropLimits

/-- **main.tex Prop 4(a) (limiting contracts).** For fixed `β ≥ 0`, as `λ → 0`,
`t_j(β, λ) → β x_j` (the linear contract). -/
def prop_limits_a : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => β * curvedTransform lam (x j)) (𝓝 0) (𝓝 (β * x j))

theorem prop_limits_a_verdict : prop_limits_a := by
  sorry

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
  sorry

/-- **main.tex Prop 4(c).** For fixed `β ≥ 0`, as `λ → −∞` with `α = β |λ|`,
`t_j → β 1[x_j > 0]` (a flat bonus for any non-zero outcome). -/
def prop_limits_c : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => (β * |lam|) * curvedTransform lam (x j)) atBot
      (𝓝 (if 0 < x j then β else 0))

theorem prop_limits_c_verdict : prop_limits_c := by
  sorry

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
  sorry

end CurvedContracts
