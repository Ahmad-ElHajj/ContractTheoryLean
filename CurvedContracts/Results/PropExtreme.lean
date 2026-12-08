/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims

/-!
# main.tex Prop 10: extreme curvatures (§3)

Source: main.tex §3, Proposition 10; with the companion `prop_extreme_top_pos` (fix pass 2, not in
main.tex).
Blueprint: `blueprint/curved/PropExtreme.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_extreme_top`: **suspect**: probably false (see the `-- SUSPECT` comment).
* `prop_extreme_top_pos`: true (companion/variant table; auditors' analysis).
* `prop_extreme_bottom`: not flagged (main.tex's claim).
* `prop_extreme_ranking`: not flagged (main.tex's claim).
* `prop_extreme_positive`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropExtreme

/-! ### Helpers for the refutation of `prop_extreme_top`

Ported from auditor B (`blueprint/curved/audit/lean/B_Refute1.lean`). -/

/-- One action, one outcome, reward `0`, cost `0`. -/
noncomputable def unitModel : Model Unit Unit where
  law _ := StdSimplex.single ()
  cost _ := 0
  cost_nonneg _ := le_rfl
  reward _ := 0

theorem unitModel_setting : IsSetting unitModel := by
  refine ⟨fun _ => le_rfl, ⟨fun _ _ _ => Subsingleton.elim _ _, fun a a' h => ?_⟩,
    ⟨(), fun _ => le_rfl, fun _ _ => Subsingleton.elim _ _⟩, ⟨(), rfl⟩⟩
  exact absurd h (by rw [Subsingleton.elim a a']; exact lt_irrefl _)

theorem curvedTransform_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

theorem unit_payment (t : Unit → ℝ) : unitModel.payment t () = t () :=
  payment_eq_of_law_eq_single rfl t

theorem unit_expTransfer (lam : ℝ) : expTransfer unitModel lam () = 0 := by
  rw [expTransfer, unit_payment]; exact curvedTransform_zero_right lam

theorem unit_topReward : topReward unitModel () = 0 := by
  unfold topReward
  have hne : ({j | 0 < (unitModel.law ()).weights j} : Set Unit).Nonempty :=
    ⟨(), by simp [unitModel]⟩
  have : (unitModel.reward '' {j | 0 < (unitModel.law ()).weights j}) = {0} :=
    hne.image_const 0
  rw [this, csSup_singleton]

theorem unit_topProb : topProb unitModel () = 1 := by
  unfold topProb
  rw [unit_topReward]
  simp [unitModel]

end PropExtreme

-- SUSPECT: false for an action whose reward is `0` surely (`x̄_a = 0`, `p̄_a = 1`; possible under
-- `IsSetting`, e.g. a zero-cost action with no reward): then `Φ_a ≡ 0`, while
-- `p̄_a e^{λ x̄_a}/λ = 1/λ`, and `0 ∼ 1/λ` fails. True whenever `x̄_a > 0`.
/-- **main.tex Prop 10 (extreme curvatures), `λ → +∞`.** `Φ_a(λ) ∼ p̄_a e^{λ x̄_a}/λ`, where `x̄_a`
is the largest reward in the support of `F_a` and `p̄_a` its probability. -/
def prop_extreme_top : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    IsEquivalent atTop (fun l => expTransfer M l a)
      (fun l => topProb M a * Real.exp (l * topReward M a) / l)

theorem prop_extreme_top_verdict : ¬ prop_extreme_top := by
  -- Witness (auditor B): one action whose reward is `0` surely (`IsSetting` holds). Then
  -- `Φ ≡ 0`, `x̄ = 0`, `p̄ = 1`, and `0 ∼ 1/λ` fails.
  intro h
  have h1 := h PropExtreme.unitModel PropExtreme.unitModel_setting ()
  simp only [PropExtreme.unit_expTransfer, PropExtreme.unit_topProb, PropExtreme.unit_topReward,
    mul_zero, Real.exp_zero, one_mul] at h1
  have h2 := isEquivalent_zero_iff_eventually_zero.1 h1.symm
  obtain ⟨l, hl⟩ := (h2.and (eventually_gt_atTop (0 : ℝ))).exists
  exact one_div_ne_zero hl.2.ne' hl.1

/-- **Companion (repaired variant) of `prop_extreme_top`; not in main.tex.** As
`prop_extreme_top`, for the actions whose top reward is positive (`0 < x̄_a`). It excludes the
counterexample of auditors B, D and E (round 1, F3): an action whose reward is `0` surely, where
`Φ_a ≡ 0` while `p̄_a e^{λ x̄_a}/λ = 1/λ`. -/
def prop_extreme_top_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < topReward M a →
      IsEquivalent atTop (fun l => expTransfer M l a)
        (fun l => topProb M a * Real.exp (l * topReward M a) / l)

theorem prop_extreme_top_pos_verdict : prop_extreme_top_pos := by
  sorry

/-- **main.tex Prop 10, `λ → −∞`.** `Φ_a(λ) = (1 − p̲_a e^{−|λ| x̲_a}(1 + o(1)))/|λ|`, where `x̲_a`
is the smallest reward in the support of `F_a` and `p̲_a` its probability. Equivalently (since
`p̲_a e^{−|λ| x̲_a} > 0`), `1 − |λ| Φ_a(λ) ∼ p̲_a e^{−|λ| x̲_a}`. -/
def prop_extreme_bottom : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    IsEquivalent atBot (fun l => 1 - |l| * expTransfer M l a)
      (fun l => bottomProb M a * Real.exp (-(|l| * bottomReward M a)))

theorem prop_extreme_bottom_verdict : prop_extreme_bottom := by
  sorry

/-- **main.tex Prop 10, rankings.** For large `λ` actions are ranked lexicographically by
`(x̄_a, p̄_a)`, and for very negative `λ` by `(x̲_a, −p̲_a)`: if `a` is lexicographically larger
than `b`, then eventually `Φ_b(λ) < Φ_a(λ)`. -/
def prop_extreme_ranking : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a b : A,
    ((topReward M b < topReward M a ∨
        (topReward M b = topReward M a ∧ topProb M b < topProb M a)) →
      ∀ᶠ l in atTop, expTransfer M l b < expTransfer M l a) ∧
    ((bottomReward M b < bottomReward M a ∨
        (bottomReward M b = bottomReward M a ∧ bottomProb M a < bottomProb M b)) →
      ∀ᶠ l in atBot, expTransfer M l b < expTransfer M l a)

theorem prop_extreme_ranking_verdict : prop_extreme_ranking := by
  sorry

/-- **main.tex Prop 10, last sentence.** If all rewards are positive, then `|λ| Φ_a(λ) → 1` as
`λ → −∞` for every `a`, and "the `α` needed for any incentive constraint, and with it the
payment, blows up": for actions `k`, `i` with `c_k < c_i` and every bound `C`, eventually (as
`λ → −∞`) every `α ≥ 0` satisfying the constraint "`i` against `k`" has `α ≥ C` and pays
`α Φ_i(λ) ≥ C`. -/
def prop_extreme_positive : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → (∀ j, 0 < M.reward j) →
    (∀ a : A, Tendsto (fun l => |l| * expTransfer M l a) atBot (𝓝 1)) ∧
    ∀ i k : A, M.cost k < M.cost i → ∀ C : ℝ, ∀ᶠ l in atBot, ∀ α : ℝ, 0 ≤ α →
      α * expTransfer M l k - M.cost k ≤ α * expTransfer M l i - M.cost i →
        C ≤ α ∧ C ≤ α * expTransfer M l i

theorem prop_extreme_positive_verdict : prop_extreme_positive := by
  sorry

end CurvedContracts
