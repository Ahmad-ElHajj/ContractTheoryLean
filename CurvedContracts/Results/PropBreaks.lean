/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims

/-!
# main.tex Prop 14: what breaks at a fixed curvature (§4)

Source: main.tex §4, Proposition 14 (a)–(e); with the companion `prop_breaks_a_pos` (fix pass 2) and
the contrast claim `contrast_breaks_c` (user decision; neither is in main.tex).
Blueprint: `blueprint/curved/PropBreaks.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_breaks_a`: **suspect**: probably false (see the `-- SUSPECT` comment).
* `prop_breaks_a_pos`: true (companion/variant table; auditors' analysis).
* `prop_breaks_b`: not flagged (main.tex's claim).
* `prop_breaks_b_wlog`: not flagged (main.tex's claim).
* `prop_breaks_b_exceed`: not flagged (main.tex's claim).
* `prop_breaks_c_monotone`: not flagged (main.tex's claim).
* `prop_breaks_c`: not flagged (main.tex's claim).
* `contrast_breaks_c`: not flagged (contrast claim, user decision).
* `prop_breaks_d`: not flagged (main.tex's claim).
* `prop_breaks_e`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropBreaks

/-! ### Helpers for the refutation of `prop_breaks_a`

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

theorem unit_expReward : expReward unitModel () = 0 := unit_payment _

end PropBreaks

-- SUSPECT: false for an action with `R_a = 0` (its reward is `0` surely; possible under
-- `IsSetting`): then `Φ_a ≡ 0` and `U_P ≡ 0` is constant in `λ`. Prop 7 assumes `R_a > 0`; this
-- claim does not.
/-- **main.tex Prop 14(a) (`U_P ≠ (1 − α) R_a`).** For a fixed action and `α > 0`,
`U_P = R_a − α Φ_a(λ)` is strictly decreasing in `λ`. -/
def prop_breaks_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (α : ℝ), 0 < α → StrictAnti (fun lam => expReward M a - α * expTransfer M lam a)

theorem prop_breaks_a_verdict : ¬ prop_breaks_a := by
  -- Witness (auditor B): one action whose reward is `0` surely (`IsSetting` holds), `α = 1`.
  -- Then `R = 0` and `Φ ≡ 0`, so `U_P ≡ 0` is constant in `λ`.
  intro h
  have := h PropBreaks.unitModel PropBreaks.unitModel_setting () 1 one_pos
    (show (0 : ℝ) < 1 from one_pos)
  simp only [PropBreaks.unit_expTransfer, PropBreaks.unit_expReward] at this
  exact lt_irrefl _ this

/-- **Companion (repaired variant) of `prop_breaks_a`; not in main.tex.** As `prop_breaks_a`, with
the added hypothesis `0 < R_a` (the one Prop 7 makes). It excludes the counterexample of auditors
B, D and E (round 1, F4): an action with `R_a = 0`, where `Φ_a ≡ 0` and `U_P ≡ 0` is constant. -/
def prop_breaks_a_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (α : ℝ), 0 < expReward M a → 0 < α →
      StrictAnti (fun lam => expReward M a - α * expTransfer M lam a)

theorem prop_breaks_a_pos_verdict : prop_breaks_a_pos := by
  sorry

/-- **main.tex Prop 14(b), bounds.** `U_P ≥ 0` iff `α ≤ R_a/Φ_a(λ)`; for `λ ≥ 0` this bound is
`≤ 1`, and for `λ < 0` it exceeds `1`. Assumes `R_a > 0`, which rules out the junk ratio `0/0`
(`R_a = 0` iff `Φ_a ≡ 0`). -/
def prop_breaks_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (lam : ℝ), 0 < expReward M a →
      (∀ α : ℝ, 0 ≤ α →
        (0 ≤ expReward M a - α * expTransfer M lam a ↔
          α ≤ expReward M a / expTransfer M lam a)) ∧
      (0 ≤ lam → expReward M a / expTransfer M lam a ≤ 1) ∧
      (lam < 0 → 1 < expReward M a / expTransfer M lam a)

theorem prop_breaks_b_verdict : prop_breaks_b := by
  sorry

/-- **main.tex Prop 14(b), `λ ≥ 0`.** "`α ∈ [0, 1]` is still without loss": for `λ ≥ 0` the best
payoff of curvature `λ` is the supremum over `α ∈ [0, 1]`. -/
def prop_breaks_b_wlog : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ, 0 ≤ lam →
    CURat M lam = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)}

theorem prop_breaks_b_wlog_verdict : prop_breaks_b_wlog := by
  sorry

/-- **main.tex Prop 14(b), `λ < 0`.** "Optimal contracts can have `α > 1`": some setting and some
`λ < 0` have an optimal `α > 1` for curvature `λ`, strictly better than every `α ∈ [0, 1]`. -/
def prop_breaks_b_exceed : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧
    ∃ lam : ℝ, lam < 0 ∧ ∃ α : ℝ, 1 < α ∧ payoff M (curvedWage M α lam) = CURat M lam ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, payoff M (curvedWage M β lam) < CURat M lam

theorem prop_breaks_b_exceed_verdict : prop_breaks_b_exceed := by
  sorry

/-- **main.tex Prop 14(c), first two sentences** (weak setting: A2, A3, no A1; user decision).
"In a linear contract a larger `α` induces an action with larger `R_a`. For `λ ≠ 0` it induces a
larger `Φ_a(λ)`." -/
def prop_breaks_c_monotone : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M →
    (∀ (α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (linearWage M α) a → Implements M (linearWage M α') a' →
        expReward M a ≤ expReward M a') ∧
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (curvedWage M α lam) a → Implements M (curvedWage M α' lam) a' →
        expTransfer M lam a ≤ expTransfer M lam a'

theorem prop_breaks_c_monotone_verdict : prop_breaks_c_monotone := by
  sorry

/-- **main.tex Prop 14(c) (expected reward is not monotone in `α`)** (weak setting: A2, A3, no A1;
user decision). The larger `Φ_a(λ)` "may come with a *smaller* `R_a` and smaller welfare
(Example 37): with `λ > 0` raising the commission can push the agent into lower-mean gambles":
some weak setting, `λ > 0` and `α < α'` have implemented actions `a` at `α` and `a'` at `α'` with
`R_{a'} < R_a` and `W_{a'} < W_a`. -/
def prop_breaks_c : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsWeakSetting M ∧
    ∃ (lam α α' : ℝ) (a a' : Fin n), 0 < lam ∧ 0 ≤ α ∧ α < α' ∧
      Implements M (curvedWage M α lam) a ∧ Implements M (curvedWage M α' lam) a' ∧
      expReward M a' < expReward M a ∧ welfare M a' < welfare M a

theorem prop_breaks_c_verdict : prop_breaks_c := by
  sorry

/-- **Contrast (not in main.tex) with Prop 14(c)** (user decision). Under A1–A3, for a fixed
curvature `λ`, the expected reward of the implemented action is non-decreasing in `α`: the
positive dual of `prop_breaks_c`, which A1 rules out. -/
def contrast_breaks_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (curvedWage M α lam) a → Implements M (curvedWage M α' lam) a' →
        expReward M a ≤ expReward M a'

theorem contrast_breaks_c_verdict : contrast_breaks_c := by
  sorry

/-- **main.tex Prop 14(d).** "Ex-post affordability `t_j ≤ x_j` can fail": a curved contract with
`α ≤ 1` (the linear-contract range, where it always holds) can pay more than the reward. -/
def prop_breaks_d : Prop :=
  ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ lam y : ℝ, 0 ≤ y ∧ y < α * curvedTransform lam y

theorem prop_breaks_d_verdict : prop_breaks_d := by
  sorry

/-- **main.tex Prop 14(e) (shift invariance).** Adding a constant `s` to all rewards leaves the
linearly implementable set unchanged and adds `α s` to the payment of the linear contract `α`. For
curved contracts the `λ`-implementable set is also unchanged, but the implementing `α` is
multiplied by `e^{−λs}`. ("Linearly implementable" is main.tex's `0 ∈ Λ_a`.) -/
def prop_breaks_e : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ s : ℝ,
    (∀ a : A, 0 ∈ curvatureSet (shiftedModel M s) a ↔ 0 ∈ curvatureSet M a) ∧
    (∀ (α : ℝ) (a : A),
      (shiftedModel M s).payment (linearWage (shiftedModel M s) α) a =
        M.payment (linearWage M α) a + α * s) ∧
    (∀ (lam : ℝ) (a : A), lam ∈ curvatureSet (shiftedModel M s) a ↔ lam ∈ curvatureSet M a) ∧
    ∀ (α lam : ℝ) (a : A),
      M.BestResponse (curvedWage M α lam) a ↔
        (shiftedModel M s).BestResponse
          (curvedWage (shiftedModel M s) (α * Real.exp (-(lam * s))) lam) a

theorem prop_breaks_e_verdict : prop_breaks_e := by
  sorry

end CurvedContracts
