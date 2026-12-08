/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims

/-!
# main.tex Prop 13: what carries over at a fixed curvature (§4)

Source: main.tex §4, Proposition 13 (a)–(f); (d) is merged with the port of DRT Prop 2 (PORTING #36,
group G3); with the companion `prop_carry_e_pos` (fix pass 2, not in main.tex).
Blueprint: `blueprint/curved/PropCarry.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_carry_a`: not flagged (main.tex's claim).
* `prop_carry_b`: not flagged (main.tex's claim).
* `prop_carry_c`: not flagged (main.tex's claim).
* `prop_carry_d`: not flagged (main.tex's claim).
* `prop_carry_e`: **suspect**, the first conjunct only, under the strict reading: probably false
  (see the `-- SUSPECT` comment).
* `prop_carry_e_pos`: true (companion/variant table; auditors' analysis).
* `prop_carry_f`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropCarry

/-! ### Helpers for the refutation of `prop_carry_e` (strict reading)

Ported from auditor B (`blueprint/curved/audit/lean/B_Refute2.lean`). -/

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

/-- The only action is a best response to every contract. -/
theorem unit_br (w : Unit → ℝ) : unitModel.BestResponse w () := fun j => by
  rw [Subsingleton.elim j ()]

end PropCarry

/-- **main.tex Prop 13(a) (envelope geometry).** For fixed `λ`, the agent's indirect utility
`V_λ(α) = max_a (α Φ_a(λ) − c_a)` is convex, piecewise linear and non-decreasing in `α ≥ 0` (it is
by definition the upper envelope of the lines of slope `Φ_a(λ)` and intercept `−c_a`). Action `a`
is `λ`-implementable iff its line touches the envelope at some `α ≥ 0`, iff `(Φ_a(λ), c_a)` lies on
the increasing part of the lower convex hull of the points `{(Φ_k(λ), c_k)}`.

"Piecewise linear" is the standard notion with finitely many pieces: there is a finite set `B` of
breakpoints such that `V_λ` is affine (`α ↦ s α + d`) on every interval `[u, v] ⊆ [0, ∞)` whose
interior `(u, v)` contains no breakpoint, i.e. on the closure of each gap between consecutive
breakpoints (and on the unbounded last piece, through all its bounded subintervals). It is not
encoded as "a maximum of finitely many affine functions", which is `V_λ`'s definition and would
make the conjunct trivial. -/
def prop_carry_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    ConvexOn ℝ (Set.Ici 0) (fun α => agentValue M α lam) ∧
    (∃ B : Finset ℝ, ∀ u v : ℝ, 0 ≤ u → u < v → (∀ b ∈ B, b ∉ Set.Ioo u v) →
      ∃ s d : ℝ, ∀ α ∈ Set.Icc u v, agentValue M α lam = s * α + d) ∧
    MonotoneOn (fun α => agentValue M α lam) (Set.Ici 0) ∧
    ∀ a : A,
      (lam ∈ curvatureSet M a ↔
        ∃ α : ℝ, 0 ≤ α ∧ α * expTransfer M lam a - M.cost a = agentValue M α lam) ∧
      (lam ∈ curvatureSet M a ↔
        OnLowerHullIncreasing (fun k => (expTransfer M lam k, M.cost k)) a)

theorem prop_carry_a_verdict : prop_carry_a := by
  sorry

/-- **main.tex Prop 13(b) (breakpoints).** If the `λ`-implementable actions are
`i_1, …, i_N` (here `e 0, …, e (N − 1)`) in order of increasing slope `Φ(λ)`, action `i_q` is
chosen exactly for `α ∈ [α_q, α_{q+1}]`, where
`α_q = (c_{i_q} − c_{i_{q−1}})/(Φ_{i_q}(λ) − Φ_{i_{q−1}}(λ))`, `α_1 = 0` and `α_{N+1} = ∞`.

"Chosen" is read as "is a best response", as in (a): the intervals are closed, which holds only
without tie-breaking (with ties broken for the principal, a breakpoint belongs to one action; that
version is the port of DRT Cor 1). -/
def prop_carry_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (N : ℕ) (e : ℕ → A),
      StrictMonoOn (fun q => expTransfer M lam (e q)) (Set.Iio N) →
      e '' Set.Iio N = {a | lam ∈ curvatureSet M a} →
      ∀ q < N, ∀ α : ℝ, 0 ≤ α →
        (M.BestResponse (curvedWage M α lam) (e q) ↔
          (if q = 0 then 0 else indiffShareCurved M lam (e (q - 1)) (e q)) ≤ α ∧
            (q + 1 < N → α ≤ indiffShareCurved M lam (e q) (e (q + 1))))

theorem prop_carry_b_verdict : prop_carry_b := by
  sorry

/-- **main.tex Prop 13(c) (monotonicity in `α`).** As `α` increases, the chosen action has
non-decreasing `Φ_a(λ)`, cost `c_a`, expected transfer `α Φ_a(λ)` and agent utility. Stated for
every best response at `α` and at `α' > α` (so for every tie-breaking rule). -/
def prop_carry_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      M.BestResponse (curvedWage M α lam) a → M.BestResponse (curvedWage M α' lam) a' →
        expTransfer M lam a ≤ expTransfer M lam a' ∧ M.cost a ≤ M.cost a' ∧
          α * expTransfer M lam a ≤ α' * expTransfer M lam a' ∧
          M.agentUtility (curvedWage M α lam) a ≤ M.agentUtility (curvedWage M α' lam) a'

theorem prop_carry_c_verdict : prop_carry_c := by
  sorry

open Classical in
/-- **main.tex Prop 13(d) (mixture characterisation); merged with the port of DRT Prop 2**
(PORTING #36, group G3; orchestrator decision 9: stated once, citing both). Action `a` is *not*
`λ`-implementable iff some mixture `q` of the other actions has `∑ q_k Φ_k(λ) ≥ Φ_a(λ)` and
`∑ q_k c_k < c_a`. In DRT Prop 2, "the same distribution" becomes "a `Φ_λ`-dominating one".

Stated without hypotheses, like DRT Prop 2 (PORTING: "hypothesis-free"); under `IsSetting` it is
main.tex's (d). -/
def prop_carry_d : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam : ℝ) (a : A),
    lam ∉ curvatureSet M a ↔
      ∃ μ : StdSimplex ℝ {j : A // j ≠ a},
        expTransfer M lam a ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
          expectedUtility (fun j => M.cost j.val) μ < M.cost a

theorem prop_carry_d_verdict : prop_carry_d := by
  sorry

-- SUSPECT (the first conjunct only, under the strict reading): false for an action with
-- `R_a = 0` (its reward is `0` surely; possible under `IsSetting`, e.g. a zero-cost action with no
-- reward, which is a best response on a nondegenerate interval `[0, α_1]`): then `Φ_a ≡ 0` and
-- `U_P ≡ 0` is constant in `α`, not strictly decreasing (auditor B, round 1, S2). True whenever
-- `R_a > 0`: see `prop_carry_e_pos`.
/-- **main.tex Prop 13(e) (optimal `α`).** For each `λ`-implementable action, the principal's
utility `R_a − α Φ_a(λ)` is decreasing in `α` on the interval where `a` is a best response, so the
optimal `α` is one of the (at most `n`) breakpoints: some least share `α` making some action a best
response attains the best payoff `CURat M λ` of curvature `λ`. (The running time `O(nm + n log n)`
is not stated.) "Decreasing" is read as strictly decreasing (fix pass 2, reading convention). -/
def prop_carry_e : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ a : A, lam ∈ curvatureSet M a →
      StrictAntiOn (fun α => expReward M a - α * expTransfer M lam a)
        {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a}) ∧
    ∃ a : A, lam ∈ curvatureSet M a ∧
      payoff M (curvedWage M (minCurvedShare M lam a) lam) = CURat M lam

theorem prop_carry_e_verdict : ¬ prop_carry_e := by
  -- Witness (auditor B): one action whose reward is `0` surely (`IsSetting` holds), `λ = 0`.
  -- It is a best response for every `α ≥ 0`, and `U_P = R − αΦ ≡ 0` there, so it is not
  -- strictly decreasing on `{0, 1}`.
  intro h
  have h1 := (h PropCarry.unitModel PropCarry.unitModel_setting 0).1 ()
    ⟨0, le_rfl, PropCarry.unit_br _⟩
  have := h1 ⟨le_rfl, PropCarry.unit_br _⟩ ⟨zero_le_one, PropCarry.unit_br _⟩ zero_lt_one
  simp only [PropCarry.unit_expTransfer, PropCarry.unit_expReward, mul_zero, sub_zero] at this
  exact lt_irrefl _ this

/-- **Companion (repaired variant) of `prop_carry_e`; not in main.tex.** As `prop_carry_e` (strict
reading), with the added hypothesis `0 < R_a` in the first conjunct. It excludes the degenerate
counterexample to the strict reading (auditor B, round 1, S2): an action with `R_a = 0`, whose
`U_P ≡ 0` is constant on its best-response interval. -/
def prop_carry_e_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ a : A, 0 < expReward M a → lam ∈ curvatureSet M a →
      StrictAntiOn (fun α => expReward M a - α * expTransfer M lam a)
        {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a}) ∧
    ∃ a : A, lam ∈ curvatureSet M a ∧
      payoff M (curvedWage M (minCurvedShare M lam a) lam) = CURat M lam

theorem prop_carry_e_pos_verdict : prop_carry_e_pos := by
  sorry

/-- **main.tex Prop 13(f) (always-implementable actions).** A zero-cost action maximizing
`Φ_a(λ)` among zero-cost actions is `λ`-implementable, and so is the cheapest action among those
maximizing `Φ_a(λ)`. -/
def prop_carry_f : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ z : A, M.cost z = 0 → (∀ k, M.cost k = 0 → expTransfer M lam k ≤ expTransfer M lam z) →
      lam ∈ curvatureSet M z) ∧
    ∀ a : A, (∀ k, expTransfer M lam k ≤ expTransfer M lam a) →
      (∀ k, expTransfer M lam k = expTransfer M lam a → M.cost a ≤ M.cost k) →
        lam ∈ curvatureSet M a

theorem prop_carry_f_verdict : prop_carry_f := by
  sorry

end CurvedContracts
