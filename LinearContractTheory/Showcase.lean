/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import Domains.Economics.HiddenAction
public import Domains.Economics.BinaryContracts
public import Domains.Economics.ImplementableAction
public import Domains.Economics.MinimumAgencyPayment
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

/-!
# Showcase: *Simple versus Optimal Contracts*

P. Dütting, T. Roughgarden, I. Talgam-Cohen, *Simple versus Optimal Contracts*, EC 2019,
arXiv:1808.03713v3 (**DRT**). This file states the claims of DRT in Lean, with proofs left as
`sorry`. It contains only the statements and the definitions they need, ordered as in the paper
(except that the two examples of §1 come last, since they use later notions).

The principal-agent model of DRT §2 is atlas-lean's hidden-action model (vendored in
`vendor/atlas-lean`):

| DRT §2                                 | Lean                                                  |
|----------------------------------------|-------------------------------------------------------|
| setting with actions `A`, outcomes `Ω` | `M : Model A O`                                       |
| distribution `F_a`, cost `c_a`         | `M.law a : StdSimplex ℝ O`, `M.cost a`                |
| reward `x_j`                           | `M.reward j`                                          |
| expected payment `T_a`                 | `M.payment t a`                                       |
| principal's payoff `R_a − T_a`         | `M.profit t a`                                        |
| limited liability `t ≥ 0`              | `Model.LimitedLiability t`                            |
| IC, IR, tie-breaking for the principal | `M.Selected t a`, `M.Participates 0 t a`              |
| linear contract `t_j = α x_j`          | `linearWage M α`                                      |
| implementable up to tie-breaking       | `M.WeaklyImplementable a`                             |
| min-payment contract for `a` (LP (11)) | `M.IsMinPay 0 t a` (up to tie-breaking)               |

## Conventions

* **Outcome order.** Where outcomes are ordered (MLRP, monotone contracts, stochastic dominance,
  "the highest outcome"), the order on `O` is DRT's outcome index, which DRT sort by increasing
  reward. Statements that depend on this tie the order to the rewards through `IsOrderedSetting`
  (DRT's normalized setting: sorted rewards, every outcome reachable) or `IsMLRPSetting`.
* **Indices.** DRT index actions from 1; enumerations here (`IsLinImplEnum`) are 0-indexed, so
  DRT's `a_i` is `e (i - 1)`.
* **Refusal.** If the agent accepts no action, the principal's payoff is `0` (DRT leave it
  implicit). Under A3 this never happens for limited-liability contracts
  (`exists_implements_of_limitedLiability`).
* **Ratios.** "The multiplicative loss is at most / at least `k`" is stated without division:
  `OPT ≤ k · ALG`, resp. `0 < ALG ∧ k · ALG ≤ OPT`. Asymptotic claims (`n − ε`, `O(log H)`,
  `Ω(log C)`) are stated with explicit constants, quantified over `ε > 0` where DRT take a limit.

## Where the statements depart from the letter of DRT

Each is explained in the docstring of the declaration.

* `lemma1`: DRT claim strict inequalities between `u(α)` and `u(α')` even when they coincide;
  the statement allows `u(α) = u(α')`.
* `theorem5`, `corollary7`: DRT normalize all costs into `[1, C)`, which contradicts A3 and the
  construction of Corollary 7 (`c_1 = 0`). Here A3 is dropped for these two results, and
  Corollary 7's constant `n/2` becomes `(n − 1)/2`.
* `theorem7`: DRT say "at least `n`"; their proof gives `n − ε` for every `ε > 0` (and Theorem 2
  caps the ratio at `n`). The statement is the `n − ε` version.
* `AmbiguousSetting.IsAmbiguous`: outcome rewards are distinct (DRT's §4 proof assumes
  `0 = x_1 < ⋯ < x_m`, while §2 allows ties).
* `corollary6`, `corollary7`: "`n = log H`" is read as `n = ⌈log₂ H⌉` (Corollary 6, matching
  DRT's `⌈log H⌉` buckets) and `n = ⌊log₂(2C)⌋` (Corollary 7, where the floor is needed).
* `example1`: DRT give the optimal contract numerically; it is stated exactly.

## Not included

* The proof-internal Claims 1–7 and Lemma 8 (steps of the proofs of Lemma 3 and Theorems 3–5).
* Definitions 3–4 and Proposition 4 (repeats of Definitions 1–2 and Proposition 1).
* Footnote 9 (a setting with `m = 2` outcomes cannot be ambiguous) and footnote 10 (without
  A4, the robust contract is `t_j = α (x_j − x_1)`), which are remarks without proof.
* The §6 remark that a debt contract achieves a `1/(n−1)`-approximation "by Proposition 8". It
  is false in general: with `x = (0, 1, 2)`, `F₁ = (1/2, 0, 1/2)`, `c₁ = 0`,
  `F₂ = (0, 1/2, 1/2)`, `c₂ = 1/4`, `OPT = 5/4` but every monotone contract (so every debt
  contract) earns at most `1`.
* Footnote 3 (without limited liability the principal extracts the full welfare) and the
  one-line facts that linear and affine contracts are monotone.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

variable {A O : Type*}

/-! ## §2 The model -/

/-! ### Standing assumptions

They are stated for expected rewards `R` and costs `c`, so that they apply both to settings and
to ambiguous settings, where only `R` is known. -/

/-- **A1** (no dominated actions): distinct actions have distinct expected rewards, and a higher
expected reward costs more. -/
def NoDominatedActions (R c : A → ℝ) : Prop :=
  Function.Injective R ∧ ∀ a a', R a < R a' → c a < c a'

/-- **A2**: a unique action maximizes the welfare `R a − c a`. -/
def UniqueWelfareMaximizer (R c : A → ℝ) : Prop :=
  ∃! a, ∀ a', R a' - c a' ≤ R a - c a

/-- **A3**: some action has zero cost. -/
def HasZeroCostAction (c : A → ℝ) : Prop :=
  ∃ a, c a = 0

/-- **A4** (for ambiguous settings): some outcome has reward `0`, i.e. `x_1 = 0`. -/
def HasZeroRewardOutcome (x : O → ℝ) : Prop :=
  ∃ j, x j = 0

/-- Assumptions A1–A3. DRT remark that their §§4–5 results do not need A1; we keep it because
the paper's proofs use it. -/
def StandardAssumptions (R c : A → ℝ) : Prop :=
  NoDominatedActions R c ∧ UniqueWelfareMaximizer R c ∧ HasZeroCostAction c

/-! ### Settings, implementation, `OPT` and `ALG` -/

section Setting

variable [Fintype O] (M : Model A O)

/-- The expected reward `R_a` of action `a`. -/
noncomputable def expReward (a : A) : ℝ :=
  M.payment M.reward a

/-- The expected welfare `R_a − c_a` of action `a`. -/
noncomputable def welfare (a : A) : ℝ :=
  expReward M a - M.cost a

/-- A principal-agent setting: nonnegative rewards and assumptions A1–A3. -/
def IsSetting : Prop :=
  (∀ j, 0 ≤ M.reward j) ∧ StandardAssumptions (expReward M) M.cost

/-- Every outcome is reached with positive probability by some action (a w.l.o.g. normalization
of DRT §2, imposed on the constructed settings below). -/
def EveryOutcomeReachable : Prop :=
  ∀ j, ∃ a, 0 < (M.law a).weights j

/-- Contract `t` **implements** action `a`: `a` is IC and IR, with ties broken in favour of the
principal. -/
def Implements (t : O → ℝ) (a : A) : Prop :=
  M.Selected t a ∧ M.Participates 0 t a

/-- The principal's expected payoff `R_a − T_a` from contract `t`, where `a` is the action that
`t` implements. Every implemented action gives the same payoff. If no action is implemented (the
agent refuses), the value is `sSup ∅ = 0`. -/
noncomputable def payoff (t : O → ℝ) : ℝ :=
  sSup {M.profit t a | (a) (_ : Implements M t a)}

/-- `OPT`: the best payoff over all limited-liability contracts. -/
noncomputable def OPT : ℝ :=
  sSup {payoff M t | (t : O → ℝ) (_ : Model.LimitedLiability t)}

/-- `t` is an **optimal contract**: it has limited liability and payoff `OPT`. -/
def IsOptimalContract (t : O → ℝ) : Prop :=
  Model.LimitedLiability t ∧ payoff M t = OPT M

/-- `ALG`: the best payoff over linear contracts `t_j = α x_j`, `α ≥ 0`. -/
noncomputable def ALG : ℝ :=
  sSup {payoff M (linearWage M α) | (α : ℝ) (_ : 0 ≤ α)}

/-- The affine contract `t_j = α₀ + α₁ x_j` (DRT §2; used in §4). -/
def affineWage (α₀ α₁ : ℝ) : O → ℝ :=
  fun j => α₀ + α₁ * M.reward j

end Setting

/-! ### Monotone contracts, stochastic dominance and MLRP

The order on `O` is DRT's outcome index (see the module docstring). -/

section Ordered

variable [Fintype O]

/-- A setting with DRT's w.l.o.g. normalizations of §2: A1–A3, outcomes indexed by increasing
reward, and every outcome reached by some action. -/
def IsOrderedSetting [Preorder O] (M : Model A O) : Prop :=
  IsSetting M ∧ Monotone M.reward ∧ EveryOutcomeReachable M

/-- `MON`: the best payoff over monotone limited-liability contracts (`t_j ≤ t_{j'}` for
`j ≤ j'`; DRT §2, §6). -/
noncomputable def MON [Preorder O] (M : Model A O) : ℝ :=
  sSup {payoff M t | (t : O → ℝ) (_ : Model.LimitedLiability t ∧ Monotone t)}

variable [LinearOrder O]

/-- `f` **first-order stochastically dominates** `g`: every upper tail `∑_{j ≥ k}` has at least
as much mass under `f` as under `g`. -/
def FirstOrderDominates (f g : O → ℝ) : Prop :=
  ∀ k, ∑ j with k ≤ j, g j ≤ ∑ j with k ≤ j, f j

/-- **Definition 1** (MLR): the likelihood ratio `f_j / g_j` is increasing in `j`, stated
cross-multiplied (so `p / 0 = ∞` for `p > 0`, and `0 / 0` pairs impose nothing). -/
def LikelihoodRatioMonotone (f g : O → ℝ) : Prop :=
  ∀ j j', j < j' → f j * g j' ≤ f j' * g j

/-- **Definition 2** (MLRP): if `c_a < c_{a'}`, then `F_{a'} / F_a` is increasing. -/
def MLRP (M : Model A O) : Prop :=
  ∀ a a', M.cost a < M.cost a' → LikelihoodRatioMonotone (M.law a').weights (M.law a).weights

/-- The lower-bound constructions of §§5–6: a normalized setting with strictly increasing rewards
that satisfies MLRP. -/
def IsMLRPSetting (M : Model A O) : Prop :=
  IsOrderedSetting M ∧ StrictMono M.reward ∧ MLRP M

/-- **Proposition 1** (MLR ⟹ FOSD). -/
theorem proposition1 (F G : StdSimplex ℝ O)
    (h : LikelihoodRatioMonotone F.weights G.weights) :
    FirstOrderDominates F.weights G.weights := by
  sorry

end Ordered

/-- **Proposition 1**, second part: the converse does not hold. -/
theorem proposition1_converse_fails :
    ∃ F G : StdSimplex ℝ (Fin 3),
      FirstOrderDominates F.weights G.weights ∧ ¬ LikelihoodRatioMonotone F.weights G.weights := by
  sorry

/-! ### Claims of §2 -/

section Section2

variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §2: under A3 the agent never rejects a limited-liability contract ("there is always an
individually rational choice of action"). -/
theorem exists_implements_of_limitedLiability (hM : IsSetting M) (t : O → ℝ)
    (ht : Model.LimitedLiability t) :
    ∃ a, Implements M t a := by
  sorry

/-- DRT §2, "Optimal contracts and LPs": an optimal contract exists, and it can be taken to be a
minimum-payment contract (LP (11)) for the action it implements. -/
theorem optimalContract_exists (hM : IsSetting M) :
    ∃ a t, M.IsMinPay 0 t a ∧ Implements M t a ∧ IsOptimalContract M t := by
  sorry

/-- DRT §2 and App. A.3: some optimal contract has at most `n − 1` positive payments. -/
theorem optimalContract_exists_sparse (hM : IsSetting M) :
    ∃ t, IsOptimalContract M t ∧ Set.ncard {o | 0 < t o} ≤ Fintype.card A - 1 := by
  sorry

end Section2

/-! ## §3 Linearly implementable actions -/

section Section3

variable [Fintype O] (M : Model A O)

/-- `I_N`: the actions implemented by some linear contract with `0 ≤ α ≤ 1`. -/
def linImpl : Set A :=
  {a | ∃ α ∈ Set.Icc (0 : ℝ) 1, Implements M (linearWage M α) a}

/-- `N`: the number of linearly implementable actions. -/
noncomputable def N : ℕ :=
  (linImpl M).ncard

/-- `α_a`: the smallest `α ∈ [0, 1]` whose linear contract implements `a`. -/
noncomputable def minShare (a : A) : ℝ :=
  sInf {α ∈ Set.Icc (0 : ℝ) 1 | Implements M (linearWage M α) a}

/-- `α_{a,a'} = (c_{a'} − c_a) / (R_{a'} − R_a)`: the share at which the agent is indifferent
between `a` and `a'` (Observation 3). -/
noncomputable def indiffShare (a a' : A) : ℝ :=
  (M.cost a' - M.cost a) / (expReward M a' - expReward M a)

/-- `e` enumerates `I_N` as `e 0, …, e (N − 1)` in order of increasing expected reward (DRT's
`a_1, …, a_N`, shifted to start at `0`). -/
def IsLinImplEnum (e : ℕ → A) : Prop :=
  StrictMonoOn (fun i => expReward M (e i)) (Set.Iio (N M)) ∧ e '' Set.Iio (N M) = linImpl M

/-- `α_{i−1,i}` along an enumeration `e` of `I_N`. For the first action, the share is
`α_1 = c_1 / R_1`, where its line crosses zero (DRT, proof of Corollary 3); under A3 the first
action has zero cost, so this is DRT's convention `α_{0,1} = 0`. -/
noncomputable def chainShare (e : ℕ → A) (i : ℕ) : ℝ :=
  if i = 0 then M.cost (e 0) / expReward M (e 0) else indiffShare M (e (i - 1)) (e i)

end Section3

/-- The **upper-envelope mapping** `u(α)` of DRT §3, as a predicate: the line `α R_a − c_a` of
action `a` is on the upper envelope of all lines at `α`, the envelope is nonnegative there, and
ties go to the action with the highest `R`. -/
def OnUpperEnvelope (R c : A → ℝ) (α : ℝ) (a : A) : Prop :=
  0 ≤ α * R a - c a ∧ (∀ b, α * R b - c b ≤ α * R a - c a) ∧
    ∀ b, α * R b - c b = α * R a - c a → R b ≤ R a

section Section3Claims

variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Observation 1.** Under the linear contract `α`, the agent gets `α R_a − c_a` and the
principal gets `(1 − α) R_a`. -/
theorem observation1 (α : ℝ) (a : A) :
    M.agentUtility (linearWage M α) a = α * expReward M a - M.cost a ∧
      M.profit (linearWage M α) a = (1 - α) * expReward M a := by
  sorry

/-- DRT §3: "`α ≤ 1` is w.l.o.g. because the expected payoff to the principal would be negative
otherwise": `ALG` is the best payoff over `α ∈ [0, 1]`, and it is attained. -/
theorem linearShare_le_one_wlog (hM : IsSetting M) :
    ALG M = sSup {payoff M (linearWage M α) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, payoff M (linearWage M α) = ALG M := by
  sorry

/-- **Observation 2.** Under A1–A3, a linear contract implements at most one action. -/
theorem observation2 (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α) {a b : A}
    (ha : Implements M (linearWage M α) a) (hb : Implements M (linearWage M α) b) : a = b := by
  sorry

/-- **Observation 3.** If `R_{a'} > R_a` and `c_{a'} > c_a`, the linear contract `α_{a,a'}` makes
the agent indifferent between `a` and `a'`. -/
theorem observation3 {a a' : A} (hR : expReward M a < expReward M a')
    (hc : M.cost a < M.cost a') :
    indiffShare M a a' * expReward M a - M.cost a =
      indiffShare M a a' * expReward M a' - M.cost a' := by
  sorry

/-- The setting of DRT's example after **Observation 3** (App. D.1): `x = (1, 3, 6)`, action `i`
leads to outcome `i` surely, and `c = (0, 1, 2)`. -/
def IsObservation3Example (M : Model (Fin 3) (Fin 3)) : Prop :=
  M.reward = ![1, 3, 6] ∧ (∀ i, M.law i = StdSimplex.single i) ∧ M.cost = ![0, 1, 2]

/-- DRT App. D.1, example for **Observation 3**: the indifference share `α_{a',a₂}` need not
incentivize `a'` or `a₂`. Here only `a₁` and `a₂` are linearly implementable, and the linear
contract `α_{a',a₂}` implements `a₁`. -/
theorem observation3_example (M : Model (Fin 3) (Fin 3)) (hM : IsObservation3Example M) :
    linImpl M = {0, 2} ∧ Implements M (linearWage M (indiffShare M 1 2)) 0 := by
  sorry

/-- DRT §3: the linearly implementable actions can be indexed `a_1, …, a_N` by increasing
expected reward. -/
theorem exists_linImplEnum (hM : IsSetting M) : ∃ e, IsLinImplEnum M e := by
  sorry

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
  sorry

/-- **Lemma 2.** For every `α ∈ [0, 1]`, the linear-implementability mapping and the
upper-envelope mapping agree: `a(α) = u(α)`. -/
theorem lemma2 (hM : IsSetting M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    Implements M (linearWage M α) a ↔ OnUpperEnvelope (expReward M) M.cost α a := by
  sorry

/-- **Corollary 1.** Along the enumeration `a_1, …, a_N` of `I_N`: for `i < N`, `a(α) = a_i` iff
`α_i ≤ α < α_{i+1}`, and `a(α) = a_N` iff `α_N ≤ α ≤ 1`. -/
theorem corollary1 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (i + 1 < N M → (Implements M (linearWage M α) (e i) ↔
      minShare M (e i) ≤ α ∧ α < minShare M (e (i + 1)))) ∧
    (i + 1 = N M → (Implements M (linearWage M α) (e i) ↔ minShare M (e i) ≤ α)) := by
  sorry

/-- **Corollary 2.** Welfare increases along `I_N`: `R_i − c_i ≤ R_{i+1} − c_{i+1}`. -/
theorem corollary2 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i + 1 < N M) : welfare M (e i) ≤ welfare M (e (i + 1)) := by
  sorry

/-- **Corollary 3.** `α_i = α_{i−1,i}` for every `i` (and `α_1 = c_1 / R_1 = 0`). -/
theorem corollary3 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) : minShare M (e i) = chainShare M e i := by
  sorry

end Section3Claims

/-- **Corollary 4.** Two settings whose actions correspond by a bijection `b` preserving expected
rewards and costs have the same linear implementability (`b (a(α)) = a'(α)`) and the same
principal payoff from every linear contract `α ∈ [0, 1]`. -/
theorem corollary4 {A' O' : Type*} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O') (hM : IsSetting M) (hM' : IsSetting M') (b : A ≃ A')
    (hR : ∀ a, expReward M' (b a) = expReward M a) (hc : ∀ a, M'.cost (b a) = M.cost a)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ a, Implements M (linearWage M α) a ↔ Implements M' (linearWage M' α) (b a)) ∧
      payoff M (linearWage M α) = payoff M' (linearWage M' α) := by
  sorry

/-! ## §4 Robust optimality of linear contracts -/

/-- An ambiguous setting: the principal knows the rewards and costs, but of each action only its
expected reward `R_a`, not its distribution. -/
structure AmbiguousSetting (A O : Type*) where
  /-- The cost `c_a` of each action. -/
  cost : A → ℝ
  cost_nonneg : ∀ a, 0 ≤ cost a
  /-- The expected reward `R_a` of each action. -/
  expReward : A → ℝ
  expReward_nonneg : ∀ a, 0 ≤ expReward a
  /-- The reward `x_j` of each outcome. -/
  reward : O → ℝ

namespace AmbiguousSetting

variable [Fintype O] (S : AmbiguousSetting A O)

/-- The setting obtained by fixing the distributions `F`. -/
def toModel (F : A → StdSimplex ℝ O) : Model A O where
  law := F
  cost := S.cost
  cost_nonneg := S.cost_nonneg
  reward := S.reward

/-- Distributions `F` are compatible with `S` if each `F_a` has expected reward `R_a`. -/
def Compatible (F : A → StdSimplex ℝ O) : Prop :=
  ∀ a, expectedUtility S.reward (F a) = S.expReward a

/-- An ambiguous principal-agent setting, as in Theorem 1: at least three outcomes with
distinct nonnegative rewards, some compatible distributions, and assumptions A1–A4. -/
def IsAmbiguous : Prop :=
  3 ≤ Fintype.card O ∧ (∀ j, 0 ≤ S.reward j) ∧ Function.Injective S.reward ∧
    (∃ F, S.Compatible F) ∧ StandardAssumptions S.expReward S.cost ∧
    HasZeroRewardOutcome S.reward

/-- The linear contract `t_j = α x_j` (definitionally `linearWage (S.toModel F) α`). -/
def linearContract (α : ℝ) : O → ℝ :=
  fun j => α * S.reward j

/-- The affine contract `t_j = α₀ + α₁ x_j` (definitionally `affineWage (S.toModel F) α₀ α₁`). -/
def affineContract (α₀ α₁ : ℝ) : O → ℝ :=
  fun j => α₀ + α₁ * S.reward j

/-- The worst-case payoff of contract `t`: the infimum of its payoff over compatible
distributions. -/
noncomputable def worstCase (t : O → ℝ) : ℝ :=
  sInf {payoff (S.toModel F) t | (F) (_ : S.Compatible F)}

/-- `α ≥ 0` gives an optimal linear contract under every compatible `F`. By DRT Corollary 4 the
payoff of a linear contract does not depend on `F`, so this is the same as optimality under any
one compatible `F`. -/
def IsOptimalLinear (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ F, S.Compatible F → ∀ β ≥ 0,
    payoff (S.toModel F) (S.linearContract β) ≤ payoff (S.toModel F) (S.linearContract α)

end AmbiguousSetting

section Section4

variable [Fintype A] [Fintype O]

/-- **Observation 4.** If a distribution is supported on two outcomes `x ≠ x'` and has mean `R`,
the expected payment of `t` is `l(R)`, where `l` is the line through `(x, t(x))` and
`(x', t(x'))`. -/
theorem observation4 (x t : O → ℝ) (F : StdSimplex ℝ O) {o₁ o₂ : O} (hx : x o₁ ≠ x o₂)
    (hF : ∀ o, o ≠ o₁ → o ≠ o₂ → F.weights o = 0) :
    expectedUtility t F =
      t o₁ + (t o₂ - t o₁) / (x o₂ - x o₁) * (expectedUtility x F - x o₁) := by
  sorry

/-- **Observation 5.** For `α₀, α₁ ≥ 0` and any distributions, the affine contract `(α₀, α₁)`
pays the principal at most what the linear contract `α₁` does. -/
theorem observation5 (M : Model A O) (hM : IsSetting M) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁) : payoff M (affineWage M α₀ α₁) ≤ payoff M (linearWage M α₁) := by
  sorry

/-- **Lemma 3.** In an ambiguous setting, for every limited-liability contract `t` there are
compatible distributions `F` and an affine contract with `α₀, α₁ ≥ 0` whose payoff under `F` is
at least that of `t`. -/
theorem lemma3 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) (t : O → ℝ)
    (ht : Model.LimitedLiability t) :
    ∃ F, S.Compatible F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
      payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineContract α₀ α₁) := by
  sorry

/-- **Corollary 5.** For every affine contract with `α₀, α₁ ≥ 0` there is a linear contract with
(weakly) higher worst-case payoff. -/
theorem corollary5 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁) :
    ∃ α ≥ 0, S.worstCase (S.affineContract α₀ α₁) ≤ S.worstCase (S.linearContract α) := by
  sorry

/-- DRT §4, after Theorem 1: an optimal linear contract is well defined in an ambiguous
setting. -/
theorem optimalLinear_exists (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) :
    ∃ α, S.IsOptimalLinear α := by
  sorry

/-- **DRT Theorem 1** (robust optimality). In every ambiguous setting, an optimal linear contract
has maximum worst-case payoff among all limited-liability contracts. -/
theorem theorem1 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α : ℝ} (hα : S.IsOptimalLinear α)
    (t : O → ℝ) (ht : Model.LimitedLiability t) :
    S.worstCase t ≤ S.worstCase (S.linearContract α) := by
  sorry

end Section4

/-! ## §5 Approximation guarantees of linear contracts -/

/-! ### §5.1 Bounds in the number of actions -/

section Section5

variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Observation 6.** If `R_a > R_{a'}` and `R_a − c_a ≥ R_{a'} − c_{a'}`, then
`(R_a − c_a) − (R_{a'} − c_{a'}) ≤ (1 − α_{a',a}) R_a`. -/
theorem observation6 (hM : IsSetting M) {a a' : A} (hR : expReward M a' < expReward M a)
    (hW : welfare M a' ≤ welfare M a) :
    welfare M a - welfare M a' ≤ (1 - indiffShare M a' a) * expReward M a := by
  sorry

/-- **Lemma 4.** For every `k ≤ N`: `R_k − c_k ≤ ∑_{i ≤ k} (1 − α_{i−1,i}) R_i`. -/
theorem lemma4 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {k : ℕ} (hk : k < N M) :
    welfare M (e k) ≤
      ∑ i ∈ Finset.range (k + 1), (1 - chainShare M e i) * expReward M (e i) := by
  sorry

/-- **Lemma 5.** The top linearly implementable action `a_N` maximizes welfare, and
`OPT ≤ R_N − c_N`. -/
theorem lemma5 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) :
    (∀ a, welfare M a ≤ welfare M (e (N M - 1))) ∧ OPT M ≤ welfare M (e (N M - 1)) := by
  sorry

/-- **DRT Theorem 2.** Linear contracts lose at most a factor `N ≤ n`: `OPT ≤ N · ALG`. -/
theorem theorem2 (hM : IsSetting M) : OPT M ≤ N M * ALG M ∧ N M ≤ Fintype.card A := by
  sorry

/-- **DRT Theorem 2, welfare version** (§1.1, §5): the bound holds even against the welfare
of every action. -/
theorem theorem2_welfare (hM : IsSetting M) (a : A) : welfare M a ≤ N M * ALG M := by
  sorry

end Section5

/-- **DRT Theorem 3.** For every `n` and `ε > 0` there is a setting with `n` actions and `n`
outcomes (sorted by increasing reward, each reachable), satisfying MLRP, where linear contracts
lose a factor of at least `n − ε`. Moreover, as DRT remark after the theorem, the optimal
contract in this setting is monotone (`MON = OPT`). -/
theorem theorem3 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M ∧ MON M = OPT M := by
  sorry

/-- **DRT Theorem 7** (Appendix F.2: Theorem 3 with only `m = 3` outcomes). For every `n` and
`ε > 0` there is a setting with `n` actions and `3` outcomes, satisfying MLRP, where linear
contracts lose a factor of at least `n − ε`.

DRT state "at least `n`", but their proof shows `OPT/ALG → n` along a family of settings, and
Theorem 2 gives `OPT ≤ n · ALG`; the statement is the `n − ε` version the proof establishes. It
also gives DRT's summary claim (d): with `m ≥ 3` outcomes the loss can be arbitrarily large. As
DRT remark, all `n` actions are linearly implementable even with only three outcomes (`N = n`). -/
theorem theorem7 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M ∧ N M = n := by
  sorry

/-! ### §5.2 Bounds in the range of expected rewards -/

section Section52

variable [Fintype O] (M : Model A O)

/-- `K`: the number of nonempty buckets `[2^k, 2^{k+1})` of expected rewards (DRT §5.2). -/
noncomputable def rewardBuckets : ℕ :=
  Set.ncard {k : ℕ | ∃ a, expReward M a ∈ Set.Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))}

/-- **DRT Theorem 4.** If every expected reward lies in `[1, H)`, linear contracts lose at most a
factor `2K = O(log H)`, even against the welfare of every action. (`K` counts the buckets of
all actions, as in DRT's statement; their proof only needs the buckets of `I_N`.) -/
theorem theorem4 [Fintype A] (hM : IsSetting M) {H : ℝ}
    (hR : ∀ a, expReward M a ∈ Set.Ico 1 H) :
    (∀ a, welfare M a ≤ 2 * rewardBuckets M * ALG M) ∧ OPT M ≤ 2 * rewardBuckets M * ALG M ∧
      rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊ := by
  sorry

end Section52

/-- **DRT Corollary 6.** For every range `[1, H)` there is a setting with `n = ⌈log₂ H⌉` actions
and `n` outcomes, satisfying MLRP, with all expected rewards in `[1, H)`, where linear contracts
lose a factor of at least `n / 2 = Ω(log H)`. (DRT write `n = log H`; the ceiling matches their
`⌈log H⌉` buckets, one action per bucket.) -/
theorem corollary6 (H : ℝ) (hH : 1 < H) (n : ℕ) (hn : n = ⌈Real.logb 2 H⌉₊) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧
        (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < ALG M ∧ (n / 2) * ALG M ≤ OPT M := by
  sorry

/-! ### §5.3 Bounds in the range of costs -/

section Section53

variable [Fintype O] (M : Model A O)

/-- `L`: the number of nonempty buckets `[2^k, 2^{k+1})` of costs (DRT §5.3). -/
noncomputable def costBuckets : ℕ :=
  Set.ncard {k : ℕ | ∃ a, M.cost a ∈ Set.Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))}

/-- The setting of DRT §5.3: nonnegative rewards, A1, A2, and every cost in `[1, C)`.

DRT normalize *all* costs into `[1, C)`, which rules out the zero-cost action of A3; so A3 is
dropped here (the agent may then refuse a contract, see `payoff`). DRT's §3 results are stated
above under A1–A3. Their proofs use A3 only for `α_1 = 0` (which becomes `α_1 = c_1 / R_1`, see
`chainShare`), for the agent never refusing, and for `I_N` being nonempty (which needs an action
of nonnegative welfare). DRT's proof of Theorem 5 needs the first repair: the first term of their
(13) can use `c_{h(1)} / R_{h(1)}` (or `α_1`) in place of `0`. -/
def IsCostRangeSetting (C : ℝ) : Prop :=
  (∀ j, 0 ≤ M.reward j) ∧ NoDominatedActions (expReward M) M.cost ∧
    UniqueWelfareMaximizer (expReward M) M.cost ∧ ∀ a, M.cost a ∈ Set.Ico 1 C

/-- **DRT Theorem 5.** If every cost lies in `[1, C)`, linear contracts lose at most a factor
`4L = O(log C)`, even against the welfare of every action. (`L` counts the buckets of all
actions, as in DRT's statement; their proof only needs the buckets of `I_N`.) -/
theorem theorem5 [Fintype A] {C : ℝ} (hM : IsCostRangeSetting M C) :
    (∀ a, welfare M a ≤ 4 * costBuckets M * ALG M) ∧ OPT M ≤ 4 * costBuckets M * ALG M ∧
      costBuckets M ≤ ⌈Real.logb 2 C⌉₊ := by
  sorry

end Section53

/-- **DRT Corollary 7.** For every range `[1, C)` with `log₂(2C) ≥ 3`, there is a setting with
`n = ⌊log₂(2C)⌋` actions and `n` outcomes, satisfying MLRP, with all costs in `[1, C)`, where
linear contracts lose a factor of at least `(n − 1)/2 = Ω(log C)`. (`1 < C` is part of "the range
`[1, C)`"; without it, Mathlib's `Real.logb` of a negative number would satisfy `hC`.)

DRT claim the factor `n/2`, but their construction (Theorem 3's with `ε = 1/2`) has costs
`c_1 = 0` and `c_2 = 1/2`, outside `[1, C)`. Shifting every cost up by `1` puts the costs in
`[1, C)` and lowers the bound to `(n − 1)/2`, which keeps the `Ω(log C)` claim. As in Theorem 5,
the settings satisfy A1–A2 but not A3. -/
theorem corollary7 (C : ℝ) (hC₁ : 1 < C) (hC : 3 ≤ Real.logb 2 (2 * C)) (n : ℕ)
    (hn : n = ⌊Real.logb 2 (2 * C)⌋₊) :
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < ALG M ∧ ((n - 1) / 2) * ALG M ≤ OPT M := by
  sorry

/-! ## §6 Beyond linear contracts -/

/-- **DRT Theorem 6.** For every `n` and `ε > 0` there is a setting with `n` actions (and `4`
outcomes, as in DRT's construction), satisfying MLRP, where *monotone* contracts lose a factor of
at least `n − 1 − ε`. (DRT: the loss "approaches `n − 1`".) -/
theorem theorem6 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 4),
      IsMLRPSetting M ∧
        0 < MON M ∧ (n - 1 - ε) * MON M ≤ OPT M := by
  sorry

/-! ## Appendix A: optimal contracts and implementability -/

section AppendixA

variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Proposition 2** (implementability). An action is implementable up to tie-breaking iff no
convex combination of the other actions has the same distribution at a lower cost.
(Proved in atlas-lean as `Model.weaklyImplementable_iff_no_cheaperRivalMixture`.) -/
theorem proposition2 (a : A) : M.WeaklyImplementable a ↔ ¬ M.HasCheaperRivalMixture a := by
  sorry

/-- Some monotone limited-liability contract makes `a` a best response (implementable by a
monotone contract, up to tie-breaking). -/
def MonotonelyImplementable [Preorder O] (a : A) : Prop :=
  ∃ t : O → ℝ, Model.LimitedLiability t ∧ Monotone t ∧ M.BestResponse t a

open Classical in
/-- A convex combination of the actions other than `a` whose distribution first-order
stochastically dominates `F_a`, at strictly lower cost. -/
def HasCheaperDominatingRivalMixture [LinearOrder O] (a : A) : Prop :=
  ∃ μ : StdSimplex ℝ {j : A // j ≠ a},
    FirstOrderDominates (fun o => expectedUtility (fun j => (M.law j.val).weights o) μ)
      (M.law a).weights ∧
    expectedUtility (fun j => M.cost j.val) μ < M.cost a

/-- **Proposition 3** (monotone implementability). An action is implementable by a monotone
contract (up to tie-breaking) iff no convex combination of the other actions has a first-order
stochastically dominating distribution at a lower cost. -/
theorem proposition3 [LinearOrder O] (a : A) :
    MonotonelyImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a := by
  sorry

/-- **Lemma 6.** Every implementable action has a minimum-payment contract (up to tie-breaking,
as in LP (11)) with at most `n − 1` positive payments. -/
theorem lemma6 (hM : IsSetting M) (a : A) (ha : M.WeaklyImplementable a) :
    ∃ t, M.IsMinPay 0 t a ∧ Set.ncard {o | 0 < t o} ≤ Fintype.card A - 1 := by
  sorry

end AppendixA

/-! ## Appendix B: regularity assumptions -/

section AppendixB

variable [Fintype O] [LinearOrder O]

/-- **Example 3** (two outcomes). With outcomes `ℓ < h`, if a higher cost means a higher expected
outcome, MLRP holds. -/
theorem example3 (M : Model A (Fin 2)) (hx : M.reward 0 < M.reward 1)
    (hc : ∀ a a', M.cost a < M.cost a' → expReward M a < expReward M a') : MLRP M := by
  sorry

/-- **Example 4** (spanning condition). If every action is a mixture `(1 − θ_a) F₀ + θ_a F₁` of two
basic distributions with `F₁ / F₀` increasing, and costlier actions put more weight on `F₁`,
MLRP holds. -/
theorem example4 (M : Model A O) (F₀ F₁ : StdSimplex ℝ O)
    (hF : LikelihoodRatioMonotone F₁.weights F₀.weights) (θ : A → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1)
    (hlaw : ∀ a o, (M.law a).weights o = (1 - θ a) * F₀.weights o + θ a * F₁.weights o)
    (hc : ∀ a a', M.cost a < M.cost a' → θ a < θ a') : MLRP M := by
  sorry

/-- **Example 5** (binomial distributions). If outcome `j` is the number of successes in `m − 1`
Bernoulli trials with success probability `p_a`, and costlier actions have higher `p_a`, MLRP
holds. -/
theorem example5 {m : ℕ} (M : Model A (Fin m)) (p : A → ℝ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hlaw : ∀ a (j : Fin m), (M.law a).weights j =
      (m - 1).choose j * p a ^ (j : ℕ) * (1 - p a) ^ (m - 1 - j))
    (hc : ∀ a a', M.cost a < M.cost a' → p a < p a') : MLRP M := by
  sorry

/-- The setting of **Example 6**: `x = (0, 1, 2)`, `F₁ = (1/3, 1/3, 1/3)`, `c₁ = 0`,
`F₂ = (1/3, 1/6, 1/2)`, `c₂ = 1`. -/
def IsExample6 (M : Model (Fin 2) (Fin 3)) : Prop :=
  M.reward = ![0, 1, 2] ∧ (∀ o, (M.law 0).weights o = ![1/3, 1/3, 1/3] o) ∧
    (∀ o, (M.law 1).weights o = ![1/3, 1/6, 1/2] o) ∧ M.cost 0 = 0 ∧ M.cost 1 = 1

/-- **Example 6** (no MLRP). The setting violates MLRP, although each distribution is the mixture
`F_i = (1/3) F_i¹ + (2/3) F_i²` of distributions with `F_2¹ / F_1¹` and `F_2² / F_1²`
increasing. -/
theorem example6 (M : Model (Fin 2) (Fin 3)) (hM : IsExample6 M) :
    ¬ MLRP M ∧
      (∀ o, (M.law 0).weights o = 1/3 * ![1, 0, 0] o + 2/3 * ![0, 1/2, 1/2] o) ∧
      (∀ o, (M.law 1).weights o = 1/3 * ![1, 0, 0] o + 2/3 * ![0, 1/4, 3/4] o) ∧
      LikelihoodRatioMonotone ![1, 0, 0] ![1, 0, 0] ∧
      LikelihoodRatioMonotone ![0, 1/4, 3/4] ![0, 1/2, 1/2] := by
  sorry

/-- **Definition 5** (CDFP for an action). Whenever `c_a` is a convex combination
`θ c_{a'} + (1 − θ) c_{a''}` of two costs, `F_a` first-order stochastically dominates
`θ F_{a'} + (1 − θ) F_{a''}`. -/
def CDFP (M : Model A O) (a : A) : Prop :=
  ∀ a' a'' (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 → M.cost a = θ * M.cost a' + (1 - θ) * M.cost a'' →
    FirstOrderDominates (M.law a).weights
      (fun o => θ * (M.law a').weights o + (1 - θ) * (M.law a'').weights o)

end AppendixB

/-! ## Appendix C: special cases in which simple contracts are optimal

Lemma 7 and Propositions 6–8 use DRT's normalization that every outcome is reached by some
action (`IsOrderedSetting`); without it, Lemma 7 and Propositions 6 and 8 fail (the top
outcome may be unreachable, so paying only for it incentivizes nothing). -/

section AppendixC

variable [Fintype A] [Fintype O]

/-- `t` pays only for the highest outcome: every nonzero payment is at a top element of `O`. -/
def PaysOnlyTop [LinearOrder O] (t : O → ℝ) : Prop :=
  ∀ o, t o ≠ 0 → IsTop o

open Classical in
/-- **Proposition 5.** With `n = 2` actions, if an optimal contract implements the costly action
`a₂` rather than the zero-cost `a₁`, then the contract paying `c₂ / (F_{2,j} − F_{1,j})` only for
an outcome `j` maximizing the likelihood ratio `F_{2,j} / F_{1,j}` is optimal. -/
theorem proposition5 (M : Model (Fin 2) O) (hM : IsSetting M) (h₀ : M.cost 0 = 0)
    (hopt : ∃ t, IsOptimalContract M t ∧ Implements M t 1) :
    ∃ j, (∀ j', (M.law 1).weights j' * (M.law 0).weights j ≤
        (M.law 1).weights j * (M.law 0).weights j') ∧
      IsOptimalContract M (Pi.single j (M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j))) ∧
      Implements M (Pi.single j (M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j))) 1 := by
  sorry

variable [LinearOrder O] (M : Model A O)

/-- **Lemma 7.** Under MLRP, if the highest-cost action is implementable, some minimum-payment
contract implementing it pays only for the highest outcome. -/
theorem lemma7 (hM : IsOrderedSetting M) (hmlrp : MLRP M) {a : A}
    (htop : ∀ b, M.cost b ≤ M.cost a) (ha : M.WeaklyImplementable a) :
    ∃ t, M.IsMinPay 0 t a ∧ PaysOnlyTop t := by
  sorry

/-- **Proposition 6.** Under MLRP, if some action satisfying CDFP is implemented by an optimal
contract, there is an optimal contract paying only for the highest outcome. -/
theorem proposition6 (hM : IsOrderedSetting M) (hmlrp : MLRP M)
    (hcdfp : ∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  sorry

/-- **Proposition 7.** With `m = 2` outcomes, there is an optimal contract paying only for the
highest outcome. -/
theorem proposition7 (hM : IsOrderedSetting M) (hm : Fintype.card O = 2) :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  sorry

/-- **Proposition 8.** Under MLRP, if welfare strictly increases with cost, there is an optimal
contract paying only for the highest outcome. -/
theorem proposition8 (hM : IsOrderedSetting M) (hmlrp : MLRP M)
    (hW : ∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  sorry

end AppendixC

/-! ## The examples of §1 -/

/-- The setting of **Example 1** (DRT §1, analysed in App. A.1):
`x = (1, 1.1, 4.9, 5, 5.1, 5.2)`, `c = (0, 1, 2, 2.2)`, and action `i` puts
`(3/8, 3/8, 1/4)` on outcomes `i, i + 1, i + 2`. -/
def IsExample1 (M : Model (Fin 4) (Fin 6)) : Prop :=
  M.reward = ![1, 11/10, 49/10, 5, 51/10, 52/10] ∧ M.cost = ![0, 1, 2, 11/5] ∧
    ∀ a o, (M.law a).weights o =
      ![![3/8, 3/8, 1/4, 0, 0, 0], ![0, 3/8, 3/8, 1/4, 0, 0],
        ![0, 0, 3/8, 3/8, 1/4, 0], ![0, 0, 0, 3/8, 3/8, 1/4]] a o

/-- **Example 1** (DRT §1 and App. A.1). The unique optimal contract is
`t = (0, 0, 8/55, 216/55, 112/55, 0)`, DRT's `t ≈ (0, 0, 0.15, 3.93, 2.04, 0)`; it implements
`a₃` and only `a₃`, with expected payment `112/55 ≈ 2.04` and payoff `2597/880 ≈ 2.95`, and
"all IC constraints in the LP are tight" (every action gives the agent `2/55`). "If the
payments are constrained to be monotone, or if the number of positive payments is constrained to
be `< 3`, then `a₃` can no longer be implemented for expected payment of merely `2.04`."

The exact values were computed by solving DRT's LP for each action in rational arithmetic. -/
theorem example1 (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) :
    OPT M = 2597 / 880 ∧
      (∀ t, IsOptimalContract M t ↔ t = ![0, 0, 8/55, 216/55, 112/55, 0]) ∧
      (∀ a, Implements M ![0, 0, 8/55, 216/55, 112/55, 0] a ↔ a = 2) ∧
      (∀ a, M.agentUtility ![0, 0, 8/55, 216/55, 112/55, 0] a = 2/55) ∧
      ∀ t, Model.LimitedLiability t → M.BestResponse t 2 →
        (Monotone t ∨ Set.ncard {o | 0 < t o} < 3) → 112 / 55 < M.payment t 2 := by
  sorry

/-- The setting of **Example 2** (DRT §1): `x = (1, 3)`, `F₁ = (1, 0)`, `c₁ = 0`, `F₂ = (0, 1)`,
`c₂ = 4/3`. -/
def IsExample2 (M : Model (Fin 2) (Fin 2)) : Prop :=
  M.reward = ![1, 3] ∧ M.law 0 = StdSimplex.single 0 ∧ M.law 1 = StdSimplex.single 1 ∧
    M.cost = ![0, 4/3]

/-- **Example 2.** The contract `t = (0, 4/3)` implements `a₂` and is optimal, with payoff `5/3`;
the best linear contract earns `1` "regardless of which action is incentivized": `α = 0`
implements `a₁` and `α = 2/3` implements `a₂`, both with payoff `1`. -/
theorem example2 (M : Model (Fin 2) (Fin 2)) (hM : IsExample2 M) :
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ ALG M = 1 ∧
      Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧
      Implements M (linearWage M (2/3)) 1 ∧ payoff M (linearWage M (2/3)) = 1 := by
  sorry

end LinearContractTheory
