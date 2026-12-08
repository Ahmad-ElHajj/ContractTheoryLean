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
# Definitions and preliminaries for *Simple versus Optimal Contracts*

The definitions of `Showcase.lean` (DRT §§2–6 and Appendices A–C), copied verbatim and in the
same order, followed by proved basic facts about them. The files in `LinearContractTheory/Results/`
state DRT's claims on top of this file, one file per claim, with the statements of
`Showcase.lean`; `blueprint/` has a proof plan for each.

`Showcase.lean` stays self-contained as the reference statement of the claims, so it does not
import this file. The two files define the same names and must never be imported together; the
definitions here must stay identical to those in `Showcase.lean`.

## Preliminaries

* `payoff_eq`, `exists_implements`: the payoff is the profit at any implemented action, and
  under A3 every limited-liability contract implements some action.
* `isLUB_OPT`, `isLUB_ALG`, `isLUB_MON`, `AmbiguousSetting.isGLB_worstCase`: `OPT`, `ALG`, `MON`
  and `worstCase` are genuine suprema and infima, not junk values.
* `profit_linearWage`, `agentUtility_linearWage` (DRT Observation 1), `profit_le_welfare`.
* `AmbiguousSetting.linearWage_toModel`, `AmbiguousSetting.affineWage_toModel`: the contracts of
  an ambiguous setting are atlas-lean's `linearWage` and this file's `affineWage`.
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

end Ordered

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

/-- The setting of DRT's example after **Observation 3** (App. D.1): `x = (1, 3, 6)`, action `i`
leads to outcome `i` surely, and `c = (0, 1, 2)`. -/
def IsObservation3Example (M : Model (Fin 3) (Fin 3)) : Prop :=
  M.reward = ![1, 3, 6] ∧ (∀ i, M.law i = StdSimplex.single i) ∧ M.cost = ![0, 1, 2]

end Section3Claims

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

/-! ## §5 Approximation guarantees of linear contracts -/

/-! ### §5.2 Bounds in the range of expected rewards -/

section Section52

variable [Fintype O] (M : Model A O)

/-- `K`: the number of nonempty buckets `[2^k, 2^{k+1})` of expected rewards (DRT §5.2). -/
noncomputable def rewardBuckets : ℕ :=
  Set.ncard {k : ℕ | ∃ a, expReward M a ∈ Set.Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))}

end Section52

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

end Section53

/-! ## Appendix A: optimal contracts and implementability -/

section AppendixA

variable [Fintype A] [Fintype O] (M : Model A O)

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

end AppendixA

/-! ## Appendix B: regularity assumptions -/

section AppendixB

variable [Fintype O] [LinearOrder O]

/-- The setting of **Example 6**: `x = (0, 1, 2)`, `F₁ = (1/3, 1/3, 1/3)`, `c₁ = 0`,
`F₂ = (1/3, 1/6, 1/2)`, `c₂ = 1`. -/
def IsExample6 (M : Model (Fin 2) (Fin 3)) : Prop :=
  M.reward = ![0, 1, 2] ∧ (∀ o, (M.law 0).weights o = ![1/3, 1/3, 1/3] o) ∧
    (∀ o, (M.law 1).weights o = ![1/3, 1/6, 1/2] o) ∧ M.cost 0 = 0 ∧ M.cost 1 = 1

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

variable [LinearOrder O] (M : Model A O)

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

/-- The setting of **Example 2** (DRT §1): `x = (1, 3)`, `F₁ = (1, 0)`, `c₁ = 0`, `F₂ = (0, 1)`,
`c₂ = 4/3`. -/
def IsExample2 (M : Model (Fin 2) (Fin 2)) : Prop :=
  M.reward = ![1, 3] ∧ M.law 0 = StdSimplex.single 0 ∧ M.law 1 = StdSimplex.single 1 ∧
    M.cost = ![0, 4/3]

/-! ## Preliminaries: the payoff, `OPT`, `ALG` and `MON` -/

section Preliminaries

variable [Fintype O] {M : Model A O}

/-- Two actions implemented by the same contract give the principal the same payoff. -/
theorem profit_eq_of_implements {t : O → ℝ} {a b : A} (ha : Implements M t a)
    (hb : Implements M t b) : M.profit t a = M.profit t b :=
  le_antisymm (hb.1.2 a ha.1.1) (ha.1.2 b hb.1.1)

/-- The payoff of `t` is the profit at any action `t` implements. -/
theorem payoff_eq {t : O → ℝ} {a : A} (ha : Implements M t a) :
    payoff M t = M.profit t a := by
  have h : {M.profit t b | (b) (_ : Implements M t b)} = {M.profit t a} := by
    ext p
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact profit_eq_of_implements hb ha
    · rintro rfl
      exact ⟨a, ha, rfl⟩
  rw [payoff, h, csSup_singleton]

/-- If `t` implements no action, its payoff is `0` (the value of `sSup ∅`). -/
theorem payoff_of_forall_not {t : O → ℝ} (h : ∀ a, ¬ Implements M t a) :
    payoff M t = 0 := by
  have hempty : {M.profit t a | (a) (_ : Implements M t a)} = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, ha, -⟩
    exact h a ha
  rw [payoff, hempty, Real.sSup_empty]

/-- Under A3, every limited-liability contract implements some action. -/
theorem exists_implements [Finite A] (hz : HasZeroCostAction M.cost) {t : O → ℝ}
    (ht : Model.LimitedLiability t) : ∃ a, Implements M t a := by
  obtain ⟨z, hz⟩ := hz
  have : Nonempty A := ⟨z⟩
  obtain ⟨a, ha⟩ := M.exists_selected t
  exact ⟨a, ha, M.participates_of_zero_cost ht hz ha.1⟩

/-- The linear contract `α` leaves the principal `(1 − α) R_a` at `a`. -/
theorem profit_linearWage (α : ℝ) (a : A) :
    M.profit (linearWage M α) a = (1 - α) * expReward M a := by
  rw [Model.profit, payment_linearWage, expReward]
  ring

/-- The agent's utility from `a` under the linear contract `α` is `α R_a − c_a`. -/
theorem agentUtility_linearWage (α : ℝ) (a : A) :
    M.agentUtility (linearWage M α) a = α * expReward M a - M.cost a := by
  rw [Model.agentUtility, payment_linearWage, expReward]

/-- Under IR, the principal's profit is at most the welfare `R_a − c_a`. -/
theorem profit_le_welfare {t : O → ℝ} {a : A} (ha : Implements M t a) :
    M.profit t a ≤ welfare M a := by
  have := M.profit_le_observable ha.2
  rw [welfare, expReward]
  linarith

variable [Fintype A]

/-- A crude upper bound on every payoff, used to show that payoffs are bounded above. -/
theorem payoff_le (t : O → ℝ) : payoff M t ≤ ∑ a, |welfare M a| := by
  by_cases h : ∃ a, Implements M t a
  · obtain ⟨a, ha⟩ := h
    rw [payoff_eq ha]
    calc M.profit t a ≤ welfare M a := profit_le_welfare ha
      _ ≤ |welfare M a| := le_abs_self _
      _ ≤ ∑ a, |welfare M a| :=
        Finset.single_le_sum (f := fun a => |welfare M a|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ a)
  · simp only [not_exists] at h
    rw [payoff_of_forall_not h]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `OPT` is the least upper bound of the payoffs of limited-liability contracts. -/
theorem isLUB_OPT :
    IsLUB {payoff M t | (t : O → ℝ) (_ : Model.LimitedLiability t)} (OPT M) :=
  isLUB_csSup ⟨_, 0, fun _ => le_rfl, rfl⟩ ⟨_, by rintro _ ⟨t, -, rfl⟩; exact payoff_le t⟩

/-- `ALG` is the least upper bound of the payoffs of linear contracts. -/
theorem isLUB_ALG :
    IsLUB {payoff M (linearWage M α) | (α : ℝ) (_ : 0 ≤ α)} (ALG M) :=
  isLUB_csSup ⟨_, 0, le_rfl, rfl⟩ ⟨_, by rintro _ ⟨α, -, rfl⟩; exact payoff_le _⟩

/-- `MON` is the least upper bound of the payoffs of monotone limited-liability contracts. -/
theorem isLUB_MON [Preorder O] :
    IsLUB {payoff M t | (t : O → ℝ) (_ : Model.LimitedLiability t ∧ Monotone t)} (MON M) :=
  isLUB_csSup ⟨_, 0, ⟨fun _ => le_rfl, fun _ _ _ => le_rfl⟩, rfl⟩
    ⟨_, by rintro _ ⟨t, -, rfl⟩; exact payoff_le t⟩

end Preliminaries

/-! ## Preliminaries: ambiguous settings -/

namespace AmbiguousSetting

variable [Fintype O] (S : AmbiguousSetting A O)

omit [Fintype O] in
/-- `linearContract` is atlas-lean's `linearWage` of every `S.toModel F`. -/
theorem linearWage_toModel (F : A → StdSimplex ℝ O) (α : ℝ) :
    linearWage (S.toModel F) α = S.linearContract α :=
  rfl

omit [Fintype O] in
/-- `affineContract` is `affineWage` of every `S.toModel F`. -/
theorem affineWage_toModel (F : A → StdSimplex ℝ O) (α₀ α₁ : ℝ) :
    affineWage (S.toModel F) α₀ α₁ = S.affineContract α₀ α₁ :=
  rfl

/-- The expected payment of a contract is at most the sum of its absolute payments. -/
theorem payment_le_sum_abs (F : A → StdSimplex ℝ O) (t : O → ℝ) (a : A) :
    (S.toModel F).payment t a ≤ ∑ j, |t j| := by
  simp only [Model.payment, expectedUtility]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (F a).weights j * t j ≤ (F a).weights j * |t j| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ((F a).nonneg j)
    _ ≤ 1 * |t j| := mul_le_mul_of_nonneg_right ((F a).weights_apply_le_one j) (abs_nonneg _)
    _ = |t j| := one_mul _

/-- With nonnegative rewards, every payoff of `t` is at least `−∑_j |t_j|`. -/
theorem neg_sum_abs_le_payoff (hr : ∀ j, 0 ≤ S.reward j) (F : A → StdSimplex ℝ O)
    (t : O → ℝ) : -∑ j, |t j| ≤ payoff (S.toModel F) t := by
  by_cases h : ∃ a, Implements (S.toModel F) t a
  · obtain ⟨a, ha⟩ := h
    rw [payoff_eq ha, Model.profit]
    have hR : 0 ≤ (S.toModel F).payment (S.toModel F).reward a :=
      (S.toModel F).payment_nonneg hr a
    linarith [S.payment_le_sum_abs F t a]
  · simp only [not_exists] at h
    rw [payoff_of_forall_not h, neg_nonpos]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- In an ambiguous setting, `worstCase t` is the greatest lower bound of the payoffs of `t` over
compatible distributions. -/
theorem isGLB_worstCase (hS : S.IsAmbiguous) (t : O → ℝ) :
    IsGLB {payoff (S.toModel F) t | (F) (_ : S.Compatible F)} (S.worstCase t) := by
  obtain ⟨-, hr, -, ⟨F, hF⟩, -, -⟩ := hS
  exact isGLB_csInf ⟨_, F, hF, rfl⟩
    ⟨-∑ j, |t j|, by rintro _ ⟨G, -, rfl⟩; exact S.neg_sum_abs_le_payoff hr G t⟩

end AmbiguousSetting

end LinearContractTheory
