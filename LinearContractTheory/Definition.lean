/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import Domains.Economics.HiddenAction
public import Domains.Economics.BinaryContracts
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# Definitions and preliminaries for *Simple versus Optimal Contracts*

The definitions of `Showcase.lean` (DRT §§2–3: assumptions A1–A4, implementation, `payoff`,
`OPT`, `ALG`, `N`, MLRP, ambiguous settings), copied verbatim, followed by basic facts about
them. The theorem files `Theorem1.lean`, `Theorem2.lean`, `Theorem3.lean` build on this file.

`Showcase.lean` stays self-contained as the reference statement of the main theorems, so it
does not import this file. The two files define the same names and must never be imported
together; the definitions here must stay identical to those in `Showcase.lean`.

## Preliminaries

* `payoff_eq`, `exists_implements`: the payoff is the profit at any implemented action, and
  under A3 every limited-liability contract implements some action.
* `isLUB_OPT`, `isLUB_ALG`, `AmbiguousSetting.isGLB_worstCase`: `OPT`, `ALG` and `worstCase`
  are genuine suprema and infima, not junk values.
* `profit_linearWage` (DRT Observation 1): a linear contract `α` leaves the principal
  `(1 − α) R_a`.
* `AmbiguousSetting.linearWage_toModel`: `linearContract` is atlas-lean's `linearWage`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

variable {A O : Type*}

/-! ## Standing assumptions (DRT §2)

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
def HasZeroRewardOutcome {O : Type*} (x : O → ℝ) : Prop :=
  ∃ j, x j = 0

/-- Assumptions A1–A3. DRT remark that their §§4–5 results do not need A1; we keep it because
the paper's proofs use it. -/
def StandardAssumptions (R c : A → ℝ) : Prop :=
  NoDominatedActions R c ∧ UniqueWelfareMaximizer R c ∧ HasZeroCostAction c

/-! ## Settings, `OPT`, `ALG` and `N` (DRT §§2–3) -/

section Setting

variable [Fintype O] (M : Model A O)

/-- The expected reward `R_a` of action `a`. -/
noncomputable def expReward (a : A) : ℝ :=
  M.payment M.reward a

/-- A principal-agent setting: nonnegative rewards and assumptions A1–A3. -/
def IsSetting : Prop :=
  (∀ j, 0 ≤ M.reward j) ∧ StandardAssumptions (expReward M) M.cost

/-- Contract `t` **implements** action `a`: `a` is IC and IR, with ties broken in favour of the
principal. -/
def Implements (t : O → ℝ) (a : A) : Prop :=
  M.Selected t a ∧ M.Participates 0 t a

/-- The principal's expected payoff `R_a − T_a` from contract `t`, where `a` is the action that
`t` implements. Every implemented action gives the same payoff. Under A3 every limited-liability
contract implements some action; if no action is implemented the value is `sSup ∅ = 0`. -/
noncomputable def payoff (t : O → ℝ) : ℝ :=
  sSup {M.profit t a | (a) (_ : Implements M t a)}

/-- `OPT`: the best payoff over all limited-liability contracts. -/
noncomputable def OPT : ℝ :=
  sSup {payoff M t | (t : O → ℝ) (_ : Model.LimitedLiability t)}

/-- `ALG`: the best payoff over linear contracts `t_j = α x_j`, `α ≥ 0`. -/
noncomputable def ALG : ℝ :=
  sSup {payoff M (linearWage M α) | (α : ℝ) (_ : 0 ≤ α)}

/-- `N`: the number of actions implemented by some linear contract with `0 ≤ α ≤ 1`
(meaningful for finite `A`, as in every theorem below). -/
noncomputable def N : ℕ :=
  Set.ncard {a | ∃ α ∈ Set.Icc (0 : ℝ) 1, Implements M (linearWage M α) a}

end Setting

/-! ## MLRP (DRT Definitions 1 and 2)

The order on outcomes `O` is meant to be the increasing-reward order. -/

section MLRP

variable [Preorder O]

/-- **Definition 1**: the likelihood ratio `F_j / G_j` is increasing in `j`, stated
cross-multiplied (so `p / 0 = ∞` for `p > 0`). -/
def LikelihoodRatioMonotone (F G : StdSimplex ℝ O) : Prop :=
  ∀ j j', j < j' → F.weights j * G.weights j' ≤ F.weights j' * G.weights j

/-- **Definition 2** (MLRP): if `c_a < c_{a'}`, then `F_{a'} / F_a` is increasing. -/
def MLRP (M : Model A O) : Prop :=
  ∀ a a', M.cost a < M.cost a' → LikelihoodRatioMonotone (M.law a') (M.law a)

end MLRP

/-! ## Ambiguous settings (DRT §2, "Max-min evaluation") -/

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


/-! ## Preliminaries: the payoff, `OPT` and `ALG` -/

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

/-- If `t` implements no action, its payoff is `0` (the junk value of `sSup ∅`). -/
theorem payoff_of_forall_not {t : O → ℝ} (h : ∀ a, ¬ Implements M t a) :
    payoff M t = 0 := by
  have hempty : {M.profit t a | (a) (_ : Implements M t a)} = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, ha, -⟩
    exact h a ha
  rw [payoff, hempty, Real.sSup_empty]

/-- Under A3, every limited-liability contract implements some action (DRT §2: "the agent does
not reject a contract with non-negative payments"). -/
theorem exists_implements [Finite A] (hz : HasZeroCostAction M.cost) {t : O → ℝ}
    (ht : Model.LimitedLiability t) : ∃ a, Implements M t a := by
  obtain ⟨z, hz⟩ := hz
  have : Nonempty A := ⟨z⟩
  obtain ⟨a, ha⟩ := M.exists_selected t
  exact ⟨a, ha, M.participates_of_zero_cost ht hz ha.1⟩

/-- **DRT Observation 1.** The linear contract `α` leaves the principal `(1 − α) R_a` at `a`. -/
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
    M.profit t a ≤ expReward M a - M.cost a := by
  have := M.profit_le_observable ha.2
  rw [expReward]
  linarith

variable [Fintype A]

/-- A crude upper bound on every payoff, used to show that payoffs are bounded above. -/
theorem payoff_le (t : O → ℝ) :
    payoff M t ≤ ∑ a, |expReward M a - M.cost a| := by
  by_cases h : ∃ a, Implements M t a
  · obtain ⟨a, ha⟩ := h
    rw [payoff_eq ha]
    calc M.profit t a ≤ expReward M a - M.cost a := profit_le_welfare ha
      _ ≤ |expReward M a - M.cost a| := le_abs_self _
      _ ≤ ∑ a, |expReward M a - M.cost a| :=
        Finset.single_le_sum (f := fun a => |expReward M a - M.cost a|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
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

end Preliminaries

/-! ## Preliminaries: ambiguous settings -/

namespace AmbiguousSetting

variable [Fintype O] (S : AmbiguousSetting A O)

omit [Fintype O] in
/-- `linearContract` is atlas-lean's `linearWage` of every `S.toModel F`. -/
theorem linearWage_toModel (F : A → StdSimplex ℝ O) (α : ℝ) :
    linearWage (S.toModel F) α = S.linearContract α :=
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
