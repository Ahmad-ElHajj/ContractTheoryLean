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
# Showcase: *Simple versus Optimal Contracts*

P. Dütting, T. Roughgarden, I. Talgam-Cohen, *Simple versus Optimal Contracts*, EC 2019,
arXiv:1808.03713v3 (**DRT**). This file states the main theorems of DRT, with proofs left as
`sorry`. It contains only the statements and the definitions they need.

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

The rest (assumptions A1–A4, `OPT`, `ALG`, `N`, MLRP, ambiguous settings) is defined below.

## Main statements

* `theorem1`: in ambiguous settings, an optimal linear contract is max-min optimal (§4).
* `theorem2`: `OPT ≤ N · ALG` (§5.1); `theorem2_welfare`: the same bound against optimal welfare.
* `theorem3`: the factor `n` is tight, even under MLRP (§5.1).

Not covered: Theorems 4–6, Corollaries 6–7, and the `m = 3` version of Theorem 3 (App. F.2).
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

/-! ## Main theorems -/

variable [Fintype A] [Fintype O]

/-- **DRT Theorem 1** (robust optimality). In every ambiguous setting, an optimal linear contract
has maximum worst-case payoff among all limited-liability contracts. -/
theorem theorem1 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α : ℝ} (hα : S.IsOptimalLinear α)
    (t : O → ℝ) (ht : Model.LimitedLiability t) :
    S.worstCase t ≤ S.worstCase (S.linearContract α) := by
  sorry

/-- **DRT Theorem 2.** Linear contracts lose at most a factor `N`: `OPT ≤ N · ALG`. (Stated
without division, which is what DRT's chain of inequalities (5) proves.) -/
theorem theorem2 (M : Model A O) (hM : IsSetting M) :
    OPT M ≤ N M * ALG M := by
  sorry

/-- **DRT Theorem 2, welfare version** (§1.1, §5): the bound holds even against the welfare
`R_a − c_a` of every action. -/
theorem theorem2_welfare (M : Model A O) (hM : IsSetting M) (a : A) :
    expReward M a - M.cost a ≤ N M * ALG M := by
  sorry

/-- **DRT Theorem 3.** For every `n` and `ε > 0` there is a setting with `n` actions and `n`
outcomes (sorted by increasing reward, each reachable), satisfying MLRP, where linear contracts
lose a factor of at least `n − ε`. -/
theorem theorem3 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin n),
      IsSetting M ∧ StrictMono M.reward ∧ (∀ j, ∃ a, 0 < (M.law a).weights j) ∧ MLRP M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M := by
  sorry

end LinearContractTheory
