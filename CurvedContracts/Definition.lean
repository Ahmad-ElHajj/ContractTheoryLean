/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Definitions for curved contracts (Stage C)

The definitions of `Showcase.lean`, copied verbatim (docstrings included) and in the same order,
with the same imports and namespaces. The files in `CurvedContracts/Results/` state the claims of
`Showcase.lean` on top of this file, one file per main.tex item or ported DRT row, each claim with
its verdict; `blueprint/curved/` has a proof plan for each. `DefinitionTests.lean` pins the
definitions down.

`Showcase.lean` stays self-contained as the frozen reference statement of the claims, so it does
not import this file. The two files define the same names and must never be imported together;
the definitions here must stay identical to those in `Showcase.lean`
(`scripts/check_showcase_sync.py` checks this). See `Showcase.lean` for the sources, all
conventions, and the departures from the letter of main.tex and DRT; the notes below are copied
from there where they concern the definitions.

## Notation

| main.tex                                  | Lean                                                 |
|-------------------------------------------|------------------------------------------------------|
| `φ_λ(y)`                                  | `curvedTransform lam y`                              |
| curved contract `t_j = α φ_λ(x_j)`        | `curvedWage M α lam`                                 |
| `Φ_a(λ)`, `M_a(λ)`                        | `expTransfer M lam a`, `mgf M lam a`                 |
| `S_a(s)`, `μ_{a,k}`                       | `survival M a s`, `moment M k a`                     |
| `κ_a(λ)`, `η_a(λ)`                        | `certaintyEquiv M lam a`, `curvatureElasticity M lam a` |
| `x̄_a, p̄_a`, `x̲_a, p̲_a` (Prop 10)          | `topReward`, `topProb`, `bottomReward`, `bottomProb` |
| `Λ_a`, `λ̄_a ∈ [−∞, +∞]`                   | `curvatureSet M a`, `curvatureThreshold M a : EReal` |
| `P_a(λ)`, `U_a(λ)`, `U*(λ)`, `ρ_{ka}(λ)`  | `minCurvedPayment`, `curvedUtility`, `bestCurvedValue`, `transferRatio` |
| `V(α, λ)` (Props 13, 15)                  | `agentValue M α lam`                                 |
| `LIN`, `CUR`, `MON`, `OPT`, `W`           | `ALG M`, `CUR M`, `MON M`, `OPT M`, `maxWelfare M`   |
| best contract of curvature `λ`            | `CURat M lam`                                        |
| `G_λ = (c, F, φ_λ(x))` (§4)               | `transformedModel M lam`                             |
| `x_max`, `x⁺_min` (Props 4, 6)            | `maxReward x`, `minPosReward x`                      |

## Conventions (as in `Showcase.lean`)

* **Binders.** `λ` is reserved in Lean, so curvatures are named `lam` (and `l` inside lambdas).
* **Universes.** Every claim quantifies over `A O : Type` (not `Type*`), so that each claim is a
  single proposition rather than a family indexed by universe levels; finite action and outcome
  types gain nothing from higher universes. The definitions themselves are universe-polymorphic.
* **Implementability.** main.tex §1: `a` is *`λ`-implementable* iff some `α ≥ 0` makes `a` a best
  response (`M.BestResponse`, atlas-lean: no tie-breaking, no participation constraint). It is
  `lam ∈ curvatureSet M a`; *linearly implementable* is `0 ∈ curvatureSet M a`. The action that a
  given contract *induces* (the agent's choice, with ties broken for the principal, and IR) is
  `Implements`. Prop 13(c) ("the chosen action") is stated for every best response, which covers
  every tie-break.
* **Encoding choices**, each explained in the docstring of its declaration:
  - `minCurvedPayment` (`P_a(λ)`) is the infimum of the payments `α Φ_a(λ)` over the `α ≥ 0` at
    which `a` is a best response; main.tex's formula (eq. (3)) is the claim `eq_payment`.
  - Mean-preserving spread is the convex order (`IsMeanPreservingSpread`), which forces equal
    means.
  - TP₂ (= main.tex's MLRP) and TP₃ are nonnegativity of the ordered `2 × 2` (and `3 × 3`) minors
    of the law matrix, actions in index order and outcomes in index order, which main.tex sorts by
    increasing reward (`StrictMono M.reward`). main.tex's MLRP is index-ordered, unlike DRT's
    cost-ordered `MLRP`.
  - "Deterministic technology" is `IsDeterministic M y`: action `a` yields reward `y a` surely
    (main.tex's wording; it includes the point-mass technologies).
  - "Monotone contract" in main.tex claims is monotone in the *reward* (`IsRewardMonotone`), except
    where DRT's `MON` / `MonotonelyImplementable` (outcome order) is reused on an instance whose
    outcome order is the reward order.
  - The common-noise model of Prop 11 is `noisyModel M ν z` on outcomes `O × K`, with law
    `F_a ⊗ ν` and reward `x_o + z_k`.
* **Ports.** The objects needed only by the ports (PORTING §1.2–§1.3) keep DRT's cap `α ∈ [0, 1]`
  (`curvedImpl`, `minShareCurved`, `Ncurved`; orchestrator decision 1), so that they reduce to the
  DRT objects at `λ = 0`. main.tex's own `Λ_a` and `P_a` keep `α ≥ 0`; both families coexist. The
  robust-optimality objects are defined in the namespace `LinearContractTheory.AmbiguousSetting`,
  so that dot notation `S.curvedContract …` works as in PORTING.
* **Envelope.** DRT's `OnUpperEnvelope` is reused with slopes `Φ(λ)`:
  `OnUpperEnvelope (expTransfer M lam) M.cost α a` (orchestrator decision 3).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

variable {A O K : Type*}

/-! ## Definitions -/

/-! ### The curved family (main.tex §1) -/

/-- **main.tex §1, Definition 1.** The transformation `φ_λ(y) = (e^{λy} − 1)/λ` for `λ ≠ 0`, and
`φ_0(y) = y`: main.tex's piecewise definition, verbatim. Its integral form `∫_0^y e^{λs} ds` is a
claim (`prop_phi_a`), not the definition. -/
noncomputable def curvedTransform (lam y : ℝ) : ℝ :=
  if lam = 0 then y else (Real.exp (lam * y) - 1) / lam

/-- The **curved contract** `t_j(α, λ) = α φ_λ(x_j)` (main.tex §1, the analogue of `linearWage`).
Curved contracts have `α ≥ 0`; the claims impose it. At `λ = 0` it is `linearWage M α`. -/
noncomputable def curvedWage (M : Model A O) (α lam : ℝ) : O → ℝ :=
  fun j => α * curvedTransform lam (M.reward j)

/-- `G_λ = (c, F, φ_λ(x))` (main.tex §4): the setting with transformed rewards `φ_λ(x_j)`. The
curved contract `(α, λ)` on `M` is the linear contract `α` on `G_λ`. -/
noncomputable def transformedModel (M : Model A O) (lam : ℝ) : Model A O :=
  { M with reward := fun j => curvedTransform lam (M.reward j) }

section Transfer

variable [Fintype O] (M : Model A O)

/-- `Φ_a(λ) = E_{j∼F_a}[φ_λ(x_j)]` (main.tex §1): the expected transfer per unit of `α`. The
curved contract `(α, λ)` pays `α Φ_a(λ)` in expectation at `a`. At `λ = 0` it is `R_a`. -/
noncomputable def expTransfer (lam : ℝ) (a : A) : ℝ :=
  M.payment (fun j => curvedTransform lam (M.reward j)) a

/-- `M_a(λ) = E_{j∼F_a}[e^{λ x_j}]` (main.tex §1): the moment generating function of the reward
of `a`. -/
noncomputable def mgf (lam : ℝ) (a : A) : ℝ :=
  M.payment (fun j => Real.exp (lam * M.reward j)) a

/-- `S_a(s) = Pr_{j∼F_a}[x_j > s]` (main.tex §1): the survival function of the reward of `a`. -/
noncomputable def survival (a : A) (s : ℝ) : ℝ :=
  ∑ j with s < M.reward j, (M.law a).weights j

/-- `μ_{a,k} = E_{j∼F_a}[x_j^k]` (main.tex §1): the `k`-th raw moment of the reward of `a`
(`μ_{a,1} = R_a`). -/
noncomputable def moment (k : ℕ) (a : A) : ℝ :=
  M.payment (fun j => M.reward j ^ k) a

/-- `Var_a = μ_{a,2} − R_a²`, the variance of the reward of `a` (main.tex Cor 21). -/
noncomputable def variance (a : A) : ℝ :=
  moment M 2 a - expReward M a ^ 2

/-- `κ_a(λ) = (1/λ) log M_a(λ)`, with `κ_a(0) = R_a` (main.tex Remark 8): the entropic certainty
equivalent of the reward of `a`. (`M_a(λ) > 0`, so the logarithm is not a junk value.) -/
noncomputable def certaintyEquiv (lam : ℝ) (a : A) : ℝ :=
  if lam = 0 then expReward M a else Real.log (mgf M lam a) / lam

/-- `η_a(λ) = Φ_a'(λ)/Φ_a(λ)` (main.tex Prop 7(b)): the **curvature elasticity**. Junk `0` if
`Φ_a(λ) = 0` (`x / 0 = 0`; with nonnegative rewards, iff `R_a = 0`); the claims that use it assume
`R_a > 0` or a positive denominator. -/
noncomputable def curvatureElasticity (lam : ℝ) (a : A) : ℝ :=
  deriv (fun l => expTransfer M l a) lam / expTransfer M lam a

/-- `x̄_a` (main.tex Prop 10): the largest reward in the support of `F_a`. -/
noncomputable def topReward (a : A) : ℝ :=
  sSup (M.reward '' {j | 0 < (M.law a).weights j})

/-- `x̲_a` (main.tex Prop 10): the smallest reward in the support of `F_a`. -/
noncomputable def bottomReward (a : A) : ℝ :=
  sInf (M.reward '' {j | 0 < (M.law a).weights j})

/-- `p̄_a` (main.tex Prop 10): the probability of the reward `x̄_a` under `F_a`. -/
noncomputable def topProb (a : A) : ℝ :=
  ∑ j with M.reward j = topReward M a, (M.law a).weights j

/-- `p̲_a` (main.tex Prop 10): the probability of the reward `x̲_a` under `F_a`. -/
noncomputable def bottomProb (a : A) : ℝ :=
  ∑ j with M.reward j = bottomReward M a, (M.law a).weights j

/-- `W = max_a (R_a − c_a)` (main.tex §1): the optimal welfare. -/
noncomputable def maxWelfare : ℝ :=
  ⨆ a, welfare M a

end Transfer

/-! ### Contract shapes on a reward vector (main.tex Props 4–6) -/

section Shapes

variable (x : O → ℝ)

/-- The curved contracts on the reward vector `x`: `t = α φ_λ(x)` with `α ≥ 0` and `λ ∈ ℝ`. -/
def curvedContractSet : Set (O → ℝ) :=
  {t | ∃ α lam : ℝ, 0 ≤ α ∧ t = fun j => α * curvedTransform lam (x j)}

/-- The linear contracts on `x`: `t = α x` with `α ≥ 0`. -/
def linearContractSet : Set (O → ℝ) :=
  {t | ∃ α : ℝ, 0 ≤ α ∧ t = fun j => α * x j}

/-- `t` is **monotone in the reward**: `x_j ≤ x_{j'}` implies `t_j ≤ t_{j'}`. -/
def IsRewardMonotone (t : O → ℝ) : Prop :=
  ∀ j j', x j ≤ x j' → t j ≤ t j'

/-- The monotone contracts on `x`: nonnegative (limited liability) and monotone in the reward. -/
def monotoneContractSet : Set (O → ℝ) :=
  {t | (∀ j, 0 ≤ t j) ∧ IsRewardMonotone x t}

/-- `x_max = max_j x_j` (main.tex Props 4, 6). -/
noncomputable def maxReward : ℝ :=
  ⨆ j, x j

/-- `x⁺_min`, the smallest positive reward (main.tex Prop 6). Junk `0` if no reward is positive;
the claims that use it assume some reward is positive. -/
noncomputable def minPosReward : ℝ :=
  ⨅ j : {j // 0 < x j}, x j

end Shapes

/-! ### Implementability and the principal's problem (main.tex §§1, 4–6) -/

section Implementability

variable [Fintype O] (M : Model A O)

/-- `Λ_a` (main.tex §1): the curvatures `λ` at which `a` is **`λ`-implementable**, i.e. some
`α ≥ 0` makes `a` a best response of the agent to the curved contract `(α, λ)`. Agent side only:
no tie-breaking and no participation constraint (atlas-lean's `BestResponse`: no action gives
the agent strictly more). -/
def curvatureSet (a : A) : Set ℝ :=
  {lam | ∃ α : ℝ, 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a}

/-- `a` is **curved-implementable** (main.tex §1): `λ`-implementable for some `λ`. -/
def CurvedImplementable (a : A) : Prop :=
  (curvatureSet M a).Nonempty

/-- `λ̄_a = sup Λ_a ∈ [−∞, +∞]` (main.tex Thms 17, 18), in `EReal`: `λ̄_a = −∞` iff `Λ_a = ∅`, and
`λ̄_a = +∞` iff `Λ_a` is unbounded above. "`Λ_a = (−∞, λ̄_a]`" is
`curvatureSet M a = {lam | (lam : EReal) ≤ curvatureThreshold M a}`. -/
noncomputable def curvatureThreshold (a : A) : EReal :=
  sSup ((fun l : ℝ => (l : EReal)) '' curvatureSet M a)

/-- "The implementing `α`": the least share `α ≥ 0` at which `a` is a best response to the curved
contract of curvature `λ` (agent side, no cap; the infimum is attained when `λ ∈ Λ_a`). Junk `0`
if `λ ∉ Λ_a`. Not to be confused with the port object `minShareCurved` (`α ∈ [0, 1]`, and
`Implements`: ties broken for the principal, and IR). -/
noncomputable def minCurvedShare (lam : ℝ) (a : A) : ℝ :=
  sInf {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a}

/-- `P_a(λ)` (main.tex §6): the **minimal expected payment** implementing `a` with curvature `λ`,
the infimum of `α Φ_a(λ)` over the `α ≥ 0` at which `a` is a best response. Junk `0` if
`λ ∉ Λ_a`. main.tex's formula (eq. (3)) is the claim `eq_payment`. -/
noncomputable def minCurvedPayment (lam : ℝ) (a : A) : ℝ :=
  sInf {α * expTransfer M lam a | (α : ℝ) (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a)}

/-- `U_a(λ) = R_a − P_a(λ)` (main.tex §6). Junk `R_a` if `λ ∉ Λ_a` (it inherits `P_a(λ) = 0`). -/
noncomputable def curvedUtility (lam : ℝ) (a : A) : ℝ :=
  expReward M a - minCurvedPayment M lam a

/-- `U*(λ) = max_{a : λ ∈ Λ_a} U_a(λ)` (main.tex §6). -/
noncomputable def bestCurvedValue (lam : ℝ) : ℝ :=
  sSup {curvedUtility M lam a | (a) (_ : lam ∈ curvatureSet M a)}

/-- `ρ_{ka}(λ) = Φ_k(λ)/Φ_a(λ)` (main.tex §6). Junk `0` if `Φ_a(λ) = 0` (`x / 0 = 0`; with
nonnegative rewards, iff `R_a = 0`); in the claims that use it the denominator is positive. -/
noncomputable def transferRatio (lam : ℝ) (k a : A) : ℝ :=
  expTransfer M lam k / expTransfer M lam a

/-- `V(α, λ) = max_a (α Φ_a(λ) − c_a)` (main.tex Props 13(a), 15): the agent's indirect utility
under the curved contract `(α, λ)`. -/
noncomputable def agentValue (α lam : ℝ) : ℝ :=
  ⨆ a, (α * expTransfer M lam a - M.cost a)

/-- The best payoff over curved contracts of curvature `λ` (all `α ≥ 0`): main.tex's "best
contract of curvature `λ`" (Thm 31(c)). Ties go to the principal (`payoff`). By the claim
`eq_payment_value`, it is main.tex's `U*(λ)`. At `λ = 0` it is `ALG M`. -/
noncomputable def CURat (lam : ℝ) : ℝ :=
  sSup {payoff M (curvedWage M α lam) | (α : ℝ) (_ : 0 ≤ α)}

/-- `CUR` (main.tex §1): the best payoff over all curved contracts (`α ≥ 0`, `λ ∈ ℝ`). -/
noncomputable def CUR : ℝ :=
  sSup {payoff M (curvedWage M α lam) | (α : ℝ) (lam : ℝ) (_ : 0 ≤ α)}

/-- `α_{a,a'}(λ) = (c_{a'} − c_a)/(Φ_{a'}(λ) − Φ_a(λ))`: the share at which the agent is
indifferent between `a` and `a'` (main.tex Prop 15(c)'s `α_{a'a}(λ)`; DRT's `indiffShare` with
slopes `Φ`, PORTING §1.2). Junk `0` if `Φ_a(λ) = Φ_{a'}(λ)` (`x / 0 = 0`, as in DRT's
`indiffShare`); the claims that use it assume, or their hypotheses force, distinct `Φ`. -/
noncomputable def indiffShareCurved (lam : ℝ) (a a' : A) : ℝ :=
  (M.cost a' - M.cost a) / (expTransfer M lam a' - expTransfer M lam a)

/-- At curvature `λ`, action `i` is implemented with a **unique binding constraint, against `k`**
(main.tex Prop 24, Cor 25): `Φ_k(λ) < Φ_i(λ)`, `c_k < c_i`, and at the share
`α₀ = α_{k,i}(λ)` where the agent is indifferent between `k` and `i`, every other action is
strictly worse for the agent than `i`. Then `α₀` is the least `α` at which `i` is a best response,
and the constraint against `k` is the only one that binds there. -/
def UniqueBindingConstraint (lam : ℝ) (i k : A) : Prop :=
  expTransfer M lam k < expTransfer M lam i ∧ M.cost k < M.cost i ∧
    ∀ j, j ≠ i → j ≠ k →
      indiffShareCurved M lam k i * expTransfer M lam j - M.cost j <
        indiffShareCurved M lam k i * expTransfer M lam i - M.cost i

end Implementability

/-- `(Φ_a, c_a) = P a` lies on the **increasing part of the lower convex hull** of the points
`P k` (main.tex Prop 13(a)): no point of the convex hull of `{P k}` lies weakly to the right of
`P a` and strictly below it. -/
def OnLowerHullIncreasing (P : A → ℝ × ℝ) (a : A) : Prop :=
  ∀ p ∈ convexHull ℝ (Set.range P), (P a).1 ≤ p.1 → (P a).2 ≤ p.2

/-! ### Settings and hypotheses -/

/-- The **weak setting** for the six exceptions (four user decisions, plus Prop 9(b) and
Prop 9(c) by orchestrator decision): nonnegative rewards, A2 and A3, but not A1. A1 makes those
claims vacuous or false; for Prop 9(c) it would exclude the pairs with equal means, the case
main.tex highlights after Prop 9. -/
def IsWeakSetting [Fintype O] (M : Model A O) : Prop :=
  (∀ j, 0 ≤ M.reward j) ∧ UniqueWelfareMaximizer (expReward M) M.cost ∧
    HasZeroCostAction M.cost

/-- **Deterministic technology** (main.tex Thm 17): action `a` yields reward `y a` with certainty.
Every point-mass technology is one. -/
def IsDeterministic (M : Model A O) (y : A → ℝ) : Prop :=
  ∀ a j, (M.law a).weights j ≠ 0 → M.reward j = y a

/-- The hypotheses of main.tex Thm 17: the base setting, a deterministic technology with rewards
`y_1 < ⋯ < y_n`, and costs `0 = c_1 < ⋯ < c_n` (with A3 and `c ≥ 0`, `StrictMono M.cost` forces
`c_1 = 0`). -/
def IsDetSetting [Fintype O] {n : ℕ} (M : Model (Fin n) O) (y : Fin n → ℝ) : Prop :=
  IsSetting M ∧ IsDeterministic M y ∧ StrictMono y ∧ StrictMono M.cost

/-- The law matrix `F`, `F a j = F_{a,j}`, with rows the actions' laws. -/
def lawMatrix (M : Model A O) : Matrix A O ℝ :=
  fun a j => (M.law a).weights j

/-- Every ordered `p × p` minor of `F` (rows `r_1 < ⋯ < r_p`, columns `s_1 < ⋯ < s_p`) is
nonnegative. -/
def MinorsNonneg [LinearOrder A] [LinearOrder O] (p : ℕ) (F : Matrix A O ℝ) : Prop :=
  ∀ (r : Fin p ↪o A) (s : Fin p ↪o O), 0 ≤ (F.submatrix r s).det

/-- **TP₂**, main.tex's **MLRP** (§5.2): all `2 × 2` minors of the law matrix are nonnegative, with
actions and outcomes in index order (main.tex orders outcomes by increasing reward). -/
def IsTP2 [LinearOrder A] [LinearOrder O] (M : Model A O) : Prop :=
  MinorsNonneg 2 (lawMatrix M)

/-- **TP₃** (main.tex §5.2): TP₂, and all `3 × 3` minors of the law matrix are nonnegative. -/
def IsTP3 [LinearOrder A] [LinearOrder O] (M : Model A O) : Prop :=
  IsTP2 M ∧ MinorsNonneg 3 (lawMatrix M)

/-- The hypotheses of main.tex Thm 26 ("`F` satisfies MLRP with distinct rows"), with outcomes
sorted by strictly increasing reward (main.tex §5.2). -/
def IsTP2Setting {n m : ℕ} (M : Model (Fin n) (Fin m)) : Prop :=
  IsSetting M ∧ StrictMono M.reward ∧ IsTP2 M ∧ Function.Injective M.law

/-- The hypotheses of main.tex Thm 18 ("`F` TP₃ with distinct rows and `0 = c_1 < ⋯ < c_n`"),
with outcomes sorted by strictly increasing reward (main.tex §5.2). -/
def IsTP3Setting {n m : ℕ} (M : Model (Fin n) (Fin m)) : Prop :=
  IsSetting M ∧ StrictMono M.reward ∧ IsTP3 M ∧ Function.Injective M.law ∧ StrictMono M.cost

section Orders

variable [Fintype O] (M : Model A O)

/-- The reward of `i` **first-order stochastically dominates** that of `k`:
`S_k(s) ≤ S_i(s)` for every `s`. -/
def RewardDominates (i k : A) : Prop :=
  ∀ s, survival M k s ≤ survival M i s

/-- The reward distributions of `i` and `k` differ. -/
def RewardLawsDiffer (i k : A) : Prop :=
  ∃ s, survival M i s ≠ survival M k s

/-- The reward of `i` is a **mean-preserving spread** of that of `k`: `i` dominates `k` in the
convex order, `E_k[f(x)] ≤ E_i[f(x)]` for every convex `f`. Taking `f = ±id` gives equal means;
for equal means this is Rothschild–Stiglitz's characterization of a mean-preserving spread. -/
def IsMeanPreservingSpread (i k : A) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
    M.payment (fun j => f (M.reward j)) k ≤ M.payment (fun j => f (M.reward j)) i

end Orders

/-- The number of **sign changes** of `g : ℝ → ℝ` (main.tex Prop 9(c)): the largest `r` such that
`g` strictly alternates in sign along some `s_0 < s_1 < ⋯ < s_r`. In `ℕ∞` (`⊤` if unbounded). -/
noncomputable def signChanges (g : ℝ → ℝ) : ℕ∞ :=
  ⨆ (r : ℕ) (s : Fin (r + 1) → ℝ)
    (_ : StrictMono s ∧ ∀ q : Fin r, g (s q.castSucc) * g (s q.succ) < 0), (r : ℕ∞)

/-! ### Derived settings -/

/-- `x + s`: every reward shifted by the constant `s` (main.tex Prop 14(e)). -/
def shiftedModel (M : Model A O) (s : ℝ) : Model A O :=
  { M with reward := fun j => M.reward j + s }

/-- `G_k = (k c, F, k x)`: rewards and costs rescaled by `k ≥ 0` (main.tex Remark 3(iii)). -/
def scaledModel (M : Model A O) (k : ℝ) (hk : 0 ≤ k) : Model A O where
  law := M.law
  cost a := k * M.cost a
  cost_nonneg a := mul_nonneg hk (M.cost_nonneg a)
  reward j := k * M.reward j

/-- The product law `μ ⊗ ν` on `O × K`: the outcome and the noise are drawn independently. -/
noncomputable def prodLaw [Fintype O] [Fintype K] (μ : StdSimplex ℝ O) (ν : StdSimplex ℝ K) :
    StdSimplex ℝ (O × K) where
  weights := Finsupp.equivFunOnFinite.symm fun p => μ.weights p.1 * ν.weights p.2
  nonneg p := by simpa using mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Fintype.sum_prod_type, ← Finset.mul_sum]

/-- **Common additive noise** (main.tex Prop 11): the reward of action `a` is `Y_a + Z`, where
`Y_a ∼ F_a` is the reward of `M` and `Z = z_k`, `k ∼ ν`, is independent of the action. Outcomes
are pairs `(o, k)`, with law `F_a ⊗ ν` and reward `x_o + z_k`; costs are unchanged. -/
noncomputable def noisyModel [Fintype O] [Fintype K] (M : Model A O) (ν : StdSimplex ℝ K)
    (z : K → ℝ) : Model A (O × K) where
  law a := prodLaw (M.law a) ν
  cost := M.cost
  cost_nonneg := M.cost_nonneg
  reward p := M.reward p.1 + z p.2

/-- main.tex Thm 17(c)'s payment formula for a deterministic technology with rewards `y`:
`max_{k < i} (c_i − c_k)/(1 − φ_λ(y_k)/φ_λ(y_i))`, as a function of `λ ∈ ℝ` (junk `0` for the
first action, which has no `k < i`). -/
noncomputable def detPayment {n : ℕ} (M : Model (Fin n) O) (y : Fin n → ℝ) (i : Fin n)
    (lam : ℝ) : ℝ :=
  ⨆ k : {k : Fin n // k < i},
    (M.cost i - M.cost k) / (1 - curvedTransform lam (y k) / curvedTransform lam (y i))

/-! ### The instances of main.tex's examples -/

/-- **main.tex Example 20**: rewards `x = (0, 1, 2, 3)`, `F_1 = (0.4, 0, 0.5, 0.1)` with
`c_1 = 0`, and `F_2 = (0.2, 0.5, 0.1, 0.2)` with `c_2 > 0`. -/
def IsDisconnectedExample (M : Model (Fin 2) (Fin 4)) : Prop :=
  M.reward = ![0, 1, 2, 3] ∧ (∀ o, (M.law 0).weights o = ![2/5, 0, 1/2, 1/10] o) ∧
    (∀ o, (M.law 1).weights o = ![1/5, 1/2, 1/10, 1/5] o) ∧ M.cost 0 = 0 ∧ 0 < M.cost 1

/-- **main.tex Remark 23**: the deterministic three-action instance `y = (0, 1, 2)`,
`c = (0, c_A, c_H)` (action `i` leads to outcome `i` surely). -/
def IsThreeActionDetInstance (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ) : Prop :=
  M.reward = ![0, 1, 2] ∧ (∀ i, M.law i = StdSimplex.single i) ∧ M.cost = ![0, cA, cH]

/-- **main.tex Example 35**: deterministic rewards `y = (1, 2, 3)` and costs `c = (0, 0.3, 1.5)`
(action `i` leads to outcome `i` surely). -/
def IsConvexExample (M : Model (Fin 3) (Fin 3)) : Prop :=
  M.reward = ![1, 2, 3] ∧ (∀ i, M.law i = StdSimplex.single i) ∧ M.cost = ![0, 3/10, 3/2]

/-- **main.tex Example 36**: rewards `x = (0, 2, 4)`; action `G = 0` (the gamble: cost `0`, reward
`4` with probability `1/4`, else `0`) and action `A = 1` (safe: cost `0.5`, reward `2` surely). -/
def IsConcaveExample (M : Model (Fin 2) (Fin 3)) : Prop :=
  M.reward = ![0, 2, 4] ∧ (∀ o, (M.law 0).weights o = ![3/4, 0, 1/4] o) ∧
    M.law 1 = StdSimplex.single 1 ∧ M.cost = ![0, 1/2]

/-- **main.tex Example 37**: rewards `x = (0, 2, 4)`; actions `O = 0` (cost `0`, reward `0`),
`A = 1` (cost `0.2`, reward `2` surely) and `G = 2` (cost `0.5`, reward `4` with probability `0.4`,
else `0`). -/
def IsNonmonoExample (M : Model (Fin 3) (Fin 3)) : Prop :=
  M.reward = ![0, 2, 4] ∧ M.law 0 = StdSimplex.single 0 ∧ M.law 1 = StdSimplex.single 1 ∧
    (∀ o, (M.law 2).weights o = ![3/5, 0, 2/5] o) ∧ M.cost = ![0, 1/5, 1/2]

/-! ### Curved analogues of the DRT objects, for the ports (PORTING §1.2)

These keep DRT's cap `α ∈ [0, 1]` (orchestrator decision 1), so that each reduces to its DRT
counterpart at `λ = 0` (`curvedImpl M 0 = linImpl M`, …). main.tex's own `Λ_a`, `P_a` (above)
allow every `α ≥ 0`. -/

section PortObjects

variable [Fintype O] (M : Model A O)

/-- `I_N(λ)`: the actions implemented (with ties broken for the principal, and IR) by some curved
contract of curvature `λ` with `0 ≤ α ≤ 1`. At `λ = 0` it is `linImpl M`. -/
def curvedImpl (lam : ℝ) : Set A :=
  {a | ∃ α ∈ Set.Icc (0 : ℝ) 1, Implements M (curvedWage M α lam) a}

/-- `N_λ`: the number of actions in `curvedImpl M lam`. At `λ = 0` it is `N M`. -/
noncomputable def Ncurved (lam : ℝ) : ℕ :=
  (curvedImpl M lam).ncard

/-- `α_a(λ)`: the smallest `α ∈ [0, 1]` whose curved contract of curvature `λ` implements `a`.
At `λ = 0` it is `minShare M a`. Not to be confused with main.tex's `minCurvedShare` (`α ≥ 0`, no
cap, and `BestResponse`: agent side, no tie-break, no IR). -/
noncomputable def minShareCurved (lam : ℝ) (a : A) : ℝ :=
  sInf {α ∈ Set.Icc (0 : ℝ) 1 | Implements M (curvedWage M α lam) a}

/-- `e` enumerates `curvedImpl M lam` as `e 0, …, e (N_λ − 1)` in order of increasing `Φ(λ)`
(the slope of the agent's line). At `λ = 0` it is `IsLinImplEnum M e`. -/
def IsCurvedImplEnum (lam : ℝ) (e : ℕ → A) : Prop :=
  StrictMonoOn (fun i => expTransfer M lam (e i)) (Set.Iio (Ncurved M lam)) ∧
    e '' Set.Iio (Ncurved M lam) = curvedImpl M lam

/-- `α_{i−1,i}(λ)` along an enumeration `e`; for the first action `c_{e 0}/Φ_{e 0}(λ)`. At `λ = 0`
it is `chainShare M e i`. -/
noncomputable def chainShareCurved (lam : ℝ) (e : ℕ → A) (i : ℕ) : ℝ :=
  if i = 0 then M.cost (e 0) / expTransfer M lam (e 0)
  else indiffShareCurved M lam (e (i - 1)) (e i)

/-- `N_cur`: the number of actions implemented by some curved contract with `0 ≤ α ≤ 1` and any
curvature. It is at least `N M`, since `curvedImpl M 0 = linImpl M`. -/
noncomputable def NcurvedAny : ℕ :=
  (⋃ lam, curvedImpl M lam).ncard

end PortObjects

/-- The affine-curved contract `t_j = α₀ + α₁ φ_λ(x_j)` (the analogue of DRT's `affineWage`). At
`λ = 0` it is `affineWage M α₀ α₁`. -/
noncomputable def affineCurvedWage (M : Model A O) (α₀ α₁ lam : ℝ) : O → ℝ :=
  fun j => α₀ + α₁ * curvedTransform lam (M.reward j)

/-- The upper envelope of the agent's lines `α T_a − c_a` with the **principal's tie-break**
(for `port_lemma2_welfare`; fix pass 2): the line of `a` is on the upper envelope at `α`, the
envelope is nonnegative there, and among the actions tied on the envelope `a` has the highest
**welfare** `R_a − c_a`. With slopes `T = Φ(λ)` this is the tie-break of `Implements`: at an agent
tie, maximizing the principal's `R_b − α Φ_b(λ)` is maximizing `R_b − c_b`. It differs from DRT's
`OnUpperEnvelope`, which breaks ties by the highest slope (DRT's "highest `R`" carries both roles
of `R`, slope and revenue; under curved contracts they come apart). -/
def OnUpperEnvelopeWelfare (T R c : A → ℝ) (α : ℝ) (a : A) : Prop :=
  0 ≤ α * T a - c a ∧ (∀ b, α * T b - c b ≤ α * T a - c a) ∧
    ∀ b, α * T b - c b = α * T a - c a → R b - c b ≤ R a - c a

end CurvedContracts

/-! ### Robust optimality objects, for the ports (PORTING §1.3)

Defined in DRT-Lean's namespace `LinearContractTheory.AmbiguousSetting`, so that dot notation
(`S.curvedContract α lam`) works. **Reading B** (primary): the principal knows `R_a` and
`T_a = Φ_a(λ)` for one fixed `λ`. **Reading A** (literal): DRT's ambiguity set (only `R_a` known),
with curved contracts of a fixed curvature. -/

namespace LinearContractTheory.AmbiguousSetting

open CurvedContracts

variable {A O : Type*} [Fintype O] (S : AmbiguousSetting A O)

/-- The curved contract `t_j = α φ_λ(x_j)` (definitionally `curvedWage (S.toModel F) α lam`). -/
noncomputable def curvedContract (α lam : ℝ) : O → ℝ :=
  fun j => α * curvedTransform lam (S.reward j)

/-- The affine-curved contract `t_j = α₀ + α₁ φ_λ(x_j)` (definitionally
`affineCurvedWage (S.toModel F) α₀ α₁ lam`). -/
noncomputable def affineCurvedContract (α₀ α₁ lam : ℝ) : O → ℝ :=
  fun j => α₀ + α₁ * curvedTransform lam (S.reward j)

/-- Reading B: distributions `F` compatible with `S` and with the transfers `T_a = Φ_a(λ)`. -/
def CompatibleAt (lam : ℝ) (T : A → ℝ) (F : A → StdSimplex ℝ O) : Prop :=
  S.Compatible F ∧ ∀ a, expectedUtility (fun j => curvedTransform lam (S.reward j)) (F a) = T a

/-- Reading B: the worst-case payoff of `t` over the distributions compatible with `S` and `T`. -/
noncomputable def worstCaseAt (lam : ℝ) (T : A → ℝ) (t : O → ℝ) : ℝ :=
  sInf {payoff (S.toModel F) t | (F) (_ : S.CompatibleAt lam T F)}

/-- Reading B: `S` is ambiguous (DRT's `IsAmbiguous`, verbatim, including `3 ≤ card O`) and some
distributions are compatible with `S` and `T`. -/
def IsAmbiguousAt (lam : ℝ) (T : A → ℝ) : Prop :=
  S.IsAmbiguous ∧ ∃ F, S.CompatibleAt lam T F

/-- Reading B: `α ≥ 0` gives an optimal curved contract of curvature `λ` under every `F`
compatible with `S` and `T`. -/
def IsOptimalCurvedAt (lam : ℝ) (T : A → ℝ) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ F, S.CompatibleAt lam T F → ∀ β ≥ 0,
    payoff (S.toModel F) (S.curvedContract β lam) ≤ payoff (S.toModel F) (S.curvedContract α lam)

/-- Reading A: `α ≥ 0` gives an optimal curved contract of curvature `λ` under every `F`
compatible with `S` (only `R` known). At `λ = 0` it is `IsOptimalLinear`. -/
def IsOptimalCurved (lam : ℝ) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ F, S.Compatible F → ∀ β ≥ 0,
    payoff (S.toModel F) (S.curvedContract β lam) ≤ payoff (S.toModel F) (S.curvedContract α lam)

end LinearContractTheory.AmbiguousSetting
