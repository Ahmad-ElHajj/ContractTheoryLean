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
# Showcase: curved contracts (Stage C)

Sources:
* `proposal.tex` (the curved family `t_j(α, λ) = α (e^{λ x_j} − 1)/λ`);
* `main.tex`, *Curved Contracts: Properties of the Model*: an **unverified, AI-written** report.
  Its numbered environments share one counter; "Prop 2" below is main.tex's Proposition 2
  (`prop:phi`), and so on;
* `blueprint/curved/PORTING.md`: the ports of the DRT claims of Stage B
  (`LinearContractTheory/Showcase.lean`) to curved contracts.

This file states every claim of `main.tex` (plus one contrast claim, and, in the last section,
the ported DRT claims) in the **claim/verdict format**. Each claim is a closed `def … : Prop`, and
the theorem `…_verdict` settles it. A verdict initially has the claim as its type and the proof
`sorry`; if the claim is refuted, the verdict's type becomes `¬ claim`. The `def` never changes:
false claims are kept as stated, never repaired. A comment `-- SUSPECT:` marks a claim that is
probably false, with the reason.

The model is DRT-Lean's (atlas-lean's hidden-action model; see `LinearContractTheory/Showcase.lean`),
and its objects are reused: `Model`, `expReward` (`R_a`), `welfare`, `IsSetting`, `Implements`,
`payoff`, `OPT`, `ALG` (main.tex's `LIN`), `MON`, `linearWage`, `MonotonelyImplementable`,
`OnUpperEnvelope`, `AmbiguousSetting`, ….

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

## Conventions

* **Binders.** `λ` is reserved in Lean, so curvatures are named `lam` (and `l` inside lambdas).
* **Universes.** Every claim quantifies over `A O : Type` (not `Type*`), so that each claim is a
  single proposition rather than a family indexed by universe levels; finite action and outcome
  types gain nothing from higher universes. The definitions themselves are universe-polymorphic.
* **Indices.** main.tex indexes actions and outcomes from 1; Lean's `Fin n` from 0, so main.tex's
  action `i` is `i − 1`. Where a claim names the first and the last action (Thm 17, Cor 27), the
  action type is `Fin (n + 1)`, with first action `0` and last action `Fin.last n`.
* **Reading conventions: monotonicity words** (orchestrator decision, fix pass 2). main.tex writes
  "non-decreasing"/"non-increasing" whenever it means weak monotonicity (Prop 7(b), 13(a), 13(c),
  Thm 17(c), 18, 26, Cor 28, Remark 8, …). So a **plain** "increasing"/"decreasing" (or
  "increases", or "in order of increasing …") in a main.tex claim is read as **strict**
  (`StrictMono`, `StrictAnti`, `StrictMonoOn`, `StrictAntiOn`, `<`), and an explicit
  "non-decreasing"/"non-increasing" stays weak (`Monotone`, `Antitone`, …). Words that are not
  "increasing"/"decreasing" ("shrinks monotonically" in Thm 17(a), "larger" in Prop 14(c)) keep
  their weak encoding. The ports are not affected (they follow Stage B). Re-encoded under this
  convention: `prop_carry_e` (Prop 13(e), "decreasing in `α`"), `prop_joint_c` (Prop 15(c), "this
  curve is decreasing"), `tp_exponential_family` (§5.2, "`θ_i, s_j` increasing"),
  `tp3_deterministic` (§5.2, "increasing `y_i`"), `ex_convex_curved` (Ex 35, "`U_2(λ)` increases
  from `1.4` … to `1.625`") and `ex_concave_curved` (Ex 36, "`U_A(λ)` … is decreasing in `λ`").
  "The increasing part" of the lower convex hull (Prop 13(a)) is a region of the hull, not a
  monotonicity claim; its encoding `OnLowerHullIncreasing` (a definition) is unchanged.
* **Implementability.** main.tex §1: `a` is *`λ`-implementable* iff some `α ≥ 0` makes `a` a best
  response (`M.BestResponse`, atlas-lean: no tie-breaking, no participation constraint). It is
  `lam ∈ curvatureSet M a`; *linearly implementable* is `0 ∈ curvatureSet M a`. The action that a
  given contract *induces* (the agent's choice, with ties broken for the principal, and IR) is
  `Implements`. Prop 13(c) ("the chosen action") is stated for every best response, which covers
  every tie-break.
* **Asymptotics.** Limits use `Filter.Tendsto` (`atTop`, `atBot`, `𝓝`, `𝓝[>]`), `f ∼ g` is
  `Asymptotics.IsEquivalent`, `O(λ²)` is `=O[𝓝 0]`, derivatives are `HasDerivAt`/`deriv`/
  `iteratedDeriv`, "convex/concave" is `ConvexOn`/`ConcaveOn`, "log-convex" is convexity of
  `Real.log ∘ f`, semicontinuity is `UpperSemicontinuous`. Zeros "counted with multiplicity" use
  `analyticOrderAt` (in `ℕ∞`, so that a function vanishing near a point has order `⊤` and cannot
  satisfy a finite bound by a junk value).
* **Exact values.** Every number of the examples was recomputed exactly. Values that main.tex
  gives as decimals but that are irrational are stated in closed form, and main.tex's rounding is
  stated as a separate bound (e.g. `|α − 0.60| < 0.005`). main.tex's `1.625` is `13/8`, etc.

## Departures from the letter of main.tex

* **Setting (user decision).** The base setting is DRT's `IsSetting M`: nonnegative rewards and
  A1–A3 (A1: expected rewards are distinct and a higher one costs more; A2: unique welfare
  maximizer; A3: a zero-cost action). main.tex's own setting is weaker (`c_1 = 0`, `c ≥ 0`,
  `x ≥ 0`). Each claim adds its own hypotheses (TP₃, distinct rows, …) as main.tex states them.
  Where main.tex writes `0 = c_1 < ⋯ < c_n`, the claim assumes `StrictMono M.cost`; with A3 and
  `c ≥ 0` this forces `c_1 = 0`.
* **Six exceptions**, stated under `IsWeakSetting` (nonnegative rewards, A2, A3, no A1), because
  A1 makes them vacuous, false or narrower than main.tex intends. Four are user decisions: Cor 21
  (`cor_equal_means`, `cor_equal_means_empty`), Example 20 (`ex_disconnected`), Example 37
  (`ex_nonmono`), and Prop 14(c) (`prop_breaks_c`, `prop_breaks_c_monotone`). The fifth, Prop 9(b)
  (`prop_orders_b`), is an orchestrator decision with the same rationale: a mean-preserving spread
  has the same mean, and A1 makes expected rewards injective, so under A1 only `i = k` would
  satisfy its hypothesis. The sixth, Prop 9(c) (`prop_orders_c`), is an orchestrator decision
  (audit round 1): A1 makes expected rewards distinct, which excludes the pairs with equal means,
  and those are exactly the case main.tex highlights after Prop 9 ("a linear contract cannot tell
  apart two actions with equal means"). The companion `cor_equal_means_nontrivial` (fix pass 2)
  keeps its original's weak setting.
* **Contrast claim (not in main.tex; user decision).** `contrast_breaks_c`: under A1–A3, for a
  fixed curvature, the expected reward of the implemented action is nondecreasing in `α`. It is
  the positive dual of `prop_breaks_c`.
* **Remark 23** (`rem_curved_vs_general`) is a statement about a concrete instance whose costs
  `(0, c_A, c_H)` range over `c_H ≤ c_A` too, a case A1 excludes. It is stated for the instance
  itself, without `IsSetting` (only `0 < c_A`, which its formula `log(c_H/c_A − 1)` needs).
* **Contract-shape claims** (Props 4, 5, 6, 14(d)) involve only the reward vector. They are stated
  for every nonnegative reward vector `x : O → ℝ`. Every such `x` on a **nonempty** `O` is the
  reward vector of a setting satisfying A1–A3 (e.g. with one action), so on a nonempty `O` this is
  the base setting's restriction. An empty `O` carries no law (`StdSimplex` is empty), hence no
  setting; the claims quantifying over every `Fintype O` include it anyway (there
  `maxReward x = 0`).
* **Examples** fix all data, so they assume only the instance predicate; the setting
  (`IsSetting` or, for Examples 20 and 37, `IsWeakSetting`) is the first conjunct of the claim.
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
  - Hypotheses added only to rule out junk values (division by zero, `log` of a nonpositive
    number, an infimum taken off `Λ_a`, a vacuous ratio claim) are flagged in the docstrings:
    Prop 6 (`∃ j, 0 < x j`), Prop 11 (`λ ≠ 0` for the lump sum), Prop 14(b) (`0 < R_a`),
    Prop 15(c) (`RewardLawsDiffer`), Cor 25 (`λ ∈ Λ_i`: `P_i` is junk off `Λ_i`), Cor 28
    (`0 < F_{2m}`), Prop 29 (`0 ≤ L`), Thm 31 (`0 < ALG` in (a), `0 < CUR` in (b), `0 < K` in
    (c)), Remark 23 (`0 < c_A`).
  - Other hypotheses or binders that differ from the letter of main.tex, each explained in its
    docstring: Prop 2(c) (`prop_phi_c`) lets `α` range over `ℝ` in the ODE clause (with `α ≥ 0`
    only, `−φ_λ` would solve the ODE outside the family and the clause would fail trivially);
    Prop 4, last sentence (`prop_limits_not_closed`), assumes `β > 0` (for `β = 0` both limits
    are the zero contract, which is curved); Prop 10, last sentence (`prop_extreme_positive`),
    restricts "any incentive constraint" to constraints against a cheaper action, `c_k < c_i`
    (otherwise `α = 0` may satisfy it); §5.2 (`tp_exponential_family`) states `b_j ≥ 0`, which
    main.tex leaves implicit.
  - **Two readings of Prop 5's last sentence.** "A strict subset of the monotone contracts" read
    literally (`prop_small_m_strict`, against `monotoneContractSet`) is trivially true for every
    `m ≥ 2`, so its hypothesis on `m` does no work. The contextual reading (`prop_small_m_strict_b`)
    compares with the contracts that are strictly monotone in the reward, pay `0` at reward `0`
    and a positive amount at every positive reward, plus the zero contract; Prop 5(a)–(c) are
    exactly its cases of equality.
  - "Piecewise linear" in Prop 13(a) (`prop_carry_a`): finitely many breakpoints, with `V_λ`
    affine on every interval of `[0, ∞)` whose interior avoids them. It is not encoded as "a
    maximum of finitely many affine functions", which is `V_λ`'s definition.
* **Ports.** The objects needed only by the ports (PORTING §1.2–§1.3) keep DRT's cap `α ∈ [0, 1]`
  (`curvedImpl`, `minShareCurved`, `Ncurved`; orchestrator decision 1), so that they reduce to the
  DRT objects at `λ = 0`. main.tex's own `Λ_a` and `P_a` keep `α ≥ 0`; both families coexist. The
  robust-optimality objects are defined in the namespace `LinearContractTheory.AmbiguousSetting`,
  so that dot notation `S.curvedContract …` works as in PORTING.
* **Ported claims** keep the hypotheses of their Stage B statements verbatim (`IsSetting`,
  `IsOrderedSetting`, `IsMLRPSetting`, `IsCostRangeSetting`, `IsAmbiguous`, the bucket ranges, …),
  and put `∀ lam` in front for a fixed-`λ` port. The departures, each flagged in its docstring:
  - **Added hypothesis**, Prop 3 (`port_proposition3`): `Monotone M.reward` (orchestrator
    decision 6, an encoding necessity). It ties the outcome order of first-order dominance to the
    rewards, which are all that curved contracts see; DRT's §2 convention assumes it.
  - **Ported hypotheses** (they mention `R` in its slope role, PORTING §1.4): Obs 3 and Obs 6
    (`port_observation3`, `port_observation6`) replace `R_a < R_{a'}` by `Φ_a(λ) < Φ_{a'}(λ)`,
    the condition that makes the indifference share well defined. Reading B of DRT §4
    (`port_lemma3_b`, `port_corollary5_b`, `port_optimalLinear_exists_b`, `port_theorem1_b`)
    replaces `IsAmbiguous` by `IsAmbiguousAt lam T`, and `IsOptimalLinear` by
    `IsOptimalCurvedAt lam T` (PORTING §1.3).
  - **Added hypothesis**, Cor 4 (a) (`port_corollary4_a`): the bijection also preserves `Φ(λ)`
    (DRT's "same `R`" carries both roles of `R`); `port_corollary4_b` is the literal port.
  - **Two readings** (both stated, orchestrator decisions 2, 4, 5): Lemma 1 and Cor 2 with welfare
    `R − c` (`_a`) and `Φ − c` (`_b`); DRT §4 in reading A (`_a`: the principal knows only `R`) and
    reading B (`_b`: it knows `R` and `Φ(λ)`; PORTING's primary reading); Props 5–8 and Lemma 7 as
    a supremum/infimum (`_a`) and as attained (`_b`). `optimalContract_exists` is attained in both
    of its ports: at a fixed curvature (`_a`: some `(α, λ)` attains `CURat λ` at the minimal
    payment `P_a(λ)`) and over all curvatures (`_b`: some curved contract attains `CUR`).
  - **Envelope tie-break** (orchestrator decision 3): in
    `OnUpperEnvelope` with slopes `Φ(λ)` (Lemmas 1, 2), ties go to the highest **slope** `Φ`.
    DRT's tie-break "highest `R_a`" carries both roles of `R`, and DRT justify it by the
    principal's choice. Under curved contracts the principal breaks agent ties by **welfare**
    `R − c` (at an agent tie, maximizing `R − αΦ` is maximizing `R − c`), which can differ from
    the highest slope; `port_lemma2` is expected false only because of this. A "principal
    tie-break" reading is stated as `port_lemma2_welfare` (C3 decision); it holds for every `α`
    and every model, and reduces to DRT's Lemma 2 at `λ = 0` (auditors A and C, round 2).
  - **Changed form**: Thm 1 reading A (`port_theorem1_a`) is in `∃`-form, since `IsOptimalCurved`
    can be unsatisfiable and DRT's implication form would then hold vacuously; Lemma 7 (a)
    (`port_lemma7_a`) writes the curved infimum directly, not via `minCurvedPayment` (orchestrator
    decision 8); Thm 7's conclusion `N = n` becomes `NcurvedAny M = n` (sup, orchestrator
    decision 7) and `Ncurved M lam = n` (fixed `λ`). Prop 3's "monotonely implementable" becomes
    `CurvedImplementable` (`Λ_a ≠ ∅`).

## Not included

* **Numerical observations** 19, 33 and 34 (§§5, 7.1): computer checks, not claims with proofs.
  In particular the abstract's "disconnected even under MLRP", which rests only on
  Observation 19. (The rest of the abstract and the §9 summary restate the results below.)
* **Open questions** 1–4 and the caveats of §10 ("Non-existence of optima", "Anchoring at zero",
  "What curvature is for"): commentary.
* **Informal remarks**: Remark 12 (information requirements), Remark 23's first sentence ("only
  through monotonicity failures or through the two-dimensionality of the family"; the rest of
  Remark 23 is `rem_curved_vs_general`), Remark 30 (shape of `U*`), Remark 32 except its last
  sentence (leakage, and "a hard instance … must defeat both limits"; the last sentence is
  `rem_small_m_loss`); the paragraph after Prop 9 (a restatement of 9(c), plus "tight in
  simulations"), the geometric paragraph after Prop 15 (the rotating lines; its formula `Φ_a'(0) = μ_{a,2}/2` is
  covered by Prop 7), the "cheap but brittle" paragraph after Thm 17, and the rule-of-thumb
  paragraph after Cor 25.
* **Complexity claims**: Prop 13(e) "found in `O(nm + n log n)` time" and Cor 27 "at most `n`
  one-dimensional root-finding problems" (no computational model).
* **Interpretive or non-assertive phrases**: Prop 4 "the closure … interpolates …"; Prop 5 "a
  two-dimensional surface" (its consequence, the strict inclusion, is stated); Prop 10 "differences
  between actions become exponentially small" (its consequence on `α` and the payment is stated);
  Prop 11 "a deterministic shift is the special case of Prop 2(f)" (a pointer); Prop 14(a)
  "curvature … can only pay off through the incentive constraints"; Prop 24 "so more convexity
  helps iff …" (a reading of the formula); Thm 17(b) "the sign of `λ̄_i` measures how far …";
  Cor 22 "the mixture may depend on `λ`" (a caveat, not an assertion); Remark 3(i)'s general fact
  that monotone absolutely continuous contracts have a rate (standard calculus); Remark 3(ii)
  "concave contracts make the agent act risk-averse …".
* The decimal approximations `(α*, λ*) ≈ (0.0347, 1.386)` and `t ≈ (0.075, 0.375, 1.575)` of
  Example 35 are stated exactly (`(log 4 / 40, log 4)`, `(3/40, 3/8, 63/40)`).
* **DRT claims not ported** (PORTING §5.4, the 9 G2 rows marked "none"; orchestrator decision 10):
  - `proposition1`, `proposition1_converse_fails` (DRT Prop 1: MLR implies FOSD, not conversely):
    facts about two distributions, with no contract. Their curved consequence (FOSD in the reward
    order gives `Φ_F(λ) ≥ Φ_G(λ)` for all `λ`) is main.tex Prop 9(a), `prop_orders_a`.
  - `optimalContract_exists_sparse` (DRT §2, App. A.3) and `lemma6` (DRT Lemma 6): sparsity
    ("at most `n − 1` positive payments") has no curved meaning, since a curved contract with
    `α > 0` pays at every outcome with positive reward.
  - `observation4` (DRT Obs 4): an identity for an arbitrary contract under a two-point law, with
    no linear contract. (Reading B of DRT §4 would need a three-point analogue with
    `span {1, x, φ_λ(x)}`, which belongs to main.tex Open question 4, excluded above.)
  - `example3`–`example6` (DRT Examples 3–6): MLRP facts about families of distributions, with no
    contract.

## Claims

| main.tex | claims |
|---|---|
| §1 eq. (1) | `sandwich` |
| §2 Prop 2 | `prop_phi_a`, `prop_phi_b`, `prop_phi_b_contract`, `prop_phi_c` … `prop_phi_h` |
| §2 Remark 3 | `rem_readings_rate`, `rem_readings_cara`, `rem_readings_units` |
| §2 Prop 4 | `prop_limits_a`, `prop_limits_b`, `prop_limits_c`, `prop_limits_not_closed` |
| §2 Prop 5 | `prop_small_m_a` … `prop_small_m_c`, `prop_small_m_strict`, `prop_small_m_strict_b` |
| §2 Prop 6 | `prop_expost`, `prop_expost_convex` |
| §3 Prop 7 | `prop_laplace`, `prop_laplace_a`, `prop_laplace_b`, `prop_laplace_c` |
| §3 Remark 8 | `rem_certainty_equiv`, `rem_certainty_equiv_monotone` |
| §3 Prop 9 | `prop_orders_a`, `prop_orders_b`, `prop_orders_c` |
| §3 Prop 10 | `prop_extreme_top`, `prop_extreme_bottom`, `prop_extreme_ranking`, `prop_extreme_positive` |
| §3 Prop 11 | `prop_noise` |
| §4 intro | `sec4_reduction` |
| §4 Prop 13 | `prop_carry_a` … `prop_carry_f` (`prop_carry_d` merged with the port of DRT Prop 2) |
| §4 Prop 14 | `prop_breaks_a`, `prop_breaks_b`, `prop_breaks_b_wlog`, `prop_breaks_b_exceed`, `prop_breaks_c_monotone`, `prop_breaks_c`, `prop_breaks_d`, `prop_breaks_e` |
| §4 Prop 15 | `prop_joint_a`, `prop_joint_b`, `prop_joint_c` |
| contrast | `contrast_breaks_c` |
| §5 Thm 16 | `thm_finite` |
| §5 Thm 17 | `thm_det`, `thm_det_equal_spacing`, `thm_det_a`, `thm_det_b`, `thm_det_c`, `thm_det_d` |
| §5.2 opening paragraph | `tp_exponential_family`, `tp3_deterministic` |
| §5 Thm 18 | `thm_tp3` |
| §5 Ex 20 | `ex_disconnected` |
| §5 Cor 21 | `cor_equal_means`, `cor_equal_means_empty` |
| §5 Cor 22 | `cor_never` |
| §5 Remark 23 | `rem_curved_vs_general` |
| §6 eq. (3) | `eq_payment`, `eq_payment_value` |
| §6 Prop 24 | `prop_elasticity`, `prop_elasticity_zero` |
| §6 Cor 25 | `cor_local` |
| §6 Thm 26 | `thm_mlrp` |
| §6 Cor 27 | `cor_candidates` |
| §6 Cor 28 | `cor_two` |
| §6 Prop 29 | `prop_usc`, `prop_usc_not_attained` |
| §7 Thm 31 | `thm_gaps`, `thm_gaps_a`, `thm_gaps_b`, `thm_gaps_c` |
| §7 Remark 32, last sentence | `rem_small_m_loss` |
| §8 Ex 35 | `ex_convex_values`, `ex_convex_curved`, `ex_convex_optimum` |
| §8 Ex 36 | `ex_concave_linear`, `ex_concave_curved`, `ex_concave_values` |
| §8 Ex 37 | `ex_nonmono` |

### Ported DRT claims (last section)

Grouped as in PORTING §2. Names are `port_<Stage B name>`, with `_a`/`_b` for PORTING's ports (a)
and (b) of a row; for the four DRT §4 rows (Lemma 3, Cor 5, `optimalLinear_exists`, Thm 1), `_a`
is reading A and `_b` reading B. "Expected" is PORTING's expected verdict (true, **false**, open
or unclear), listed in the order of the claims; the claims are stated faithfully either way.

**G1: linear-contract claims, ported** (28 rows, 44 claims).

| DRT (PORTING row) | claims | expected |
|---|---|---|
| Obs 1 (#6) | `port_observation1` | true |
| §3, `α ≤ 1` w.l.o.g. (#7) | `port_linearShare_le_one_wlog_a` (fixed λ), `port_linearShare_le_one_wlog_b` (sup) | **false**, **false** |
| Obs 2 (#8) | `port_observation2` | **false** |
| App. D.1, Obs 3 example (#10) | `port_observation3_example` | **false** |
| §3, enumeration of `I_N` (#11) | `port_exists_linImplEnum` | true |
| Lemma 1 (#12) | `port_lemma1_a` (welfare `R − c`), `port_lemma1_b` (`Φ − c`) | **false**, true |
| Lemma 2 (#13) | `port_lemma2` | **false** |
| Cor 1 (#14) | `port_corollary1` | **false** |
| Cor 2 (#15) | `port_corollary2_a` (welfare `R − c`), `port_corollary2_b` (`Φ − c`) | **false**, true |
| Cor 3 (#16) | `port_corollary3` | true |
| Cor 4 (#17) | `port_corollary4_a` (`Φ` preserved), `port_corollary4_b` (literal) | true, **false** |
| Obs 5 (#19) | `port_observation5` | true |
| Lemma 3 (#20) | `port_lemma3_a` (reading A), `port_lemma3_b` (reading B) | true, **false** |
| Cor 5 (#21) | `port_corollary5_a` (reading A), `port_corollary5_b` (reading B) | true, true |
| §4, optimal linear contract exists (#22) | `port_optimalLinear_exists_a` (reading A), `port_optimalLinear_exists_b` (reading B) | **false**, true |
| Thm 1 (#23) | `port_theorem1_a` (reading A), `port_theorem1_b` (reading B) | **false**, **false** |
| Obs 6 (#24) | `port_observation6` | **false** |
| Lemma 4 (#25) | `port_lemma4` | **false** |
| Lemma 5 (#26) | `port_lemma5` | **false** |
| Thm 2 (#27) | `port_theorem2_a` (fixed λ), `port_theorem2_b` (sup) | **false**, true |
| Thm 2, welfare (#28) | `port_theorem2_welfare_a` (fixed λ), `port_theorem2_welfare_b` (sup) | **false**, true |
| Thm 3 (#29) | `port_theorem3_a` (sup), `port_theorem3_b` (fixed λ) | **false**, true |
| Thm 7 (#30) | `port_theorem7_a` (sup), `port_theorem7_b` (fixed λ) | **false**, true |
| Thm 4 (#31) | `port_theorem4_a` (fixed λ), `port_theorem4_b` (sup) | **false**, true |
| Cor 6 (#32) | `port_corollary6_a` (sup), `port_corollary6_b` (fixed λ) | open, unclear |
| Thm 5 (#33) | `port_theorem5_a` (fixed λ), `port_theorem5_b` (sup) | **false**, true |
| Cor 7 (#34) | `port_corollary7_a` (sup), `port_corollary7_b` (fixed λ) | open, unclear |
| Ex 2 (#49) | `port_example2` | true |

**G2: claims that never mention linear contracts** (18 rows; 9 ported, as 15 claims; 9 not
ported, listed under "Not included").

| DRT (PORTING row) | claims | expected |
|---|---|---|
| §2, no rejection under limited liability (#3) | `port_exists_implements_of_limitedLiability` | true |
| §2, an optimal contract exists (#4) | `port_optimalContract_exists_a` (fixed λ), `port_optimalContract_exists_b` (sup, attained) | true, **false** |
| Prop 3 (#37) | `port_proposition3` | **false** |
| Prop 5 (#43) | `port_proposition5_a` (`CUR = OPT`), `port_proposition5_b` (attained) | **false**, **false** |
| Lemma 7 (#44) | `port_lemma7_a` (infimum), `port_lemma7_b` (attained) | **false**, **false** |
| Prop 6 (#45) | `port_proposition6_a` (`CUR = OPT`), `port_proposition6_b` (attained) | **false**, **false** |
| Prop 7 (#46) | `port_proposition7_a` (`CUR = OPT`), `port_proposition7_b` (attained) | true, **false** |
| Prop 8 (#47) | `port_proposition8_a` (`CUR = OPT`), `port_proposition8_b` (attained) | **false**, **false** |
| Ex 1 (#48) | `port_example1` | true |

**G3: ports that coincide with a main.tex claim** (3 rows, 2 claims here; orchestrator
decision 9).

| DRT (PORTING row) | claims | expected |
|---|---|---|
| Obs 3 (#9) | `port_observation3` (kept beside main.tex Prop 15(c), `prop_joint_c`) | true |
| Thm 6 (#35) | `port_theorem6` (kept beside main.tex Thm 31(b), `thm_gaps_b`) | true |
| Prop 2 (#36) | merged into main.tex Prop 13(d), `prop_carry_d` (stated once, citing both) | true |

### Companions and variants (fix pass 2; not in main.tex or DRT)

Orchestrator decisions (delegated by the user). Each is stated beside its original, which stays
unchanged; a companion adds exactly the hypothesis that excludes the audit's counterexample to the
original (round 1), or states the true local, iff or split form. Each docstring starts with
"Companion (repaired variant) of …" or "Variant of port …". "Expected" is the auditors' analysis.

| original | companion or variant | what changes | expected |
|---|---|---|---|
| `prop_limits_b` (Prop 4(b)) | `prop_limits_b_pos` | `0 < x_max` | true |
| `prop_limits_not_closed` (Prop 4) | `prop_limits_not_closed_iff` | iff `x` has two distinct positive values; `[Nonempty O]` | true |
| `prop_extreme_top` (Prop 10) | `prop_extreme_top_pos` | `0 < x̄_a` | true |
| `prop_carry_e` (Prop 13(e), strict reading) | `prop_carry_e_pos` | `0 < R_a` in the first conjunct | true |
| `prop_breaks_a` (Prop 14(a)) | `prop_breaks_a_pos` | `0 < R_a` | true |
| `cor_equal_means` (Cor 21) | `cor_equal_means_nontrivial` | `RewardLawsDiffer` in the spread conjuncts | true |
| `rem_curved_vs_general` (Remark 23) | `rem_curved_vs_general_ne` | `c_A ≠ c_H` | true |
| `cor_local` (Cor 25) | `cor_local_near_zero` | `R_k = 0` part only for `|λ| < δ` | true |
| `cor_two` (Cor 28) | `cor_two_value` | drops the non-attainment conjunct | true |
| `cor_two` (Cor 28) | `cor_two_strict` | non-attainment under `R_1 < OPT` | true |
| `port_lemma2` (DRT Lemma 2) | `port_lemma2_welfare` | envelope tie-break by welfare (`OnUpperEnvelopeWelfare`) | true |
| `port_theorem3_a` (DRT Thm 3) | `port_theorem3_a_ge3` | `3 ≤ n` | false (by `mlrp_gap_upper`) |
| `port_theorem7_a` (DRT Thm 7) | `port_theorem7_a_ge3` | `3 ≤ n` | false (by `mlrp_gap_upper`) |
| — (new, auditor E, round 2) | `mlrp_gap_upper` | `OPT ≤ (n − 1)·CUR` under MLRP, `n ≥ 2` | true (paper proof, checked by 4 auditors) |
| `port_lemma7_a` (DRT Lemma 7) | `port_lemma7_a_strict` | `StrictMono M.reward` | true (likely) |
| `port_proposition6_a` (DRT Prop 6) | `port_proposition6_a_strict` | `StrictMono M.reward` | true (likely) |
| `port_proposition8_a` (DRT Prop 8) | `port_proposition8_a_strict` | `StrictMono M.reward` | true (likely) |

Counts: 93 main.tex claims (§1: 1, §2: 23, §3: 14, §4: 18, §5: 15, §6: 10, §7: 5, §8: 7;
audit round 1 added `prop_small_m_strict_b` and `rem_small_m_loss`), 1 contrast claim, and
61 ported claims (G1: 44, G2: 15, G3: 2); with DRT Prop 2's port, merged
into `prop_carry_d`, these are PORTING's 62 ports. PORTING's expectations for the 61 ported
claims: 24 true, 33 false, 2 open, 2 unclear. Fix pass 2 added 16 companions and variants
(10 of main.tex claims, 6 of ports), listed above. Audit round 2 added one new claim,
`mlrp_gap_upper` (auditor E: under MLRP, `OPT ≤ (n − 1)·CUR`; with `port_theorem6` the factor
`n − 1` is tight). Total: 172 claims, each with a verdict.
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

namespace CurvedContracts

/-! ## main.tex claims -/

/-! ### §1 Setting and conventions -/

/-- **main.tex §1, eq. (1).** "Since linear ⊂ curved ⊂ monotone, `LIN ≤ CUR ≤ MON ≤ OPT ≤ W`."
Monotone contracts (`MON`) are monotone in the outcome order, which `Monotone M.reward` ties to
the rewards. -/
def sandwich : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsSetting M → Monotone M.reward →
      ALG M ≤ CUR M ∧ CUR M ≤ MON M ∧ MON M ≤ OPT M ∧ OPT M ≤ maxWelfare M

theorem sandwich_verdict : sandwich := by
  sorry

/-! ### §2 The transformation `φ_λ` -/

/-- **main.tex Prop 2(a) (integral form).** For `y ≥ 0`, `φ_λ(y) = ∫_0^y e^{λs} ds`. -/
def prop_phi_a : Prop :=
  ∀ lam y : ℝ, 0 ≤ y → curvedTransform lam y = ∫ s in (0 : ℝ)..y, Real.exp (lam * s)

theorem prop_phi_a_verdict : prop_phi_a := by
  sorry

/-- **main.tex Prop 2(b) (normalisation and monotonicity).** `φ_λ(0) = 0`, `φ_λ'(0) = 1`, and
`φ_λ'(y) = e^{λy} > 0` for `y ≥ 0`. -/
def prop_phi_b : Prop :=
  ∀ lam : ℝ, curvedTransform lam 0 = 0 ∧ HasDerivAt (curvedTransform lam) 1 0 ∧
    ∀ y : ℝ, 0 ≤ y →
      HasDerivAt (curvedTransform lam) (Real.exp (lam * y)) y ∧ 0 < Real.exp (lam * y)

theorem prop_phi_b_verdict : prop_phi_b := by
  sorry

/-- **main.tex Prop 2(b), consequences.** "Hence every curved contract is non-negative (limited
liability holds automatically), pays `0` at reward `0`, and is a strictly monotone contract when
`α > 0`." -/
def prop_phi_b_contract : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α lam : ℝ, 0 ≤ α →
      Model.LimitedLiability (curvedWage M α lam) ∧
      (∀ j, M.reward j = 0 → curvedWage M α lam j = 0) ∧
      (0 < α → ∀ j j', M.reward j < M.reward j' → curvedWage M α lam j < curvedWage M α lam j')

theorem prop_phi_b_contract_verdict : prop_phi_b_contract := by
  sorry

/-- **main.tex Prop 2(c) (curvature).** For `y ≥ 0`, `φ_λ''(y) = λ e^{λy}`; `φ_λ` is convex (on
`[0, ∞)`) iff `λ ≥ 0` and concave iff `λ ≤ 0`; `φ_λ''/φ_λ' ≡ λ`; and the functions `α φ_λ` are
exactly the solutions of `t'' = λ t'`, `t(0) = 0`.

The ODE is read on `ℝ` (twice differentiable `t : ℝ → ℝ`) and `α` ranges over `ℝ`: with `α ≥ 0`
only, `−φ_λ` would be a solution outside the family and the claim would fail trivially. -/
def prop_phi_c : Prop :=
  ∀ lam : ℝ,
    (∀ y : ℝ, 0 ≤ y → HasDerivAt (deriv (curvedTransform lam)) (lam * Real.exp (lam * y)) y) ∧
    (ConvexOn ℝ (Set.Ici 0) (curvedTransform lam) ↔ 0 ≤ lam) ∧
    (ConcaveOn ℝ (Set.Ici 0) (curvedTransform lam) ↔ lam ≤ 0) ∧
    (∀ y : ℝ, 0 ≤ y →
      deriv (deriv (curvedTransform lam)) y / deriv (curvedTransform lam) y = lam) ∧
    ∀ t : ℝ → ℝ,
      (Differentiable ℝ t ∧ Differentiable ℝ (deriv t) ∧
          (∀ y, deriv (deriv t) y = lam * deriv t y) ∧ t 0 = 0) ↔
        ∃ α : ℝ, t = fun y => α * curvedTransform lam y

theorem prop_phi_c_verdict : prop_phi_c := by
  sorry

/-- **main.tex Prop 2(d) (monotone and convex in `λ`).** For `y > 0`,
`∂^k_λ φ_λ(y) = ∫_0^y s^k e^{λs} ds > 0` for every `k ≥ 0`; so `λ ↦ φ_λ(y)` is strictly
increasing and convex, with `φ_λ(y) → 0` as `λ → −∞` and `→ ∞` as `λ → +∞`. -/
def prop_phi_d : Prop :=
  ∀ y : ℝ, 0 < y →
    (∀ (k : ℕ) (lam : ℝ),
      iteratedDeriv k (fun l => curvedTransform l y) lam =
          ∫ s in (0 : ℝ)..y, s ^ k * Real.exp (lam * s) ∧
        0 < iteratedDeriv k (fun l => curvedTransform l y) lam) ∧
    StrictMono (fun l => curvedTransform l y) ∧
    ConvexOn ℝ Set.univ (fun l => curvedTransform l y) ∧
    Tendsto (fun l => curvedTransform l y) atBot (𝓝 0) ∧
    Tendsto (fun l => curvedTransform l y) atTop atTop

theorem prop_phi_d_verdict : prop_phi_d := by
  sorry

/-- **main.tex Prop 2(e) (cap).** For `λ < 0` and `y ≥ 0`, `φ_λ(y) < 1/|λ|`: a concave curved
contract never pays more than `α/|λ|`. -/
def prop_phi_e : Prop :=
  ∀ lam y : ℝ, lam < 0 → 0 ≤ y →
    curvedTransform lam y < 1 / |lam| ∧ ∀ α : ℝ, 0 ≤ α → α * curvedTransform lam y ≤ α / |lam|

theorem prop_phi_e_verdict : prop_phi_e := by
  sorry

/-- **main.tex Prop 2(f) (translation).** `φ_λ(y + s) = φ_λ(s) + e^{λs} φ_λ(y)` (for `y ≥ 0`;
main.tex puts no condition on `s`). -/
def prop_phi_f : Prop :=
  ∀ lam y s : ℝ, 0 ≤ y →
    curvedTransform lam (y + s) = curvedTransform lam s + Real.exp (lam * s) * curvedTransform lam y

theorem prop_phi_f_verdict : prop_phi_f := by
  sorry

/-- **main.tex Prop 2(g) (scaling).** `φ_λ(k y) = k φ_{kλ}(y)` for `k > 0` (and `y ≥ 0`). -/
def prop_phi_g : Prop :=
  ∀ lam y k : ℝ, 0 ≤ y → 0 < k → curvedTransform lam (k * y) = k * curvedTransform (k * lam) y

theorem prop_phi_g_verdict : prop_phi_g := by
  sorry

/-- **main.tex Prop 2(h) (total positivity).** For `0 < y < y'`, the ratio `φ_λ(y)/φ_λ(y')` is
strictly decreasing in `λ`, with limit `1` as `λ → −∞`, value `y/y'` at `λ = 0`, and limit `0` as
`λ → +∞`. -/
def prop_phi_h : Prop :=
  ∀ y y' : ℝ, 0 < y → y < y' →
    StrictAnti (fun l => curvedTransform l y / curvedTransform l y') ∧
    Tendsto (fun l => curvedTransform l y / curvedTransform l y') atBot (𝓝 1) ∧
    curvedTransform 0 y / curvedTransform 0 y' = y / y' ∧
    Tendsto (fun l => curvedTransform l y / curvedTransform l y') atTop (𝓝 0)

theorem prop_phi_h_verdict : prop_phi_h := by
  sorry

/-- **main.tex Remark 3(i) (marginal commission).** Curved contracts are exactly the contracts
`t(x) = ∫_0^x w(s) ds` with a **log-linear** rate `log w(s) = log α + λ s`: for a continuous
positive rate `w` and `α > 0`, the contract with rate `w` is the curved contract `(α, λ)` on
`[0, ∞)` iff `log w` is the line with intercept `log α` and slope `λ` there. -/
def rem_readings_rate : Prop :=
  ∀ w : ℝ → ℝ, Continuous w → (∀ s, 0 < w s) → ∀ α lam : ℝ, 0 < α →
    ((∀ x : ℝ, 0 ≤ x → ∫ s in (0 : ℝ)..x, w s = α * curvedTransform lam x) ↔
      ∀ s : ℝ, 0 ≤ s → Real.log (w s) = Real.log α + lam * s)

theorem rem_readings_rate_verdict : rem_readings_rate := by
  sorry

/-- **main.tex Remark 3(ii) (CARA).** `φ_λ` is the CARA utility with absolute risk aversion `−λ`
(its Arrow–Pratt coefficient `−φ_λ''/φ_λ'` is `−λ`), and a risk-neutral agent facing `(α, λ)`
chooses as an agent maximizing `α E[u(x)] − c_a` with `u = φ_λ`. -/
def rem_readings_cara : Prop :=
  (∀ lam y : ℝ, 0 ≤ y →
    -(deriv (deriv (curvedTransform lam)) y / deriv (curvedTransform lam) y) = -lam) ∧
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (a : A), 0 ≤ α →
      (M.BestResponse (curvedWage M α lam) a ↔
        ∀ b, α * M.payment (fun j => curvedTransform lam (M.reward j)) b - M.cost b ≤
          α * M.payment (fun j => curvedTransform lam (M.reward j)) a - M.cost a)

theorem rem_readings_cara_verdict : rem_readings_cara := by
  sorry

/-- **main.tex Remark 3(iii) (units).** For `k > 0` and `G_k = (k c, F, k x)`: the contract
`(α, λ/k)` on `G_k` pays `k` times what `(α, λ)` pays on `G` and induces the same behaviour (the
same best responses and the same implemented actions), and optimal curvatures scale as
`λ*(G_k) = λ*(G)/k` (`CURat G_k (λ/k) = k · CURat G λ`, and `λ` is an optimal curvature of `G` iff
`λ/k` is one of `G_k`). -/
def rem_readings_units : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (k : ℝ) (hk : 0 < k),
      (∀ (α lam : ℝ) (j : O),
        curvedWage (scaledModel M k hk.le) α (lam / k) j = k * curvedWage M α lam j) ∧
      (∀ (α lam : ℝ) (a : A),
        (scaledModel M k hk.le).BestResponse (curvedWage (scaledModel M k hk.le) α (lam / k)) a ↔
          M.BestResponse (curvedWage M α lam) a) ∧
      (∀ (α lam : ℝ) (a : A),
        Implements (scaledModel M k hk.le) (curvedWage (scaledModel M k hk.le) α (lam / k)) a ↔
          Implements M (curvedWage M α lam) a) ∧
      (∀ lam : ℝ, CURat (scaledModel M k hk.le) (lam / k) = k * CURat M lam) ∧
      ∀ lam : ℝ,
        (CURat M lam = CUR M ↔ CURat (scaledModel M k hk.le) (lam / k) = CUR (scaledModel M k hk.le))

theorem rem_readings_units_verdict : rem_readings_units := by
  sorry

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

theorem prop_limits_b_verdict : prop_limits_b := by
  sorry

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

theorem prop_limits_not_closed_verdict : prop_limits_not_closed := by
  sorry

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

/-- **main.tex Prop 5(a) (`m ≤ 3`).** With `m = 2` outcomes and `x_1 = 0 < x_2`: curved contracts
`=` linear contracts `= {t : t_1 = 0, t_2 ≥ 0}`, and `λ` is redundant (each curvature alone gives
the whole family). -/
def prop_small_m_a : Prop :=
  ∀ x : Fin 2 → ℝ, x 0 = 0 → 0 < x 1 →
    curvedContractSet x = linearContractSet x ∧
      linearContractSet x = {t | t 0 = 0 ∧ 0 ≤ t 1} ∧
      ∀ lam : ℝ,
        {t | ∃ α : ℝ, 0 ≤ α ∧ t = fun j => α * curvedTransform lam (x j)} = curvedContractSet x

theorem prop_small_m_a_verdict : prop_small_m_a := by
  sorry

/-- **main.tex Prop 5(b).** With `m = 2` and `0 < x_1 < x_2`: curved contracts
`= {t : 0 < t_1 < t_2} ∪ {0}`. -/
def prop_small_m_b : Prop :=
  ∀ x : Fin 2 → ℝ, 0 < x 0 → x 0 < x 1 →
    curvedContractSet x = {t | 0 < t 0 ∧ t 0 < t 1} ∪ {0}

theorem prop_small_m_b_verdict : prop_small_m_b := by
  sorry

/-- **main.tex Prop 5(c).** With `m = 3` and `0 = x_1 < x_2 < x_3`: curved contracts
`= {t : t_1 = 0 < t_2 < t_3} ∪ {0}`. -/
def prop_small_m_c : Prop :=
  ∀ x : Fin 3 → ℝ, x 0 = 0 → x 0 < x 1 → x 1 < x 2 →
    curvedContractSet x = {t | t 0 = 0 ∧ 0 < t 1 ∧ t 1 < t 2} ∪ {0}

theorem prop_small_m_c_verdict : prop_small_m_c := by
  sorry

/-- **main.tex Prop 5, last sentence (literal reading).** With distinct (nonnegative) rewards, for
`m ≥ 4` outcomes, or `m = 3` with `x_1 > 0` (all rewards positive), the curved family is a strict
subset of the monotone contracts.

**Two readings** are stated. This one compares with all monotone contracts
(`monotoneContractSet`: nonnegative and weakly monotone in the reward). It is trivially true, and
for every `m ≥ 2`: the constant contract `1` is monotone but not curved as soon as two rewards
differ, so the hypothesis on `m` does no work. The contextual reading, under which Prop 5(a)–(c)
are exactly the cases of equality, is `prop_small_m_strict_b`. -/
def prop_small_m_strict : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) → curvedContractSet x ⊂ monotoneContractSet x

theorem prop_small_m_strict_verdict : prop_small_m_strict := by
  sorry

/-- **main.tex Prop 5, last sentence (contextual reading).** With distinct (nonnegative) rewards,
for `m ≥ 4` outcomes, or `m = 3` with `x_1 > 0` (all rewards positive), the curved family is a
strict subset of the contracts that are **strictly** monotone in the reward, pay `0` at
reward `0` and a positive amount at every positive reward, together with the zero contract.

**Two readings** are stated; the literal one is `prop_small_m_strict`. This one follows the
context (auditor D, round 1): Prop 5 is titled "curved contracts are *everything* when `m ≤ 3`",
its parts (a)–(c) identify the curved family with exactly this class (`{t_1 = 0 < t_2 < t_3} ∪ {0}`
and so on), and the §9 summary says curved contracts "coincide with (strictly) monotone contracts
when `m ≤ 3` with a zero outcome". So "a strict subset" contrasts with those cases of equality.
The class requires a positive payment at every positive reward (audit round 2, auditors B, D, E):
without it, `(−1, 0, 1)` at `x = (1, 2, 3)` would witness the strict inclusion trivially, and
Prop 5(b) would not be a case of equality. With it, Prop 5(a)–(c) are exactly the equality
cases. -/
def prop_small_m_strict_b : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) →
      curvedContractSet x ⊂
        {t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
          ∀ j j', x j < x j' → t j < t j'} ∪ {0}

theorem prop_small_m_strict_b_verdict : prop_small_m_strict_b := by
  sorry

/-- **main.tex Prop 6 (ex-post affordability).** Linear contracts with `α ≤ 1` satisfy
`t_j ≤ x_j`. For curved contracts (`α ≥ 0`), with `x⁺_min` the smallest positive reward:
`t_j ≤ x_j ∀ j` iff `α ≤ x_max/φ_λ(x_max)` (`≤ 1`) when `λ > 0`, and iff
`α ≤ x⁺_min/φ_λ(x⁺_min)` (`≥ 1`) when `λ < 0`.

The curved part assumes some reward is positive: `x⁺_min` must exist, and otherwise
`x_max/φ_λ(x_max)` is the junk value `0/0 = 0`. -/
def prop_expost : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) →
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ j, α * x j ≤ x j) ∧
    ((∃ j, 0 < x j) → ∀ α lam : ℝ, 0 ≤ α →
      (0 < lam →
        ((∀ j, α * curvedTransform lam (x j) ≤ x j) ↔
          α ≤ maxReward x / curvedTransform lam (maxReward x)) ∧
        maxReward x / curvedTransform lam (maxReward x) ≤ 1) ∧
      (lam < 0 →
        ((∀ j, α * curvedTransform lam (x j) ≤ x j) ↔
          α ≤ minPosReward x / curvedTransform lam (minPosReward x)) ∧
        1 ≤ minPosReward x / curvedTransform lam (minPosReward x)))

theorem prop_expost_verdict : prop_expost := by
  sorry

/-- **main.tex Prop 6, last sentence.** "A convex contract with `α` close to `1` pays more than the
realised reward on high outcomes": for `λ > 0` there is `δ > 0` such that every `α > 1 − δ` pays
more than `x_max` at the top outcome. -/
def prop_expost_convex : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → (∃ j, 0 < x j) →
    ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∀ α : ℝ, 1 - δ < α → maxReward x < α * curvedTransform lam (maxReward x)

theorem prop_expost_convex_verdict : prop_expost_convex := by
  sorry

/-! ### §3 The expected transfer `Φ_a(λ)` -/

/-- **main.tex Prop 7 (survival-function representation).** For every action `a` and `λ`,
`Φ_a(λ) = ∫_0^∞ e^{λs} S_a(s) ds = ∑_{k ≥ 1} μ_{a,k} λ^{k−1}/k!`. -/
def prop_laplace : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ (a : A) (lam : ℝ),
    expTransfer M lam a = ∫ s in Set.Ioi (0 : ℝ), Real.exp (lam * s) * survival M a s ∧
      HasSum (fun k : ℕ => moment M (k + 1) a / (k + 1).factorial * lam ^ k)
        (expTransfer M lam a)

theorem prop_laplace_verdict : prop_laplace := by
  sorry

/-- **main.tex Prop 7(a).** Assuming `R_a > 0`:
`Φ_a^{(k)}(λ) = ∫_0^∞ s^k e^{λs} S_a(s) ds > 0` for all `k ≥ 0`, so `Φ_a` is positive, strictly
increasing and convex in `λ` (absolutely monotone). -/
def prop_laplace_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      (∀ (k : ℕ) (lam : ℝ),
        iteratedDeriv k (fun l => expTransfer M l a) lam =
            ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (lam * s) * survival M a s ∧
          0 < iteratedDeriv k (fun l => expTransfer M l a) lam) ∧
      (∀ lam, 0 < expTransfer M lam a) ∧ StrictMono (fun l => expTransfer M l a) ∧
      ConvexOn ℝ Set.univ (fun l => expTransfer M l a)

theorem prop_laplace_a_verdict : prop_laplace_a := by
  sorry

/-- **main.tex Prop 7(b).** Assuming `R_a > 0`: `Φ_a` is log-convex in `λ`; the curvature
elasticity is `η_a(λ) = ∫ s e^{λs} S_a / ∫ e^{λs} S_a`, with `η_a(0) = μ_{a,2}/(2 R_a)`, and it is
non-decreasing in `λ`. -/
def prop_laplace_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      ConvexOn ℝ Set.univ (fun l => Real.log (expTransfer M l a)) ∧
      (∀ lam, curvatureElasticity M lam a =
        (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (lam * s) * survival M a s) /
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (lam * s) * survival M a s) ∧
      curvatureElasticity M 0 a = moment M 2 a / (2 * expReward M a) ∧
      Monotone (fun l => curvatureElasticity M l a)

theorem prop_laplace_b_verdict : prop_laplace_b := by
  sorry

/-- **main.tex Prop 7(c) (Jensen).** Assuming `R_a > 0`: `Φ_a(λ) ≥ φ_λ(R_a) ≥ R_a` for `λ ≥ 0`,
and `Φ_a(λ) ≤ φ_λ(R_a) ≤ R_a` for `λ ≤ 0`. -/
def prop_laplace_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      (∀ lam : ℝ, 0 ≤ lam →
        curvedTransform lam (expReward M a) ≤ expTransfer M lam a ∧
          expReward M a ≤ curvedTransform lam (expReward M a)) ∧
      ∀ lam : ℝ, lam ≤ 0 →
        expTransfer M lam a ≤ curvedTransform lam (expReward M a) ∧
          curvedTransform lam (expReward M a) ≤ expReward M a

theorem prop_laplace_c_verdict : prop_laplace_c := by
  sorry

/-- **main.tex Remark 8 (certainty equivalents), first part.** `Φ_a(λ) = φ_λ(κ_a(λ))`, so for fixed
`λ` the ranking of actions by expected transfer is the ranking by `κ_a(λ)`. -/
def rem_certainty_equiv : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    (∀ lam, expTransfer M lam a = curvedTransform lam (certaintyEquiv M lam a)) ∧
    ∀ (lam : ℝ) (b : A),
      expTransfer M lam a ≤ expTransfer M lam b ↔ certaintyEquiv M lam a ≤ certaintyEquiv M lam b

theorem rem_certainty_equiv_verdict : rem_certainty_equiv := by
  sorry

/-- **main.tex Remark 8, second part.** `κ_a` is non-decreasing in `λ` and moves from `min supp`
(`λ → −∞`) through the mean (`λ = 0`, by definition) to `max supp` (`λ → +∞`) of the reward
distribution of `a`. -/
def rem_certainty_equiv_monotone : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    Monotone (fun l => certaintyEquiv M l a) ∧
      Tendsto (fun l => certaintyEquiv M l a) atBot (𝓝 (bottomReward M a)) ∧
      Tendsto (fun l => certaintyEquiv M l a) atTop (𝓝 (topReward M a))

theorem rem_certainty_equiv_monotone_verdict : rem_certainty_equiv_monotone := by
  sorry

/-- **main.tex Prop 9(a) (stochastic orders).** If the reward of `i` first-order stochastically
dominates that of `k`, then `Φ_i(λ) ≥ Φ_k(λ)` for all `λ`, and `Φ_i − Φ_k` is non-decreasing,
convex and log-convex in `λ`. (If the two reward laws coincide, `Φ_i − Φ_k ≡ 0`, which counts as
log-convex; Lean's `log 0 = 0` agrees.) -/
def prop_orders_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i k : A,
    RewardDominates M i k →
      (∀ lam, expTransfer M lam k ≤ expTransfer M lam i) ∧
      Monotone (fun l => expTransfer M l i - expTransfer M l k) ∧
      ConvexOn ℝ Set.univ (fun l => expTransfer M l i - expTransfer M l k) ∧
      ConvexOn ℝ Set.univ (fun l => Real.log (expTransfer M l i - expTransfer M l k))

theorem prop_orders_a_verdict : prop_orders_a := by
  sorry

/-- **main.tex Prop 9(b)** (weak setting: A2, A3, no A1; orchestrator decision). If the reward of
`i` is a mean-preserving spread of that of `k`, then `Φ_i(λ) ≥ Φ_k(λ)` for `λ ≥ 0`,
`Φ_i(λ) ≤ Φ_k(λ)` for `λ ≤ 0`, with equality at `λ = 0`.

Under A1 the claim would be vacuous: a mean-preserving spread has the same mean, and A1 makes
expected rewards injective, so only `i = k` would satisfy the hypothesis. -/
def prop_orders_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    IsMeanPreservingSpread M i k →
      (∀ lam, 0 ≤ lam → expTransfer M lam k ≤ expTransfer M lam i) ∧
      (∀ lam, lam ≤ 0 → expTransfer M lam i ≤ expTransfer M lam k) ∧
      expTransfer M 0 i = expTransfer M 0 k

theorem prop_orders_b_verdict : prop_orders_b := by
  sorry

/-- **main.tex Prop 9(c) (separation)** (weak setting: A2, A3, no A1; orchestrator decision, audit
round 1). If the reward distributions of `i` and `k` differ, `Φ_i(λ) = Φ_k(λ)` for at most `m − 2`
values of `λ`, counted with multiplicity; more precisely, at most the number of sign changes of
`s ↦ S_i(s) − S_k(s)`.

"Counted with multiplicity" is the sum, over any finite set of curvatures, of the orders of
vanishing (`analyticOrderAt`, in `ℕ∞`) of `Φ_i − Φ_k`; the refinement is read with multiplicity
too (main.tex's "the number of such `λ`" refers to the same count). `m − 2` is written as
`sum + 2 ≤ m` to avoid truncated subtraction.

Stated under `IsWeakSetting`, the sixth weak-setting exception: A1 makes expected rewards
distinct, which would exclude the pairs with equal means (`Φ_i(0) = Φ_k(0)`), exactly the case
main.tex highlights after Prop 9 ("a linear contract cannot tell apart two actions with equal
means"). -/
def prop_orders_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    RewardLawsDiffer M i k →
      (∀ Z : Finset ℝ,
        ∑ lam ∈ Z, analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) lam + 2 ≤
          (Fintype.card O : ℕ∞)) ∧
      ∀ Z : Finset ℝ,
        ∑ lam ∈ Z, analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) lam ≤
          signChanges (fun s => survival M i s - survival M k s)

theorem prop_orders_c_verdict : prop_orders_c := by
  sorry

-- SUSPECT: false for an action whose reward is `0` surely (`x̄_a = 0`, `p̄_a = 1`; possible under
-- `IsSetting`, e.g. a zero-cost action with no reward): then `Φ_a ≡ 0`, while
-- `p̄_a e^{λ x̄_a}/λ = 1/λ`, and `0 ∼ 1/λ` fails. True whenever `x̄_a > 0`.
/-- **main.tex Prop 10 (extreme curvatures), `λ → +∞`.** `Φ_a(λ) ∼ p̄_a e^{λ x̄_a}/λ`, where `x̄_a`
is the largest reward in the support of `F_a` and `p̄_a` its probability. -/
def prop_extreme_top : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    IsEquivalent atTop (fun l => expTransfer M l a)
      (fun l => topProb M a * Real.exp (l * topReward M a) / l)

theorem prop_extreme_top_verdict : prop_extreme_top := by
  sorry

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

/-- **main.tex Prop 11 (common additive noise).** If the reward of each action `a` is `Y_a + Z`,
with `Z ≥ 0` independent of the action (`noisyModel M ν z`), then
`Φ_{Y_a+Z}(λ) = M_Z(λ) Φ_{Y_a}(λ) + Φ_Z(λ)`. Therefore the `λ`-implementable actions are the same
with and without the noise; the implementing `α` is divided by `M_Z(λ)`; and the expected payment
increases by the lump sum `α(1 − M_Z(λ)⁻¹)/λ` (for `λ ≠ 0`, where this formula is defined). -/
def prop_noise : Prop :=
  ∀ {A O K : Type} [Fintype A] [Fintype O] [Fintype K] (M : Model A O), IsSetting M →
    ∀ (ν : StdSimplex ℝ K) (z : K → ℝ), (∀ k, 0 ≤ z k) →
      (∀ (lam : ℝ) (a : A),
        expTransfer (noisyModel M ν z) lam a =
          expectedUtility (fun k => Real.exp (lam * z k)) ν * expTransfer M lam a +
            expectedUtility (fun k => curvedTransform lam (z k)) ν) ∧
      (∀ (lam : ℝ) (a : A), lam ∈ curvatureSet (noisyModel M ν z) a ↔ lam ∈ curvatureSet M a) ∧
      (∀ (α lam : ℝ) (a : A),
        M.BestResponse (curvedWage M α lam) a ↔
          (noisyModel M ν z).BestResponse
            (curvedWage (noisyModel M ν z) (α / expectedUtility (fun k => Real.exp (lam * z k)) ν)
              lam) a) ∧
      ∀ (α lam : ℝ) (a : A), lam ≠ 0 →
        (noisyModel M ν z).payment
            (curvedWage (noisyModel M ν z) (α / expectedUtility (fun k => Real.exp (lam * z k)) ν)
              lam) a =
          M.payment (curvedWage M α lam) a +
            α * (1 - (expectedUtility (fun k => Real.exp (lam * z k)) ν)⁻¹) / lam

theorem prop_noise_verdict : prop_noise := by
  sorry

/-! ### §4 Fixed curvature: what survives from linear contracts (RQ1) -/

/-- **main.tex §4, opening paragraph.** The curved contract `(α, λ)` on `G` is the linear contract
`α` on `G_λ`, and the agent's utility is identical in both; the principal's is not: it is
`R_a − α Φ_a(λ)` on `G`, while it would be `(1 − α) Φ_a(λ)` on `G_λ`. -/
def sec4_reduction : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (a : A),
      curvedWage M α lam = linearWage (transformedModel M lam) α ∧
      M.agentUtility (curvedWage M α lam) a =
        (transformedModel M lam).agentUtility (linearWage (transformedModel M lam) α) a ∧
      M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a ∧
      (transformedModel M lam).profit (linearWage (transformedModel M lam) α) a =
        (1 - α) * expTransfer M lam a

theorem sec4_reduction_verdict : sec4_reduction := by
  sorry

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

theorem prop_carry_e_verdict : prop_carry_e := by
  sorry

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

-- SUSPECT: false for an action with `R_a = 0` (its reward is `0` surely; possible under
-- `IsSetting`): then `Φ_a ≡ 0` and `U_P ≡ 0` is constant in `λ`. Prop 7 assumes `R_a > 0`; this
-- claim does not.
/-- **main.tex Prop 14(a) (`U_P ≠ (1 − α) R_a`).** For a fixed action and `α > 0`,
`U_P = R_a − α Φ_a(λ)` is strictly decreasing in `λ`. -/
def prop_breaks_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (α : ℝ), 0 < α → StrictAnti (fun lam => expReward M a - α * expTransfer M lam a)

theorem prop_breaks_a_verdict : prop_breaks_a := by
  sorry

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

/-- **main.tex Prop 15(a) (joint structure).** `V(α, λ) = max_a (α Φ_a(λ) − c_a)` is
non-decreasing and convex in `α ≥ 0`, non-decreasing and convex in `λ` (for each `α ≥ 0`), and
jointly convex in `(log α, λ)`. -/
def prop_joint_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    (∀ lam : ℝ, MonotoneOn (fun α => agentValue M α lam) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun α => agentValue M α lam)) ∧
    (∀ α : ℝ, 0 ≤ α → Monotone (fun lam => agentValue M α lam) ∧
      ConvexOn ℝ Set.univ (fun lam => agentValue M α lam)) ∧
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => agentValue M (Real.exp p.1) p.2)

theorem prop_joint_a_verdict : prop_joint_a := by
  sorry

/-- **main.tex Prop 15(b) (envelope theorem).** Wherever the best response `i*` is unique,
`∂_λ V = α Φ'_{i*}(λ)` and `∂_α V = Φ_{i*}(λ)`. -/
def prop_joint_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (i : A), 0 ≤ α → M.StrictlyImplements (curvedWage M α lam) i →
      HasDerivAt (fun l => agentValue M α l) (α * deriv (fun l => expTransfer M l i) lam) lam ∧
        HasDerivAt (fun β => agentValue M β lam) (expTransfer M lam i) α

theorem prop_joint_b_verdict : prop_joint_b := by
  sorry

/-- **main.tex Prop 15(c).** The agent is indifferent between `i` and `k` along
`α_{ik}(λ) = (c_i − c_k)/(Φ_i(λ) − Φ_k(λ))` (where `Φ_i(λ) ≠ Φ_k(λ)`). If `i` first-order
dominates `k` and `c_i > c_k`, this curve is decreasing and log-concave in `λ`. "Decreasing" is
read as strictly decreasing (fix pass 2, reading convention).

The second part assumes that the reward laws of `i` and `k` differ: otherwise `Φ_i ≡ Φ_k` and the
curve is undefined (Lean's junk `x/0 = 0` would make it trivially true). -/
def prop_joint_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i k : A,
    (∀ lam : ℝ, expTransfer M lam i ≠ expTransfer M lam k →
      indiffShareCurved M lam k i * expTransfer M lam i - M.cost i =
        indiffShareCurved M lam k i * expTransfer M lam k - M.cost k) ∧
    (RewardDominates M i k → RewardLawsDiffer M i k → M.cost k < M.cost i →
      StrictAnti (fun lam => indiffShareCurved M lam k i) ∧
        ConcaveOn ℝ Set.univ (fun lam => Real.log (indiffShareCurved M lam k i)))

theorem prop_joint_c_verdict : prop_joint_c := by
  sorry

/-! ### §5 Implementability as a function of curvature (RQ2) -/

/-- **main.tex Thm 16 (structure of `Λ_a`).** For every action `a`, `Λ_a` is a finite union of
intervals with at most `(m − 2) C(n, 2) + 1` connected components: the union of that many
intervals (`OrdConnected` sets, possibly empty). For `m = 1` the truncated `m − 2 = 0` gives the
bound `1`. -/
def thm_finite : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    ∃ I : Fin ((Fintype.card O - 2) * (Fintype.card A).choose 2 + 1) → Set ℝ,
      (∀ q, (I q).OrdConnected) ∧ curvatureSet M a = ⋃ q, I q

theorem thm_finite_verdict : thm_finite := by
  sorry

/-- **main.tex Thm 17 (deterministic outcomes), main statement.** If action `i` yields reward `y_i`
surely, `y_1 < ⋯ < y_n` and `0 = c_1 < ⋯ < c_n`, then `Λ_1 = Λ_n = ℝ`, and for `1 < i < n`,
`Λ_i = (−∞, λ̄_i]` with `λ̄_i = min_{k<i<l} λ_{kil}`, where `λ_{kil}` is the unique solution of
`φ_λ(y_l − y_i)/φ_{−λ}(y_i − y_k) = (c_l − c_i)/(c_i − c_k)` (eq. (2)). Actions are `Fin (n + 1)`:
`Λ_1` is `curvatureSet M 0` and `Λ_n` is `curvatureSet M (Fin.last n)`. -/
def thm_det : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      curvatureSet M 0 = Set.univ ∧ curvatureSet M (Fin.last n) = Set.univ ∧
      ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
        (∀ k l : Fin (n + 1), k < i → i < l → ∃! lam : ℝ,
          curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
            (M.cost l - M.cost i) / (M.cost i - M.cost k)) ∧
        ∃ lbar : ℝ, curvatureSet M i = Set.Iic lbar ∧
          IsLeast {lam | ∃ k l : Fin (n + 1), k < i ∧ i < l ∧
            curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
              (M.cost l - M.cost i) / (M.cost i - M.cost k)} lbar

theorem thm_det_verdict : thm_det := by
  sorry

/-- **main.tex Thm 17, equal spacing.** If `y_l − y_i = y_i − y_k = d`, then
`λ_{kil} = (1/d) log((c_l − c_i)/(c_i − c_k))`: it is the unique solution of eq. (2). -/
def thm_det_equal_spacing : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ k i l : Fin (n + 1), k < i → i < l → ∀ d : ℝ,
      y l - y i = d → y i - y k = d → ∀ lam : ℝ,
        (curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
            (M.cost l - M.cost i) / (M.cost i - M.cost k) ↔
          lam = 1 / d * Real.log ((M.cost l - M.cost i) / (M.cost i - M.cost k)))

theorem thm_det_equal_spacing_verdict : thm_det_equal_spacing := by
  sorry

/-- **main.tex Thm 17(a).** Every action is implementable by a sufficiently concave curved
contract, and the set of implementable actions shrinks monotonically as `λ` increases, down to
`{1, n}`. -/
def thm_det_a : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      (∃ L : ℝ, ∀ lam ≤ L, ∀ i, lam ∈ curvatureSet M i) ∧
      Antitone (fun lam => {i | lam ∈ curvatureSet M i}) ∧
      ∃ L : ℝ, ∀ lam ≥ L, {i | lam ∈ curvatureSet M i} = {0, Fin.last n}

theorem thm_det_a_verdict : thm_det_a := by
  sorry

/-- **main.tex Thm 17(b).** Action `i` (`1 < i < n`) is linearly implementable iff `λ̄_i ≥ 0`. -/
def thm_det_b : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
      (0 ∈ curvatureSet M i ↔ 0 ≤ curvatureThreshold M i)

theorem thm_det_b_verdict : thm_det_b := by
  sorry

/-- **main.tex Thm 17(c).** For `i > 1`, the minimal payment implementing `i` at `λ ∈ Λ_i` is
`P_i(λ) = max_{k<i} (c_i − c_k)/(1 − φ_λ(y_k)/φ_λ(y_i))` (`detPayment`); this formula is
non-increasing in `λ`, strictly decreasing if (at every `λ`) the maximum is attained at some `k`
with `y_k > 0`; it tends to `∞` as `λ → −∞` when `y_1 > 0`, and to `c_i` (first best) as
`λ → +∞`.

The monotonicity and the limits are stated for the formula on all of `ℝ` (for an interior `i`,
`Λ_i` is bounded above, so `λ → +∞` only makes sense for the formula). -/
def thm_det_c : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ i : Fin (n + 1), 0 < i →
      (∀ lam ∈ curvatureSet M i, minCurvedPayment M lam i = detPayment M y i lam) ∧
      Antitone (detPayment M y i) ∧
      ((∀ lam : ℝ, ∃ k : Fin (n + 1), k < i ∧ 0 < y k ∧
          detPayment M y i lam =
            (M.cost i - M.cost k) / (1 - curvedTransform lam (y k) / curvedTransform lam (y i))) →
        StrictAnti (detPayment M y i)) ∧
      (0 < y 0 → Tendsto (detPayment M y i) atBot atTop) ∧
      Tendsto (detPayment M y i) atTop (𝓝 (M.cost i))

theorem thm_det_c_verdict : thm_det_c := by
  sorry

/-- **main.tex Thm 17(d).** The best curvature for implementing an interior action `i` is exactly
the threshold `λ̄_i`, and `CUR = max {y_1, max_{1<i<n} (y_i − P_i(λ̄_i)), y_n − c_n}`, where the last
value is a supremum approached as `λ → ∞` (`U_n(λ) → y_n − c_n`). (With no interior action the
empty maximum is Lean's `0 ≤ y_1`, which does not change the outer maximum.) -/
def thm_det_d : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      (∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
        (curvatureThreshold M i).toReal ∈ curvatureSet M i ∧
        ∀ lam ∈ curvatureSet M i,
          curvedUtility M lam i ≤ curvedUtility M (curvatureThreshold M i).toReal i) ∧
      CUR M = max (y 0) (max
        (⨆ i : {i : Fin (n + 1) // 0 < i ∧ i < Fin.last n},
          (y i - minCurvedPayment M (curvatureThreshold M i).toReal i))
        (y (Fin.last n) - M.cost (Fin.last n))) ∧
      Tendsto (fun lam => curvedUtility M lam (Fin.last n)) atTop
        (𝓝 (y (Fin.last n) - M.cost (Fin.last n)))

theorem thm_det_d_verdict : thm_det_d := by
  sorry

/-- **main.tex §5.2, opening paragraph (exponential families).** "Exponential families
`F_{ij} ∝ b_j e^{θ_i s_j}` with `θ_i, s_j` increasing are TP_k for every `k`": every ordered minor,
of every order, of the law matrix is nonnegative. (`b_j ≥ 0`; the law fixes the normalizing
constant. A fact about laws, so no setting is assumed.) "Increasing" is read as strictly
increasing (fix pass 2, reading convention); here it strengthens a hypothesis. -/
def tp_exponential_family : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)) (b s : Fin m → ℝ) (θ : Fin n → ℝ),
    (∀ j, 0 ≤ b j) → StrictMono θ → StrictMono s →
    (∀ i j, (M.law i).weights j =
      b j * Real.exp (θ i * s j) / ∑ j' : Fin m, b j' * Real.exp (θ i * s j')) →
      ∀ p : ℕ, MinorsNonneg p (lawMatrix M)

theorem tp_exponential_family_verdict : tp_exponential_family := by
  sorry

/-- **main.tex §5.2, opening paragraph (deterministic technologies).** "Deterministic technologies
with increasing `y_i` are TP₃ as well" (outcomes sorted by increasing reward, as in §5.2). A fact
about laws, so no setting is assumed. "Increasing `y_i`" is read as strictly increasing (fix
pass 2, reading convention); here it strengthens a hypothesis. -/
def tp3_deterministic : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)) (y : Fin n → ℝ),
    StrictMono M.reward → IsDeterministic M y → StrictMono y → IsTP3 M

theorem tp3_deterministic_verdict : tp3_deterministic := by
  sorry

/-- **main.tex Thm 18 (monotone implementability under TP₃).** Let `F` be TP₃ with distinct rows
and `0 = c_1 < ⋯ < c_n` (outcomes sorted by increasing reward). Then for all `λ`,
`Φ_1(λ) < ⋯ < Φ_n(λ)`, and for all `k < i < l` the ratio
`r_{kil}(λ) = (Φ_l(λ) − Φ_i(λ))/(Φ_i(λ) − Φ_k(λ))` is non-decreasing in `λ`. Consequently
`Λ_i = {λ : r_{kil}(λ) ≤ (c_l − c_i)/(c_i − c_k) ∀ k < i < l}` is a closed down-set,
`Λ_i = (−∞, λ̄_i]` for some `λ̄_i ∈ [−∞, +∞]`, and the set of implementable actions is
non-increasing in `λ`. -/
def thm_tp3 : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsTP3Setting M →
    (∀ lam : ℝ, StrictMono (fun i => expTransfer M lam i)) ∧
    (∀ k i l : Fin n, k < i → i < l →
      Monotone (fun lam => (expTransfer M lam l - expTransfer M lam i) /
        (expTransfer M lam i - expTransfer M lam k))) ∧
    (∀ i : Fin n, curvatureSet M i =
      {lam | ∀ k l : Fin n, k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)}) ∧
    (∀ i : Fin n, IsClosed (curvatureSet M i) ∧
      curvatureSet M i = {lam : ℝ | (lam : EReal) ≤ curvatureThreshold M i}) ∧
    Antitone (fun lam => {i | lam ∈ curvatureSet M i})

theorem thm_tp3_verdict : thm_tp3 := by
  sorry

/-- **main.tex Example 20 (a disconnected `Λ_a` with two actions)** (weak setting: A2, A3, no A1;
user decision). Both actions have mean `1.3`; `S_2 − S_1 = 0.1 · (2, −3, 1)` on `[0, 1)`, `[1, 2)`,
`[2, 3)`; with `u = e^λ`, `Φ_2(λ) − Φ_1(λ) = 0.1 φ_λ(1) (u − 1)(u − 2)`; hence
`Λ_2 = (−∞, 0) ∪ (log 2, ∞)`, which is not closed. -/
def ex_disconnected : Prop :=
  ∀ M : Model (Fin 2) (Fin 4), IsDisconnectedExample M →
    IsWeakSetting M ∧ expReward M 0 = 13/10 ∧ expReward M 1 = 13/10 ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1, survival M 1 s - survival M 0 s = 2/10) ∧
    (∀ s ∈ Set.Ico (1 : ℝ) 2, survival M 1 s - survival M 0 s = -3/10) ∧
    (∀ s ∈ Set.Ico (2 : ℝ) 3, survival M 1 s - survival M 0 s = 1/10) ∧
    (∀ lam : ℝ, expTransfer M lam 1 - expTransfer M lam 0 =
      1/10 * curvedTransform lam 1 * (Real.exp lam - 1) * (Real.exp lam - 2)) ∧
    curvatureSet M 1 = Set.Iio 0 ∪ Set.Ioi (Real.log 2) ∧ ¬ IsClosed (curvatureSet M 1)

theorem ex_disconnected_verdict : ex_disconnected := by
  sorry

-- SUSPECT (the mean-preserving-spread conjuncts only): false when `i` and `k` have the same
-- reward distribution (a trivial spread, allowed by the convex order): then `Φ_i ≡ Φ_k`, so
-- `Φ_k < Φ_i` holds for no `λ`. True for a non-trivial spread.
/-- **main.tex Cor 21 (equal means)** (weak setting: A2, A3, no A1; user decision). Let `R_i = R_k`
and `c_i > c_k`. Then `i` is not implementable by any linear contract. The constraint "`i` against
`k`" is satisfiable exactly at the curvatures with `Φ_i(λ) > Φ_k(λ)`. Since
`Φ_i(λ) − Φ_k(λ) = (λ/2)(μ_{i,2} − μ_{k,2}) + O(λ²)`, this holds for small `λ > 0` if `i` has the
larger variance and for small `λ < 0` if it has the smaller one; it holds for all `λ > 0` if `i`
is a mean-preserving spread of `k`, and for all `λ < 0` if `k` is a mean-preserving spread of
`i`.

Note: `IsMeanPreservingSpread` is the convex order, which is reflexive, so it includes the trivial
spread (identical reward laws). For a trivial spread `Φ_i ≡ Φ_k`, so the two strict
spread conjuncts fail; this is expected to be refuted (see the SUSPECT comment, auditors B, D
and E, round 1). A companion claim restricted to non-trivial spreads (adding
`RewardLawsDiffer M i k`, resp. `RewardLawsDiffer M k i`) is a candidate for the user. -/
def cor_equal_means : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    expReward M i = expReward M k → M.cost k < M.cost i →
      0 ∉ curvatureSet M i ∧
      (∀ lam : ℝ, (∃ α : ℝ, 0 ≤ α ∧
          α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i) ↔
        expTransfer M lam k < expTransfer M lam i) ∧
      (fun lam => expTransfer M lam i - expTransfer M lam k -
          lam / 2 * (moment M 2 i - moment M 2 k)) =O[𝓝 0] (fun lam => lam ^ 2) ∧
      (variance M k < variance M i →
        ∀ᶠ lam in 𝓝[>] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (variance M i < variance M k →
        ∀ᶠ lam in 𝓝[<] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M i k → ∀ lam : ℝ, 0 < lam →
        expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M k i → ∀ lam : ℝ, lam < 0 →
        expTransfer M lam k < expTransfer M lam i)

theorem cor_equal_means_verdict : cor_equal_means := by
  sorry

/-- **Companion (repaired variant) of `cor_equal_means`; not in main.tex.** As `cor_equal_means`
(weak setting kept), with `RewardLawsDiffer M i k` added to the first spread conjunct and
`RewardLawsDiffer M k i` to the second: the spread must be non-trivial. It excludes the
counterexample of auditors B, D and E (round 1): two actions with identical reward laws, a
trivial spread under the (reflexive) convex order, where `Φ_i ≡ Φ_k`. -/
def cor_equal_means_nontrivial : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    expReward M i = expReward M k → M.cost k < M.cost i →
      0 ∉ curvatureSet M i ∧
      (∀ lam : ℝ, (∃ α : ℝ, 0 ≤ α ∧
          α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i) ↔
        expTransfer M lam k < expTransfer M lam i) ∧
      (fun lam => expTransfer M lam i - expTransfer M lam k -
          lam / 2 * (moment M 2 i - moment M 2 k)) =O[𝓝 0] (fun lam => lam ^ 2) ∧
      (variance M k < variance M i →
        ∀ᶠ lam in 𝓝[>] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (variance M i < variance M k →
        ∀ᶠ lam in 𝓝[<] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M i k → RewardLawsDiffer M i k → ∀ lam : ℝ, 0 < lam →
        expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M k i → RewardLawsDiffer M k i → ∀ lam : ℝ, lam < 0 →
        expTransfer M lam k < expTransfer M lam i)

theorem cor_equal_means_nontrivial_verdict : cor_equal_means_nontrivial := by
  sorry

/-- **main.tex Cor 21, parenthesis** (weak setting; user decision). "If the variances are also
equal the set can be empty: `Φ_i − Φ_k` may have a double zero at `0` and be negative elsewhere."
-/
def cor_equal_means_empty : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsWeakSetting M ∧ ∃ i k : Fin n,
    expReward M i = expReward M k ∧ variance M i = variance M k ∧ M.cost k < M.cost i ∧
      analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) 0 = 2 ∧
      (∀ lam : ℝ, lam ≠ 0 → expTransfer M lam i < expTransfer M lam k) ∧
      ∀ lam : ℝ, ¬ ∃ α : ℝ, 0 ≤ α ∧
        α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i

theorem cor_equal_means_empty_verdict : cor_equal_means_empty := by
  sorry

open Classical in
/-- **main.tex Cor 22 (never-implementable actions).** If some mixture of the other actions has
strictly lower cost and a reward distribution that first-order dominates that of `i`, then
`Λ_i = ∅` (indeed no monotone contract makes `i` a best response; "monotone" is monotone in the
reward). More generally `Λ_i = ∅` iff for every `λ` there is a mixture as in Prop 13(d). -/
def cor_never : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i : A,
    ((∃ μ : StdSimplex ℝ {j : A // j ≠ i},
        expectedUtility (fun j => M.cost j.val) μ < M.cost i ∧
          ∀ s : ℝ, survival M i s ≤ expectedUtility (fun j => survival M j.val s) μ) →
      curvatureSet M i = ∅ ∧
        ∀ t : O → ℝ, Model.LimitedLiability t → IsRewardMonotone M.reward t →
          ¬ M.BestResponse t i) ∧
    (curvatureSet M i = ∅ ↔ ∀ lam : ℝ, ∃ μ : StdSimplex ℝ {j : A // j ≠ i},
      expTransfer M lam i ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
        expectedUtility (fun j => M.cost j.val) μ < M.cost i)

theorem cor_never_verdict : cor_never := by
  sorry

-- SUSPECT: the equivalence with monotone implementability fails at `c_H = c_A`. Then the middle
-- action is not curved-implementable (the constraint against `H` forces `α = 0`, and the one
-- against the first action then fails since `c_A > 0`), but the monotone contract
-- `t = (0, c_A, c_A)` makes it a best response (all three actions give the agent `0`).
-- main.tex's (and the proposal's) "implementable" is "a best response", i.e. DRT's
-- `MonotonelyImplementable`.
/-- **main.tex Remark 23 (curved versus general implementability).** In the deterministic
three-action instance `y = (0, 1, 2)`, `c = (0, c_A, c_H)`, the middle action has
`Λ = (−∞, log(c_H/c_A − 1)]`; it is curved-implementable iff `c_H > c_A`, which is exactly when
it is implementable by a monotone contract; it is linearly implementable only if `c_H ≥ 2 c_A`.

Stated for the instance, without `IsSetting`: the remark ranges over `c_H ≤ c_A`, which A1
excludes. `0 < c_A` is assumed (the formula divides by `c_A`); the formula for `Λ` is stated where
it is meaningful, `c_H > c_A`. -/
def rem_curved_vs_general : Prop :=
  ∀ (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ), IsThreeActionDetInstance M cA cH → 0 < cA →
    (cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1))) ∧
    (CurvedImplementable M 1 ↔ cA < cH) ∧
    (MonotonelyImplementable M 1 ↔ cA < cH) ∧
    (0 ∈ curvatureSet M 1 → 2 * cA ≤ cH)

theorem rem_curved_vs_general_verdict : rem_curved_vs_general := by
  sorry

/-- **Companion (repaired variant) of `rem_curved_vs_general`; not in main.tex.** As
`rem_curved_vs_general`, with the added hypothesis `c_A ≠ c_H`. It excludes the tie identified by
auditors B, D and E (round 1, F5/F6): at `c_A = c_H` the monotone contract `t = (0, c_A, c_A)`
makes the middle action a best response (all three actions give the agent `0`), while
`c_A < c_H` fails. -/
def rem_curved_vs_general_ne : Prop :=
  ∀ (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ), IsThreeActionDetInstance M cA cH → 0 < cA →
    cA ≠ cH →
    (cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1))) ∧
    (CurvedImplementable M 1 ↔ cA < cH) ∧
    (MonotonelyImplementable M 1 ↔ cA < cH) ∧
    (0 ∈ curvatureSet M 1 → 2 * cA ≤ cH)

theorem rem_curved_vs_general_ne_verdict : rem_curved_vs_general_ne := by
  sorry

/-! ### §6 The principal's problem across curvatures (RQ3) -/

/-- **main.tex §6, eq. (3).** For `λ ∈ Λ_i`, the minimal expected payment implementing `i` with
curvature `λ` is `P_i(λ) = max_{k : Φ_k(λ) < Φ_i(λ)} (c_i − c_k)/(1 − ρ_{ki}(λ)) ∨ 0`. (An empty
maximum is Lean's `0`, which the `∨ 0` absorbs.) -/
def eq_payment : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (i : A) (lam : ℝ), lam ∈ curvatureSet M i →
      minCurvedPayment M lam i =
        max (⨆ k : {k : A // expTransfer M lam k < expTransfer M lam i},
          (M.cost i - M.cost k) / (1 - transferRatio M lam k i)) 0

theorem eq_payment_verdict : eq_payment := by
  sorry

/-- **main.tex §6, after eq. (3).** `U*(λ) = max_{i : λ ∈ Λ_i} U_i(λ)` is the value of the best
contract with curvature `λ`, and `CUR = sup_λ U*(λ)`. -/
def eq_payment_value : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    (∀ lam : ℝ, CURat M lam = bestCurvedValue M lam) ∧ CUR M = ⨆ lam : ℝ, bestCurvedValue M lam

theorem eq_payment_value_verdict : eq_payment_value := by
  sorry

/-- **main.tex Prop 24 (first-order test for curvature).** If at `λ₀` action `i` is implemented
with a unique binding constraint, against `k` with `c_k < c_i` and `R_k > 0`, then `U_i` is
differentiable at `λ₀` and
`U_i'(λ₀) = (c_i − c_k) ρ_{ki}(λ₀)/(1 − ρ_{ki}(λ₀))² · (η_i(λ₀) − η_k(λ₀))`. -/
def prop_elasticity : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (i k : A) (lam₀ : ℝ), UniqueBindingConstraint M lam₀ i k → 0 < expReward M k →
      HasDerivAt (fun lam => curvedUtility M lam i)
        ((M.cost i - M.cost k) * (transferRatio M lam₀ k i / (1 - transferRatio M lam₀ k i) ^ 2) *
          (curvatureElasticity M lam₀ i - curvatureElasticity M lam₀ k)) lam₀

theorem prop_elasticity_verdict : prop_elasticity := by
  sorry

/-- **main.tex Prop 24, at a linear contract.** Under the same hypotheses at `λ₀ = 0`,
`U_i'(0) = (c_i − c_k)(μ_{i,2} R_k − μ_{k,2} R_i)/(2 (R_i − R_k)²)`. -/
def prop_elasticity_zero : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, UniqueBindingConstraint M 0 i k → 0 < expReward M k →
      HasDerivAt (fun lam => curvedUtility M lam i)
        ((M.cost i - M.cost k) * (moment M 2 i * expReward M k - moment M 2 k * expReward M i) /
          (2 * (expReward M i - expReward M k) ^ 2)) 0

theorem prop_elasticity_zero_verdict : prop_elasticity_zero := by
  sorry

-- SUSPECT (the `R_k = 0` part only): "`P_i = c_i − c_k` for every `λ`" fails away from `λ = 0`,
-- where another constraint can bind. Counterexample: `x = (0, 1, 2)`; `k = δ_0` (cost 0),
-- `k' = 0.8 δ_0 + 0.2 δ_2` (cost 0.3), `i = δ_1` (cost 0.5); A1–A3 hold, the optimal linear
-- contract `α = 0.5` implements `i` with the unique binding constraint against `k`, but for
-- `λ ∈ (log 2, log 4)`, `i ∈ Λ_i` and the constraint against `k'` gives
-- `P_i(λ) = 0.2/(1 − 0.2(e^λ + 1)) > 0.5` (e.g. `P_i(log 3) = 1`).
/-- **main.tex Cor 25 (linear contracts are generically not locally optimal).** Let the optimal
linear contract implement `i` with a unique binding constraint against `k`. If `R_k > 0`: when
`μ_{i,2}/R_i > μ_{k,2}/R_k` a slightly convex contract is strictly better (every small enough
`λ > 0` has `CURat M λ > LIN`); when `μ_{i,2}/R_i < μ_{k,2}/R_k` a slightly concave one is; and
`λ = 0` can be locally optimal only if `μ_{i,2}/R_i = μ_{k,2}/R_k`. If instead `R_k = 0`, then
`ρ_{ki} ≡ 0` and `P_i = c_i − c_k` for every `λ` (read: every `λ ∈ Λ_i`, where `P_i` is defined),
so curvature is irrelevant. -/
def cor_local : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, (∃ α : ℝ, 0 ≤ α ∧ Implements M (linearWage M α) i ∧
        payoff M (linearWage M α) = ALG M) →
      UniqueBindingConstraint M 0 i k →
      (0 < expReward M k →
        (moment M 2 k / expReward M k < moment M 2 i / expReward M i →
          ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam) ∧
        (moment M 2 i / expReward M i < moment M 2 k / expReward M k →
          ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam) ∧
        ((∀ᶠ lam in 𝓝 0, CURat M lam ≤ CURat M 0) →
          moment M 2 i / expReward M i = moment M 2 k / expReward M k)) ∧
      (expReward M k = 0 →
        (∀ lam : ℝ, transferRatio M lam k i = 0) ∧
          ∀ lam ∈ curvatureSet M i, minCurvedPayment M lam i = M.cost i - M.cost k)

theorem cor_local_verdict : cor_local := by
  sorry

/-- **Companion (repaired variant) of `cor_local`; not in main.tex.** As `cor_local`, with the
`R_k = 0` part made local: `λ ∈ Λ_i` and `P_i(λ) = c_i − c_k` for every `λ` in some
neighbourhood `|λ| < δ` of `0` (the unique binding constraint persists near `0`). The `R_k > 0`
first-order part and `ρ_{ki} ≡ 0` are kept as in the original. It excludes the counterexample of
auditors B, D and E (round 1, F6/F7): `x = (0, 1, 2)`, `k = δ_0` (cost 0),
`k' = 0.8 δ_0 + 0.2 δ_2` (cost 0.3), `i = δ_1` (cost 0.5), where `P_i(log 3) = 1 ≠ 1/2`: away from
`0` another constraint binds. -/
def cor_local_near_zero : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, (∃ α : ℝ, 0 ≤ α ∧ Implements M (linearWage M α) i ∧
        payoff M (linearWage M α) = ALG M) →
      UniqueBindingConstraint M 0 i k →
      (0 < expReward M k →
        (moment M 2 k / expReward M k < moment M 2 i / expReward M i →
          ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam) ∧
        (moment M 2 i / expReward M i < moment M 2 k / expReward M k →
          ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam) ∧
        ((∀ᶠ lam in 𝓝 0, CURat M lam ≤ CURat M 0) →
          moment M 2 i / expReward M i = moment M 2 k / expReward M k)) ∧
      (expReward M k = 0 →
        (∀ lam : ℝ, transferRatio M lam k i = 0) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, |lam| < δ →
            lam ∈ curvatureSet M i ∧ minCurvedPayment M lam i = M.cost i - M.cost k)

theorem cor_local_near_zero_verdict : cor_local_near_zero := by
  sorry

/-- **main.tex Thm 26 (under MLRP, convexity makes every action cheaper).** Let `F` satisfy MLRP
(TP₂) with distinct rows. For `k < i`, `ρ_{ki}(λ)` is non-increasing in `λ`. Hence for every
action `i` the payment `P_i(λ)` is non-increasing, and `U_i(λ)` non-decreasing, on `Λ_i`. -/
def thm_mlrp : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsTP2Setting M →
    (∀ k i : Fin n, k < i → Antitone (fun lam => transferRatio M lam k i)) ∧
    ∀ i : Fin n,
      AntitoneOn (fun lam => minCurvedPayment M lam i) (curvatureSet M i) ∧
        MonotoneOn (fun lam => curvedUtility M lam i) (curvatureSet M i)

theorem thm_mlrp_verdict : thm_mlrp := by
  sorry

/-- **main.tex Cor 27 (finite candidate set under TP₃).** Under the assumptions of Thm 18, the best
curvature for implementing `i` is the threshold `λ̄_i` (when it is finite). Thus
`CUR = max {max_{i : |λ̄_i| < ∞} U_i(λ̄_i), max_{i : λ̄_i = +∞} lim_{λ→∞} U_i(λ)}` (the limits
exist). For the top action `n` with `F_{nm} > 0`,
`lim_{λ→∞} P_n(λ) = max_{k<n} (c_n − c_k)/(1 − F_{km}/F_{nm})`, the cost of the best contract
that pays only on the top outcome. Actions are `Fin (n + 1)` and outcomes `Fin (m + 1)`, so that
the top ones are `Fin.last`. (The root-finding remark is not stated.) -/
def cor_candidates : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin (n + 1)) (Fin (m + 1))), IsTP3Setting M →
    (∀ (i : Fin (n + 1)) (r : ℝ), curvatureThreshold M i = r →
      r ∈ curvatureSet M i ∧ ∀ lam ∈ curvatureSet M i, curvedUtility M lam i ≤ curvedUtility M r i) ∧
    (∃ L : Fin (n + 1) → ℝ,
      (∀ i, curvatureThreshold M i = ⊤ →
        Tendsto (fun lam => curvedUtility M lam i) atTop (𝓝 (L i))) ∧
      CUR M = max
        (⨆ i : {i : Fin (n + 1) // ∃ r : ℝ, curvatureThreshold M i = r},
          curvedUtility M (curvatureThreshold M i).toReal i)
        (⨆ i : {i : Fin (n + 1) // curvatureThreshold M i = ⊤}, L i)) ∧
    (0 < (M.law (Fin.last n)).weights (Fin.last m) →
      Tendsto (fun lam => minCurvedPayment M lam (Fin.last n)) atTop
        (𝓝 (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)))) ∧
      (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m))) =
        sInf {M.payment (Pi.single (Fin.last m) β) (Fin.last n) | (β : ℝ)
          (_ : 0 ≤ β ∧ M.BestResponse (Pi.single (Fin.last m) β) (Fin.last n))})

theorem cor_candidates_verdict : cor_candidates := by
  sorry

-- SUSPECT (the non-attainment conjunct only): false when implementing action 1 is also optimal
-- (a tie `R_1 = R_2 − c_2/(1 − F_{1m}/F_{2m})`, compatible with a non-constant likelihood ratio):
-- then the curved contract `α = 0` implements action 1 with payoff `R_1 = OPT = CUR`.
/-- **main.tex Cor 28 (two actions with MLRP: curved contracts are asymptotically optimal).** Let
`n = 2`, `c_1 = 0 < c_2`, with MLRP. Then `U_2(λ) = R_2 − c_2/(1 − ρ_{12}(λ))` is non-decreasing
in `λ` and converges, as `λ → ∞`, to `R_2 − c_2/(1 − F_{1m}/F_{2m})`, the utility of the optimal
unrestricted contract implementing action 2. Hence `CUR = OPT`. Unless the likelihood ratio
`F_{1j}/F_{2j}` is constant over the positive-reward outcomes, `U_2` is strictly increasing and,
when implementing action 2 is optimal, no optimal curved contract exists: the supremum is only
approached as `λ → ∞`.

"MLRP" is TP₂ with outcomes sorted by increasing reward. `F_{2m} > 0` is assumed (main.tex divides
by it). "Constant likelihood ratio" is stated cross-multiplied. "Implementing action 2 is optimal"
is: some optimal contract implements action 2 (as in DRT Prop 5). -/
def cor_two : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      (∀ lam : ℝ, curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1)) ∧
      Monotone (fun lam => curvedUtility M lam 1) ∧
      Tendsto (fun lam => curvedUtility M lam 1) atTop
        (𝓝 (expReward M 1 - M.cost 1 /
          (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) ∧
      (∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
        M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      CUR M = OPT M ∧
      (¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        StrictMono (fun lam => curvedUtility M lam 1) ∧
        ((∃ t, IsOptimalContract M t ∧ Implements M t 1) →
          (¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M) ∧
            Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))))

theorem cor_two_verdict : cor_two := by
  sorry

/-- **Companion (repaired variant) of `cor_two`; not in main.tex.** All of `cor_two` except its
non-attainment conjunct: the formula for `U_2`, `U_2` non-decreasing, its limit as `λ → ∞`, the
min-pay value, `CUR = OPT`, strict monotonicity of `U_2` unless the likelihood ratio is constant,
and (when implementing action 2 is optimal) `CURat λ → CUR`. It isolates the conjuncts not
touched by the counterexample of auditors B, D and E (round 1, F7/F8): a tie
`R_1 = R_2 − c_2/(1 − F_{1m}/F_{2m})`, e.g. `x = (0, 1, 2)`, `F_1 = (1/2, 1/4, 1/4)`,
`F_2 = (1/4, 1/4, 1/2)`, `c = (0, 1/4)`, where `α = 0` attains `CUR`. The non-attainment conjunct
under strict optimality is `cor_two_strict`. (Auditor D, S2: the refutations of
`port_theorem3_a`/`port_theorem7_a` at `n = 2` can use this `CUR = OPT`.) -/
def cor_two_value : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      (∀ lam : ℝ, curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1)) ∧
      Monotone (fun lam => curvedUtility M lam 1) ∧
      Tendsto (fun lam => curvedUtility M lam 1) atTop
        (𝓝 (expReward M 1 - M.cost 1 /
          (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) ∧
      (∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
        M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      CUR M = OPT M ∧
      (¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        StrictMono (fun lam => curvedUtility M lam 1) ∧
        ((∃ t, IsOptimalContract M t ∧ Implements M t 1) →
          Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))))

theorem cor_two_value_verdict : cor_two_value := by
  sorry

/-- **Companion (repaired variant) of `cor_two`; not in main.tex.** The non-attainment conjunct of
`cor_two` (with its "the supremum is only approached as `λ → ∞`"), under **strict** optimality of
implementing action 2: `R_1 < OPT`. Since action 1 (index `0`, cost `0`) earns at most `R_1` under
any contract, `R_1 < OPT` says exactly that every optimal contract implements action 2 and none
implements action 1; it is the reading of "implementing action 2 is optimal" that excludes the
tie of the counterexample of auditors B, D and E (round 1, F7/F8; see `cor_two_value`). The other
hypotheses are those of `cor_two`. -/
def cor_two_strict : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      ¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        expReward M 0 < OPT M →
          (¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M) ∧
            Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))

theorem cor_two_strict_verdict : cor_two_strict := by
  sorry

/-- **main.tex Prop 29 (existence on compact curvature ranges).** `U*(λ)` is upper semicontinuous
on `ℝ`. Hence for every `L < ∞` an optimal curved contract with `|λ| ≤ L` exists. (`0 ≤ L` is
assumed: for `L < 0` no curvature is allowed.) -/
def prop_usc : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    UpperSemicontinuous (bestCurvedValue M) ∧
      ∀ L : ℝ, 0 ≤ L → ∃ α lam : ℝ, 0 ≤ α ∧ |lam| ≤ L ∧
        ∀ β μ : ℝ, 0 ≤ β → |μ| ≤ L → payoff M (curvedWage M β μ) ≤ payoff M (curvedWage M α lam)

theorem prop_usc_verdict : prop_usc := by
  sorry

/-- **main.tex Prop 29, last clause.** "Over all of `ℝ` the supremum may fail to be attained": in
some setting no curved contract has payoff `CUR`. -/
def prop_usc_not_attained : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧
    ¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M

theorem prop_usc_not_attained_verdict : prop_usc_not_attained := by
  sorry

/-! ### §7 Curved versus linear and optimal contracts (RQ4) -/

/-- **main.tex Thm 31 (gaps), main chain.** For every instance with `n` actions,
`LIN ≤ CUR ≤ OPT ≤ W ≤ n · LIN`. -/
def thm_gaps : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ALG M ≤ CUR M ∧ CUR M ≤ OPT M ∧ OPT M ≤ maxWelfare M ∧
      maxWelfare M ≤ Fintype.card A * ALG M

theorem thm_gaps_verdict : thm_gaps := by
  sorry

/-- **main.tex Thm 31(a) (curved versus linear is tight).** For every `n` and `δ > 0` there is an
instance with `CUR ≥ (n − δ) · LIN`. As in Stage B, a ratio claim is stated with `0 < LIN`
(otherwise any instance with `LIN = 0` satisfies it). -/
def thm_gaps_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ →
    ∃ (m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧ 0 < ALG M ∧ (n - δ) * ALG M ≤ CUR M

theorem thm_gaps_a_verdict : thm_gaps_a := by
  sorry

/-- **main.tex Thm 31(b) (curved versus optimal).** `sup OPT/CUR ≤ n`; and, since curved contracts
are monotone (`CUR ≤ MON`), the worst case is at least that of monotone contracts, which by DRT
approaches `n − 1`: for every `n` and `ε > 0` some instance has `OPT ≥ (n − 1 − ε) CUR`. -/
def thm_gaps_b : Prop :=
  (∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    OPT M ≤ Fintype.card A * CUR M) ∧
  (∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O), IsSetting M →
    Monotone M.reward → CUR M ≤ MON M) ∧
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧ 0 < CUR M ∧
      (n - 1 - ε) * CUR M ≤ OPT M

theorem thm_gaps_b_verdict : thm_gaps_b := by
  sorry

/-- **main.tex Thm 31(c) (no universal curvature).** For every fixed `λ ≠ 0` and every `K` there is
a two-action instance on which the best contract of curvature `λ` earns less than `LIN/K`.
(`0 < K` is assumed: for `K ≤ 0` the bound `LIN/K ≤ 0` cannot be beaten, and `K = 0` is a junk
division.) -/
def thm_gaps_c : Prop :=
  ∀ lam : ℝ, lam ≠ 0 → ∀ K : ℝ, 0 < K →
    ∃ (m : ℕ) (M : Model (Fin 2) (Fin m)), IsSetting M ∧ CURat M lam < ALG M / K

theorem thm_gaps_c_verdict : thm_gaps_c := by
  sorry

/-- **main.tex Remark 32, last sentence.** "By Proposition 5, with `m ≤ 3` outcomes and a zero
reward, curved contracts can only lose to contracts that are non-monotone or pay at the zero
outcome": in a setting with at most `3` outcomes, distinct rewards (Prop 5's standing assumption)
and a zero reward, every limited-liability contract that is monotone in the reward and pays `0` at
the zero-reward outcome earns at most `CUR`.

"Lose" compares payoffs with `CUR`, the supremum over curved contracts (ties go to the principal,
`payoff`). By Prop 5(a), (c) such a contract is curved, or (for `m = 3`) on the boundary
`t_2 = 0` or `t_2 = t_3` of the curved family, a limit of curved contracts only. `payoff` is only
upper semicontinuous, so the boundary case does not follow from the limit alone; it needs a
perturbation into the curved family that keeps the implemented action. The principal's tie-break
provides one (argument checked independently by auditors B, D and E in audit round 2, with
numerics on tens of thousands of boundary contracts with engineered ties: if no inward direction
keeps the
implemented action `i` a best response, a Motzkin argument gives a mixture of `i`'s tied rivals
with the same cost and payment on the boundary but a strictly higher expected reward, which
contradicts the principal's choice of `i`). -/
def rem_small_m_loss : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    Fintype.card O ≤ 3 → Function.Injective M.reward → (∃ j, M.reward j = 0) →
      ∀ t : O → ℝ, Model.LimitedLiability t → IsRewardMonotone M.reward t →
        (∀ j, M.reward j = 0 → t j = 0) → payoff M t ≤ CUR M

theorem rem_small_m_loss_verdict : rem_small_m_loss := by
  sorry

/-! ### §8 Worked examples -/

/-- **main.tex Example 35 (convex optimum at a finite curvature), setting and linear part.**
`y = (1, 2, 3)`, `c = (0, 0.3, 1.5)`: welfare `(1, 1.7, 1.5)`, so `OPT = W = 1.7`. Linear: action 2
needs `α = 0.3` and yields `2(1 − 0.3) = 1.4`; action 3 needs `α = 1.2`; so `LIN = 1.4`. -/
def ex_convex_values : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    IsSetting M ∧ (∀ i, welfare M i = ![1, 17/10, 3/2] i) ∧ OPT M = 17/10 ∧
    maxWelfare M = 17/10 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 1} (3/10) ∧
    Implements M (linearWage M (3/10)) 1 ∧ payoff M (linearWage M (3/10)) = 7/5 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 2} (6/5) ∧ ALG M = 7/5

theorem ex_convex_values_verdict : ex_convex_values := by
  sorry

/-- **main.tex Example 35, curved part.** `λ̄_2 = log((1.5 − 0.3)/(0.3 − 0)) = log 4` and, on
`Λ_2`, `P_2(λ) = 0.3 (1 + e^{−λ})`, so `U_2(λ) = 1.7 − 0.3 e^{−λ}` increases from `1.4` at `λ = 0`
to `1.625 = 13/8` at `λ = log 4`, where action 2 drops out and `U*` falls to (exactly) `1.425 =
57/40` (the limit from the right), rising again towards `y_3 − c_3 = 1.5`. "Increases" is read as
strictly increasing on `Λ_2` (fix pass 2, reading convention). -/
def ex_convex_curved : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    curvatureThreshold M 1 = ((Real.log 4 : ℝ) : EReal) ∧
    (∀ lam ∈ curvatureSet M 1, minCurvedPayment M lam 1 = 3/10 * (1 + Real.exp (-lam))) ∧
    (∀ lam ∈ curvatureSet M 1, curvedUtility M lam 1 = 17/10 - 3/10 * Real.exp (-lam)) ∧
    StrictMonoOn (fun lam => curvedUtility M lam 1) (curvatureSet M 1) ∧
    curvedUtility M 0 1 = 7/5 ∧ curvedUtility M (Real.log 4) 1 = 13/8 ∧
    (∀ lam : ℝ, Real.log 4 < lam → lam ∉ curvatureSet M 1) ∧
    Tendsto (bestCurvedValue M) (𝓝[>] (Real.log 4)) (𝓝 (57/40)) ∧
    StrictMonoOn (bestCurvedValue M) (Set.Ioi (Real.log 4)) ∧
    Tendsto (bestCurvedValue M) atTop (𝓝 (3/2))

theorem ex_convex_curved_verdict : ex_convex_curved := by
  sorry

/-- **main.tex Example 35, optimum.** `LIN = 1.4 < CUR = 1.625 < OPT = 1.7`, attained (only) at
`(α*, λ*) = (log 4 / 40, log 4) ≈ (0.0347, 1.386)`, with payments `t = (3/40, 3/8, 63/40) ≈
(0.075, 0.375, 1.575)`, at which the agent is indifferent among all three actions (utility
`3/40`). -/
def ex_convex_optimum : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    ALG M = 7/5 ∧ CUR M = 13/8 ∧ OPT M = 17/10 ∧ ALG M < CUR M ∧ CUR M < OPT M ∧
    payoff M (curvedWage M (Real.log 4 / 40) (Real.log 4)) = CUR M ∧
    (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) = CUR M →
      α = Real.log 4 / 40 ∧ lam = Real.log 4) ∧
    curvedWage M (Real.log 4 / 40) (Real.log 4) = ![3/40, 3/8, 63/40] ∧
    ∀ i, M.agentUtility (curvedWage M (Real.log 4 / 40) (Real.log 4)) i = 3/40

theorem ex_convex_optimum_verdict : ex_convex_optimum := by
  sorry

/-- **main.tex Example 36 (concavity helps; `α > 1`; supremum not attained), setting and linear
part.** `R_G = 1`, `R_A = 2`. `A` needs `α = 0.5`, giving `1`; `α = 0` gives `R_G = 1`; `LIN = 1`. -/
def ex_concave_linear : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    IsSetting M ∧ expReward M 0 = 1 ∧ expReward M 1 = 2 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 1} (1/2) ∧
    Implements M (linearWage M (1/2)) 1 ∧ payoff M (linearWage M (1/2)) = 1 ∧
    Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧ ALG M = 1

theorem ex_concave_linear_verdict : ex_concave_linear := by
  sorry

/-- **main.tex Example 36, curved part.** `ρ_{GA}(λ) = φ_λ(4)/(4 φ_λ(2)) = (1 + e^{2λ})/4`, so
`U_A(λ) = 2 − 2/(3 − e^{2λ})` (on `Λ_A`), which is decreasing in `λ` (read: strictly, fix
pass 2) and tends to `4/3` as
`λ → −∞`; the limit contract is the "any success" bonus `β = 2/3` of Prop 4(c). The implementing
`α` is `0.60` at `λ = −0.5`, `2.0` at `λ = −3` and `6.7` at `λ = −10`: it exceeds `1` and
diverges.

The implementing `α` is `minCurvedShare`; in closed form it is
`2|λ|/((3 − e^{2λ})(1 − e^{2λ}))`. The three values are stated exactly and with main.tex's
rounding. -/
def ex_concave_curved : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    (∀ lam : ℝ, transferRatio M lam 0 1 = (1 + Real.exp (2 * lam)) / 4) ∧
    (∀ lam ∈ curvatureSet M 1, curvedUtility M lam 1 = 2 - 2 / (3 - Real.exp (2 * lam))) ∧
    StrictAntiOn (fun lam => curvedUtility M lam 1) (curvatureSet M 1) ∧
    Tendsto (fun lam => curvedUtility M lam 1) atBot (𝓝 (4/3)) ∧
    (∀ j, Tendsto (fun lam => curvedWage M (minCurvedShare M lam 1) lam j) atBot
      (𝓝 (if 0 < M.reward j then 2/3 else 0))) ∧
    minCurvedShare M (-1/2) 1 = 1 / ((3 - Real.exp (-1)) * (1 - Real.exp (-1))) ∧
    minCurvedShare M (-3) 1 = 6 / ((3 - Real.exp (-6)) * (1 - Real.exp (-6))) ∧
    minCurvedShare M (-10) 1 = 20 / ((3 - Real.exp (-20)) * (1 - Real.exp (-20))) ∧
    |minCurvedShare M (-1/2) 1 - 60/100| < 5/1000 ∧
    |minCurvedShare M (-3) 1 - 2| < 5/100 ∧
    |minCurvedShare M (-10) 1 - 67/10| < 5/100 ∧
    Tendsto (fun lam => minCurvedShare M lam 1) atBot atTop

theorem ex_concave_curved_verdict : ex_concave_curved := by
  sorry

/-- **main.tex Example 36, values.** `LIN = 1 < CUR = MON = 4/3 < OPT = 3/2`; the optimal contract
pays `0.5` on the middle outcome only and is not monotone; and `μ_{A,2}/R_A = 2 < μ_{G,2}/R_G = 4`
(consistently with Cor 25). -/
def ex_concave_values : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    ALG M = 1 ∧ CUR M = 4/3 ∧ MON M = 4/3 ∧ OPT M = 3/2 ∧
    (∀ t, IsOptimalContract M t ↔ t = ![0, 1/2, 0]) ∧ ¬ Monotone (![0, 1/2, 0] : Fin 3 → ℝ) ∧
    moment M 2 1 / expReward M 1 = 2 ∧ moment M 2 0 / expReward M 0 = 4

theorem ex_concave_values_verdict : ex_concave_values := by
  sorry

/-- **main.tex Example 37 (raising `α` lowers the expected reward)** (weak setting: A2, A3, no A1;
user decision). At `λ = 1/2`, `Φ = (0, 3.44, 5.11)` (exactly `(0, 2(e − 1), (4/5)(e² − 1))`) while
`R = (0, 2, 1.6)`. The agent chooses `O` for `α < 0.058`, `A` for `α ∈ [0.058, 0.179]` and `G` for
`α > 0.179`, the thresholds being exactly `α₁ = 1/(10(e − 1))` and `α₂ = 3/(4(e − 1)(2e − 3))`:
increasing the commission beyond `α₂` makes the agent switch to a costlier action with a lower
expected reward. With `λ = 0` action `G` is never chosen. -/
def ex_nonmono : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsNonmonoExample M →
    IsWeakSetting M ∧
    expTransfer M (1/2) 0 = 0 ∧ expTransfer M (1/2) 1 = 2 * (Real.exp 1 - 1) ∧
    expTransfer M (1/2) 2 = 4/5 * (Real.exp 2 - 1) ∧
    |expTransfer M (1/2) 1 - 344/100| < 5/1000 ∧ |expTransfer M (1/2) 2 - 511/100| < 5/1000 ∧
    expReward M 0 = 0 ∧ expReward M 1 = 2 ∧ expReward M 2 = 8/5 ∧
    (∀ α : ℝ, 0 ≤ α →
      (Implements M (curvedWage M α (1/2)) 0 ↔ α < 1 / (10 * (Real.exp 1 - 1))) ∧
      (Implements M (curvedWage M α (1/2)) 1 ↔ 1 / (10 * (Real.exp 1 - 1)) ≤ α ∧
        α ≤ 3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3))) ∧
      (Implements M (curvedWage M α (1/2)) 2 ↔ 3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3)) < α)) ∧
    |1 / (10 * (Real.exp 1 - 1)) - 58/1000| < 5/10000 ∧
    |3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3)) - 179/1000| < 5/10000 ∧
    ∀ α : ℝ, 0 ≤ α → ¬ Implements M (curvedWage M α 0) 2

theorem ex_nonmono_verdict : ex_nonmono := by
  sorry

/-! ## Ported DRT claims (Stage B → curved) -/

/-! The ports of `blueprint/curved/PORTING.md` (§3), grouped as there: G1 (claims about linear
contracts), G2 (claims that never mention linear contracts), G3 (ports that coincide with a
main.tex claim). Each keeps the hypotheses of its Stage B statement
(`LinearContractTheory/Showcase.lean`) verbatim, except where its docstring flags a ported or
added hypothesis.

* A **fixed-`λ`** port puts `∀ lam` in front and replaces the linear objects by their
  curvature-`λ` analogues (`curvedWage`, `CURat`, `curvedImpl`, `Ncurved`, `minShareCurved`,
  `IsCurvedImplEnum`, `chainShareCurved`, `indiffShareCurved`, `affineCurvedWage`). A **sup** port
  replaces the linear class by all curved contracts (`α ≥ 0`, every `λ`: `CUR`, `NcurvedAny`).
* **The two roles of `R`** (PORTING §1.4). Where `R` is the agent's slope (`α R_a` in payments,
  line slopes, indifference shares, the sort key of enumerations, `c/R` in `chainShare`) it becomes
  `Φ(λ)`. Where it is the principal's revenue (`(1 − α) R_a` becomes `R_a − α Φ_a(λ)`), in welfare
  `R − c`, in A1–A4 and in the bucket hypotheses, it stays `R`.
* **Envelope.** DRT's `OnUpperEnvelope` is reused with slopes `Φ(λ)`:
  `OnUpperEnvelope (expTransfer M lam) M.cost α a` (orchestrator decision 3).
* A comment `-- EXPECTED FALSE:` gives PORTING's witness (§4) for a port it expects to be false,
  and `-- OPEN` marks a port it expects to be an open problem. The claims are stated faithfully
  either way; a refutation changes only the verdict.
-/

/-! ### (G1) Linear-contract claims, ported -/

/-- **Port of DRT Obs 1 (fixed λ).** (PORTING #6.) Under the curved contract `(α, λ)` the agent
gets `α Φ_a(λ) − c_a` and the principal `R_a − α Φ_a(λ)`. In DRT's `(1 − α) R_a = R_a − α R_a`,
the first `R_a` is revenue (it stays) and the second is the slope (it becomes `Φ_a(λ)`). -/
def port_observation1 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam α : ℝ) (a : A),
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a ∧
      M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a

theorem port_observation1_verdict : port_observation1 := by
  sorry

-- EXPECTED FALSE: witness CC (PORTING §4; main.tex Example 36) at `λ = −3 ln 2`:
-- `CURat = 254/191` is attained only at `α = 24576 ln 2/12033 ≈ 1.416`, while `α ≤ 1` gives `1`.
/-- **Port of DRT §3, "`α ≤ 1` is w.l.o.g." (fixed λ).** (PORTING #7(a).) For every curvature
`λ`, the best payoff of curvature `λ` is the supremum over `α ∈ [0, 1]`, and some `α ∈ [0, 1]`
attains it. -/
def port_linearShare_le_one_wlog_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    CURat M lam = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, payoff M (curvedWage M α lam) = CURat M lam

theorem port_linearShare_le_one_wlog_a_verdict : port_linearShare_le_one_wlog_a := by
  sorry

-- EXPECTED FALSE: witness CC (PORTING §4): `CUR = 4/3` (approached as `λ → −∞`, `α → ∞`), while
-- the supremum over `α ∈ [0, 1]` is `≈ 1.3188` (attained at `α = 1`, `λ ≈ −1.374`).
/-- **Port of DRT §3, "`α ≤ 1` is w.l.o.g." (sup over λ).** (PORTING #7(b).) `CUR` is the
supremum over the curved contracts with `α ∈ [0, 1]` (and any `λ`), and one of them attains it. -/
def port_linearShare_le_one_wlog_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    CUR M = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (lam : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ lam : ℝ, payoff M (curvedWage M α lam) = CUR M

theorem port_linearShare_le_one_wlog_b_verdict : port_linearShare_le_one_wlog_b := by
  sorry

-- EXPECTED FALSE: witness W′ (PORTING §4) at `λ = ln 2`, `α = 2 ln 2/13`: actions 0 and 1 both
-- give the agent `2/13` and the principal `11/13`, so both are implemented.
/-- **Port of DRT Obs 2 (fixed λ).** (PORTING #8.) Under A1–A3, a curved contract with `α ≥ 0`
implements at most one action. -/
def port_observation2 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, 0 ≤ α → ∀ a b : A,
      Implements M (curvedWage M α lam) a → Implements M (curvedWage M α lam) b → a = b

theorem port_observation2_verdict : port_observation2 := by
  sorry

-- EXPECTED FALSE: witness O3 (PORTING §4: DRT's own example) at `λ = −ln 2`:
-- `curvedImpl = {0}` (the least share at which action 2 is a best response is
-- `α_{1,2} = 64 ln 2/7 ≈ 6.34 > 1`; `128 ln 2/31` is only its indifference share with action 0),
-- and the share `64 ln 2/7` implements action 2. (Both conjuncts hold for `λ > λ̄ ≈ −0.1644`;
-- auditor E, round 1.)
/-- **Port of DRT App. D.1, the example after Obs 3 (fixed λ).** (PORTING #10.) In DRT's example
(`x = (1, 3, 6)`, action `i` leads to outcome `i` surely, `c = (0, 1, 2)`), for every curvature
`λ`, exactly the first and the last action are implemented by curved contracts with
`α ∈ [0, 1]`, and the curved contract at the indifference share `α_{1,2}(λ)` (of the middle and
the last action) implements the first action. -/
def port_observation3_example : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsObservation3Example M → ∀ lam : ℝ,
    curvedImpl M lam = {0, 2} ∧
      Implements M (curvedWage M (indiffShareCurved M lam 1 2) lam) 0

theorem port_observation3_example_verdict : port_observation3_example := by
  sorry

/-- **Port of DRT §3, the enumeration of `I_N` (fixed λ).** (PORTING #11.) For every curvature
`λ`, the actions of `curvedImpl M λ` can be indexed `e 0, …, e (N_λ − 1)` by increasing `Φ(λ)`
(the slope of the agent's line). -/
def port_exists_linImplEnum : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam : ℝ, ∃ e : ℕ → A, IsCurvedImplEnum M lam e

theorem port_exists_linImplEnum_verdict : port_exists_linImplEnum := by
  sorry

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`: the envelope action is 0 at `α = 0` and
-- 1 at `α' = 1/2`, with welfare `1` then `1/2`.
/-- **Port of DRT Lemma 1 (fixed λ; welfare `R − c`).** (PORTING #12(a); orchestrator
decision 2.) Envelope of the agent's lines `α Φ_b(λ) − c_b` (ties to the highest slope). For
`0 ≤ α < α' ≤ 1`, if `a` is on the envelope at `α`, then some `a'` is on it at `α'`, and every such
`a'` is `a` or has `Φ_a(λ) < Φ_{a'}(λ)`, `c_a < c_{a'}` and `R_a − c_a ≤ R_{a'} − c_{a'}`
(welfare is revenue minus cost: it keeps `R`). -/
def port_lemma1_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α α' : ℝ, 0 ≤ α → α < α' → α' ≤ 1 → ∀ a : A,
      OnUpperEnvelope (expTransfer M lam) M.cost α a →
        (∃ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a') ∧
        ∀ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a' →
          a' = a ∨ (expTransfer M lam a < expTransfer M lam a' ∧ M.cost a < M.cost a' ∧
            welfare M a ≤ welfare M a')

theorem port_lemma1_a_verdict : port_lemma1_a := by
  sorry

/-- **Port of DRT Lemma 1 (fixed λ; welfare `Φ − c`).** (PORTING #12(b); orchestrator
decision 2.) As `port_lemma1_a`, with the welfare of `G_λ`, `Φ_a(λ) − c_a`, in the last
inequality. -/
def port_lemma1_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α α' : ℝ, 0 ≤ α → α < α' → α' ≤ 1 → ∀ a : A,
      OnUpperEnvelope (expTransfer M lam) M.cost α a →
        (∃ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a') ∧
        ∀ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a' →
          a' = a ∨ (expTransfer M lam a < expTransfer M lam a' ∧ M.cost a < M.cost a' ∧
            expTransfer M lam a - M.cost a ≤ expTransfer M lam a' - M.cost a')

theorem port_lemma1_b_verdict : port_lemma1_b := by
  sorry

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`, `α* = 3 ln 2/13`: actions 0 and 1 tie
-- for the agent (`3/13`) and the principal prefers 0 (`10/13 > 7/26`), so 0 is implemented, but
-- the envelope (ties to the highest slope) selects 1.
/-- **Port of DRT Lemma 2 (fixed λ).** (PORTING #13.) For `α ∈ [0, 1]`, the curved contract
`(α, λ)` implements `a` iff `a` is on the upper envelope of the lines `α Φ_b(λ) − c_b` (ties to
the highest slope).

The envelope's tie-break uses the slope `Φ(λ)` (orchestrator decision 3). DRT's "highest `R_a`"
carries both roles of `R`, and DRT justify it by the principal's choice (Lemma 2's proof). Under
curved contracts the principal breaks agent ties by welfare `R − c` (at a tie, maximizing
`R − αΦ` is maximizing `R − c`), which can differ from the highest slope; that difference is the
whole reason this port is expected false. The "principal tie-break" reading is stated as
`port_lemma2_welfare` (auditor D, round 1, S3; C3 decision). -/
def port_lemma2 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ a : A,
      (Implements M (curvedWage M α lam) a ↔ OnUpperEnvelope (expTransfer M lam) M.cost α a)

theorem port_lemma2_verdict : port_lemma2 := by
  sorry

/-- **Variant of port `port_lemma2`; not in DRT.** DRT Lemma 2 ported with the **principal's**
tie-break: for `α ∈ [0, 1]`, the curved contract `(α, λ)` implements `a` iff `a` is on the upper
envelope of the lines `α Φ_b(λ) − c_b`, with ties going to the highest welfare `R_b − c_b`
(`OnUpperEnvelopeWelfare`), which is what `Implements` selects. Hypotheses and the range of `α`
are those of `port_lemma2`.

It is definitional: the equivalence holds for every `α` and every model, with no setting
hypothesis (proved in Lean by auditors A and C, round 2); at `λ = 0`, under A2 and
`α ∈ [0, 1]`, `OnUpperEnvelopeWelfare` coincides with DRT's `OnUpperEnvelope` (auditor C,
round 2), so this is exactly DRT Lemma 2 at `λ = 0` (unfold `Implements`: at an agent tie, the principal's
`R_b − α Φ_b(λ)` differs from `R_b − c_b` by the common envelope value). It isolates the envelope's
slope tie-break as the only failure of `port_lemma2` (auditor C's witness W at `λ = ln 2`: actions
0 and 1 tie for the agent, the principal prefers 0, the slope tie-break selects 1; auditor D,
round 1, S3). -/
def port_lemma2_welfare : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ a : A,
      (Implements M (curvedWage M α lam) a ↔
        OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a)

theorem port_lemma2_welfare_verdict : port_lemma2_welfare := by
  sorry

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`, `i = 0`, `α = α* = 3 ln 2/13`: action 0
-- is implemented at `α*`, but `α* < α_{e 1}(λ) = α*` fails.
/-- **Port of DRT Cor 1 (fixed λ).** (PORTING #14.) Along an enumeration `e` of `curvedImpl M λ`
by increasing `Φ(λ)`, for `α ∈ [0, 1]`: if `i + 1 < N_λ`, the curved contract `(α, λ)` implements
`e i` iff `α_{e i}(λ) ≤ α < α_{e (i+1)}(λ)`; for the last action, iff `α_{e i}(λ) ≤ α`. -/
def port_corollary1 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i < Ncurved M lam →
      ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        (i + 1 < Ncurved M lam → (Implements M (curvedWage M α lam) (e i) ↔
          minShareCurved M lam (e i) ≤ α ∧ α < minShareCurved M lam (e (i + 1)))) ∧
        (i + 1 = Ncurved M lam → (Implements M (curvedWage M α lam) (e i) ↔
          minShareCurved M lam (e i) ≤ α))

theorem port_corollary1_verdict : port_corollary1 := by
  sorry

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`: `e = (0, 1)`, with welfare `1`, then
-- `1/2`.
/-- **Port of DRT Cor 2 (fixed λ; welfare `R − c`).** (PORTING #15(a); orchestrator
decision 2.) Welfare `R − c` increases along the enumeration of `curvedImpl M λ`. -/
def port_corollary2_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i + 1 < Ncurved M lam →
      welfare M (e i) ≤ welfare M (e (i + 1))

theorem port_corollary2_a_verdict : port_corollary2_a := by
  sorry

/-- **Port of DRT Cor 2 (fixed λ; welfare `Φ − c`).** (PORTING #15(b); orchestrator
decision 2.) The welfare of `G_λ`, `Φ(λ) − c`, increases along the enumeration of
`curvedImpl M λ`. -/
def port_corollary2_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i + 1 < Ncurved M lam →
      expTransfer M lam (e i) - M.cost (e i) ≤ expTransfer M lam (e (i + 1)) - M.cost (e (i + 1))

theorem port_corollary2_b_verdict : port_corollary2_b := by
  sorry

/-- **Port of DRT Cor 3 (fixed λ).** (PORTING #16.) Along an enumeration `e` of `curvedImpl M λ`,
the least implementing share is the indifference share with the previous action,
`α_{e i}(λ) = α_{e (i−1), e i}(λ)`, and `α_{e 0}(λ) = c_{e 0}/Φ_{e 0}(λ)`. -/
def port_corollary3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i < Ncurved M lam →
      minShareCurved M lam (e i) = chainShareCurved M lam e i

theorem port_corollary3_verdict : port_corollary3 := by
  sorry

/-- **Port of DRT Cor 4 (fixed λ; both roles of `R` preserved).** (PORTING #17(a).) Two settings
whose actions correspond by a bijection `b` preserving expected rewards (the revenue), costs and
expected transfers `Φ(λ)` (the slope) have the same implementability and the same principal
payoff under every curved contract `(α, λ)` with `α ∈ [0, 1]`. Hypothesis added: `b` preserves
`Φ(λ)` (DRT's "same `R`" carries both roles of `R`). -/
def port_corollary4_a : Prop :=
  ∀ {A O A' O' : Type} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O'), IsSetting M → IsSetting M' → ∀ b : A ≃ A',
    (∀ a, expReward M' (b a) = expReward M a) → (∀ a, M'.cost (b a) = M.cost a) →
    ∀ lam : ℝ, (∀ a, expTransfer M' lam (b a) = expTransfer M lam a) →
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      (∀ a, Implements M (curvedWage M α lam) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧
        payoff M (curvedWage M α lam) = payoff M' (curvedWage M' α lam)

theorem port_corollary4_a_verdict : port_corollary4_a := by
  sorry

-- EXPECTED FALSE: witness C4 (PORTING §4) at `λ = ln 2`, `α = ln 2/5`: both settings have
-- `R = (0, 2)` and the same costs, but `M` implements action 0 and `M′` action 1. (DRT: "This
-- property is special to linear contracts.")
/-- **Port of DRT Cor 4 (fixed λ; literal).** (PORTING #17(b).) As `port_corollary4_a`, but `b`
preserves only expected rewards and costs, as in DRT. -/
def port_corollary4_b : Prop :=
  ∀ {A O A' O' : Type} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O'), IsSetting M → IsSetting M' → ∀ b : A ≃ A',
    (∀ a, expReward M' (b a) = expReward M a) → (∀ a, M'.cost (b a) = M.cost a) →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      (∀ a, Implements M (curvedWage M α lam) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧
        payoff M (curvedWage M α lam) = payoff M' (curvedWage M' α lam)

theorem port_corollary4_b_verdict : port_corollary4_b := by
  sorry

/-- **Port of DRT Obs 5 (fixed λ).** (PORTING #19.) For `α₀, α₁ ≥ 0` and every curvature `λ`, the
affine-curved contract `α₀ + α₁ φ_λ(x)` pays the principal at most what the curved contract
`(α₁, λ)` does. -/
def port_observation5 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → ∀ lam : ℝ,
      payoff M (affineCurvedWage M α₀ α₁ lam) ≤ payoff M (curvedWage M α₁ lam)

theorem port_observation5_verdict : port_observation5 := by
  sorry

/-- **Port of DRT Lemma 3 (reading A).** (PORTING #20(A).) DRT's ambiguity set (the principal
knows only `R_a`) and curved contracts of a fixed curvature `λ`: for every limited-liability
contract `t` there are compatible distributions `F` and an affine-curved contract with
`α₀, α₁ ≥ 0` whose payoff under `F` is at least that of `t`. -/
def port_lemma3_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∀ t : O → ℝ, Model.LimitedLiability t →
      ∃ F, S.Compatible F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
        payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)

theorem port_lemma3_a_verdict : port_lemma3_a := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S, as an ambiguous setting with `T = Φ(ln 2)` (`m = 3`, so
-- the compatible `F` is unique): `t = linearWage (1/7)` earns `48/7`, while every affine-curved
-- contract of curvature `ln 2` earns at most `CURat = 1`. The witness does not depend on
-- `m = 3`: with a fourth, unused outcome (e.g. `x = 20`) the refutation is unchanged, since strict
-- convexity of `2^x` still forces the second action's law (auditor C, round 1). So it is not an
-- artifact of `IsAmbiguous`'s `3 ≤ card O`.
/-- **Port of DRT Lemma 3 (reading B).** (PORTING #20(B).) The principal knows `R_a` and
`T_a = Φ_a(λ)` for a fixed curvature `λ`: for every limited-liability contract `t` there are
distributions `F` compatible with `S` and `T` and an affine-curved contract with `α₀, α₁ ≥ 0`
whose payoff under `F` is at least that of `t`. Hypothesis ported: `IsAmbiguous` becomes
`IsAmbiguousAt lam T` (PORTING §1.3). -/
def port_lemma3_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ t : O → ℝ, Model.LimitedLiability t →
      ∃ F, S.CompatibleAt lam T F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
        payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)

theorem port_lemma3_b_verdict : port_lemma3_b := by
  sorry

/-- **Port of DRT Cor 5 (reading A).** (PORTING #21(A).) DRT's ambiguity set: for every curvature
`λ`, every affine-curved contract with `α₀, α₁ ≥ 0` has a curved contract `(α, λ)`, `α ≥ 0`, of
(weakly) higher worst-case payoff. -/
def port_corollary5_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ →
      ∃ α ≥ 0, S.worstCase (S.affineCurvedContract α₀ α₁ lam) ≤
        S.worstCase (S.curvedContract α lam)

theorem port_corollary5_a_verdict : port_corollary5_a := by
  sorry

/-- **Port of DRT Cor 5 (reading B).** (PORTING #21(B).) The principal knows `R_a` and
`T_a = Φ_a(λ)`: every affine-curved contract with `α₀, α₁ ≥ 0` has a curved contract `(α, λ)`,
`α ≥ 0`, of (weakly) higher worst-case payoff over the `F` compatible with `S` and `T`.
Hypothesis ported: `IsAmbiguous` becomes `IsAmbiguousAt lam T`. -/
def port_corollary5_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ →
      ∃ α ≥ 0, S.worstCaseAt lam T (S.affineCurvedContract α₀ α₁ lam) ≤
        S.worstCaseAt lam T (S.curvedContract α lam)

theorem port_corollary5_b_verdict : port_corollary5_b := by
  sorry

-- EXPECTED FALSE: exact witnesses (audit round 1).
-- * Auditor C, witness RA (PORTING §4) at `λ = 1`: `x = (0, 1, 2)`; action `z` (mean `1/2`,
--   cost `0`), action `i*` (mean `3/2`, cost `1/2`). Laws `F1`: `z = (3/4, 0, 1/4)`,
--   `i* = (1/4, 0, 3/4)`; `F3`: `z = (1/2, 1/2, 0)`, same `i*`. Their unique optimal shares are
--   `1/(e² − 1)` (payoff `3/4`) and `2/((e − 1)(3e + 1))` (payoff `3e/(3e + 1)`), which differ.
-- * Auditor E, at `λ = log 4`: `x = (0, 1, 2)`, `R = (1/2, 1)`, `c = (0, 1/10)`. Under
--   `F^A` (`F_0 = (3/4, 0, 1/4)`, `F_1 = δ_1`) action 1 is never a best response, so `α = 0` is
--   the only optimal share; under `F^B` (`F_0 = (1/2, 1/2, 0)`, `F_1 = δ_1`) the share
--   `log 4/15` earns `4/5 > 1/2`. No share is optimal under both.
/-- **Port of DRT §4, "an optimal linear contract is well defined" (reading A).** (PORTING
#22(A).) DRT's ambiguity set: for every curvature `λ`, some `α ≥ 0` gives an optimal curved
contract of curvature `λ` under every compatible `F` (DRT's argument goes through Cor 4, whose
literal port `port_corollary4_b` is expected false). -/
def port_optimalLinear_exists_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∃ α, S.IsOptimalCurved lam α

theorem port_optimalLinear_exists_a_verdict : port_optimalLinear_exists_a := by
  sorry

/-- **Port of DRT §4, "an optimal linear contract is well defined" (reading B).** (PORTING
#22(B).) The principal knows `R_a` and `T_a = Φ_a(λ)`: some `α ≥ 0` gives an optimal curved
contract of curvature `λ` under every `F` compatible with `S` and `T`. Hypothesis ported:
`IsAmbiguous` becomes `IsAmbiguousAt lam T`. -/
def port_optimalLinear_exists_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∃ α, S.IsOptimalCurvedAt lam T α

theorem port_optimalLinear_exists_b_verdict : port_optimalLinear_exists_b := by
  sorry

-- EXPECTED FALSE: exact witnesses (audit round 1).
-- * Auditor C, witness RA (PORTING §4) at `λ = 1`, data as for `port_optimalLinear_exists_a`:
--   the linear contract `1/2` has worst-case payoff `3/4`. For `α < 2/((e − 1)(e + 3))`, the
--   laws `F_B` (`z = (3/4, 0, 1/4)`, `i* = (0, 1/2, 1/2)`) give payoff `≤ 1/2`; for larger `α`,
--   the laws `F_A = F1` (`z = (3/4, 0, 1/4)`, `i* = (1/4, 0, 3/4)`) give payoff `< 3/4`.
--   (`max_α min_F payoff ≈ 0.5246`.)
-- * Auditor E, at `λ = log 4`, data as for `port_optimalLinear_exists_a`: the linear contract
--   `1/5` ties the agent under every compatible `F` and earns `4/5`, so its worst case is `4/5`;
--   under `F^A` every curved contract of curvature `log 4` earns `≤ 1/2`.
/-- **Port of DRT Thm 1 (reading A).** (PORTING #23(A).) DRT's ambiguity set: for every curvature
`λ`, some curved contract `(α, λ)`, `α ≥ 0`, has maximum worst-case payoff among all
limited-liability contracts. Stated in `∃`-form, not DRT's "an optimal `α` is robustly optimal":
`IsOptimalCurved` can be unsatisfiable (see `port_optimalLinear_exists_a`), which would make the
implication form vacuously true. -/
def port_theorem1_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∃ α ≥ 0, ∀ t : O → ℝ, Model.LimitedLiability t →
      S.worstCase t ≤ S.worstCase (S.curvedContract α lam)

theorem port_theorem1_a_verdict : port_theorem1_a := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S, as an ambiguous setting with `T = Φ(ln 2)`: the linear
-- contract `1/7` has worst-case payoff `48/7`, every curved contract of curvature `ln 2` at most
-- `1`.
/-- **Port of DRT Thm 1 (reading B).** (PORTING #23(B).) The principal knows `R_a` and
`T_a = Φ_a(λ)`: an optimal curved contract of curvature `λ` (`IsOptimalCurvedAt`) has maximum
worst-case payoff, over the `F` compatible with `S` and `T`, among all limited-liability
contracts. Hypothesis ported: `IsAmbiguous` becomes `IsAmbiguousAt lam T`, and `IsOptimalLinear`
becomes `IsOptimalCurvedAt lam T`. -/
def port_theorem1_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ α : ℝ, S.IsOptimalCurvedAt lam T α →
      ∀ t : O → ℝ, Model.LimitedLiability t →
        S.worstCaseAt lam T t ≤ S.worstCaseAt lam T (S.curvedContract α lam)

theorem port_theorem1_b_verdict : port_theorem1_b := by
  sorry

-- EXPECTED FALSE: witness P (PORTING §4) at `λ = ln 2`: the left side is `1/10`, the right side
-- `3 − 266/65 = −71/65`.
/-- **Port of DRT Obs 6 (fixed λ).** (PORTING #24.) If `Φ_{a'}(λ) < Φ_a(λ)` and
`R_{a'} − c_{a'} ≤ R_a − c_a`, then `W_a − W_{a'} ≤ R_a − α_{a',a}(λ) Φ_a(λ)` (DRT's
`(1 − α_{a',a}) R_a`, revenue minus share times slope). Hypothesis ported: DRT's `R_{a'} < R_a`
is a slope condition (it makes the indifference share well defined), so it becomes
`Φ_{a'}(λ) < Φ_a(λ)`. -/
def port_observation6 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (a a' : A), expTransfer M lam a' < expTransfer M lam a →
      welfare M a' ≤ welfare M a →
        welfare M a - welfare M a' ≤
          expReward M a - indiffShareCurved M lam a' a * expTransfer M lam a

theorem port_observation6_verdict : port_observation6 := by
  sorry

-- EXPECTED FALSE: witness P (PORTING §4) at `λ = ln 2`, `k = 1`: `W_{e 1} = 11/10`, while the sum
-- is `1 − 71/65 = −6/65`.
/-- **Port of DRT Lemma 4 (fixed λ).** (PORTING #25.) Along an enumeration `e` of
`curvedImpl M λ`, for every `k < N_λ`,
`R_{e k} − c_{e k} ≤ ∑_{i ≤ k} (R_{e i} − α_{e (i−1), e i}(λ) Φ_{e i}(λ))`. -/
def port_lemma4 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ k : ℕ, k < Ncurved M lam →
      welfare M (e k) ≤
        ∑ i ∈ Finset.range (k + 1),
          (expReward M (e i) - chainShareCurved M lam e i * expTransfer M lam (e i))

theorem port_lemma4_verdict : port_lemma4 := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S at `λ = ln 2`: `curvedImpl = {0}`, so the top welfare is
-- `1`, while `W_1 = 7 = OPT`.
/-- **Port of DRT Lemma 5 (fixed λ).** (PORTING #26.) The top action `e (N_λ − 1)` of
`curvedImpl M λ` maximizes welfare, and `OPT ≤ R_{e (N_λ − 1)} − c_{e (N_λ − 1)}`. (Under A3 the
zero-cost action is implemented at `α = 0`, so `N_λ ≥ 1` and `N_λ − 1` is not truncated.) -/
def port_lemma5 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e →
      (∀ a, welfare M a ≤ welfare M (e (Ncurved M lam - 1))) ∧
        OPT M ≤ welfare M (e (Ncurved M lam - 1))

theorem port_lemma5_verdict : port_lemma5 := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S at `λ = ln 2`: `OPT = 7`, `N_λ = 1` and `CURat = 1`.
/-- **Port of DRT Thm 2 (fixed λ).** (PORTING #27(a).) For every curvature `λ`, curved contracts
of curvature `λ` lose at most a factor `N_λ ≤ n`: `OPT ≤ N_λ · CURat λ`. -/
def port_theorem2_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    OPT M ≤ Ncurved M lam * CURat M lam ∧ Ncurved M lam ≤ Fintype.card A

theorem port_theorem2_a_verdict : port_theorem2_a := by
  sorry

/-- **Port of DRT Thm 2 (sup over λ).** (PORTING #27(b); orchestrator decision 7.) Curved
contracts lose at most a factor `N_cur ≤ n`: `OPT ≤ N_cur · CUR`, where `N_cur` counts the actions
implemented by some curved contract with `α ∈ [0, 1]` and any curvature. -/
def port_theorem2_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    OPT M ≤ NcurvedAny M * CUR M ∧ NcurvedAny M ≤ Fintype.card A

theorem port_theorem2_b_verdict : port_theorem2_b := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S at `λ = ln 2`: `W_1 = 7 > 1 = N_λ · CURat`.
/-- **Port of DRT Thm 2, welfare version (fixed λ).** (PORTING #28(a).) For every curvature `λ`
and every action `a`, `R_a − c_a ≤ N_λ · CURat λ`. -/
def port_theorem2_welfare_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (a : A), welfare M a ≤ Ncurved M lam * CURat M lam

theorem port_theorem2_welfare_a_verdict : port_theorem2_welfare_a := by
  sorry

/-- **Port of DRT Thm 2, welfare version (sup over λ).** (PORTING #28(b).) For every action `a`,
`R_a − c_a ≤ N_cur · CUR`. -/
def port_theorem2_welfare_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ a : A, welfare M a ≤ NcurvedAny M * CUR M

theorem port_theorem2_welfare_b_verdict : port_theorem2_welfare_b := by
  sorry

-- EXPECTED FALSE: at `n = 2`, `ε = 1/2` (PORTING §4, CT): by main.tex Cor 28 (`cor_two`),
-- `CUR = OPT` on every two-action MLRP setting, so `0 < CUR ∧ (3/2) CUR ≤ OPT` is impossible.
-- The refutation needs `cor_two_value` (or `OPT < (3/2) CUR` for `n = 2`). It also fails at every
-- `n ≥ 2` by `mlrp_gap_upper` (auditor E, round 2; see `port_theorem3_a_ge3`).
/-- **Port of DRT Thm 3 (sup over λ).** (PORTING #29(a).) For every `n` and `ε > 0` there is an
MLRP setting with `n` actions and `n` outcomes where curved contracts lose a factor of at least
`n − ε` (`0 < CUR` and `(n − ε) CUR ≤ OPT`), and `MON = OPT`. -/
def port_theorem3_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_a_verdict : port_theorem3_a := by
  sorry

-- EXPECTED FALSE: by `mlrp_gap_upper` (auditor E, round 2): on every MLRP setting with
-- `n ≥ 2` actions, `OPT ≤ (n − 1)·CUR`, so `(n − ε)·CUR ≤ OPT` fails for `ε < 1` (take `n = 3`,
-- `ε = 1/2`). The implication "bound ⇒ ¬ this claim" is kernel-checked in auditor E's scratch.
/-- **Variant of port `port_theorem3_a`; not in DRT.** As `port_theorem3_a`, but only for
`n ≥ 3` actions. The original is refuted at `n = 2` (auditors C and E, round 1: on every
two-action MLRP setting `CUR = OPT`, so `0 < CUR ∧ (3/2) CUR ≤ OPT` is impossible). For `n ≥ 3`
it is expected false too, by `mlrp_gap_upper` (auditor E, round 2); main.tex Open question 1
stays open beyond MLRP settings. -/
def port_theorem3_a_ge3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_a_ge3_verdict : port_theorem3_a_ge3 := by
  sorry

/-- **Port of DRT Thm 3 (fixed λ).** (PORTING #29(b).) For every curvature `λ`, `n` and `ε > 0`
there is an MLRP setting with `n` actions and `n` outcomes where curved contracts of curvature
`λ` lose a factor of at least `n − ε` (`0 < CURat λ` and `(n − ε) CURat λ ≤ OPT`), and
`MON = OPT`.

Note (auditor C, round 1): with the binder order `∀ λ ∃ M`, this follows from DRT Thm 3 by
rescaling (`G_k = (k c, F, k x)` has effective curvature `k λ → 0`) together with upper
semicontinuity of the payoff at `λ = 0`, so it carries little information beyond DRT. The order
`∃ M ∀ λ` would coincide with the sup port `port_theorem3_a`. -/
def port_theorem3_b : Prop :=
  ∀ lam : ℝ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_b_verdict : port_theorem3_b := by
  sorry

-- EXPECTED FALSE: at `n = 2` (PORTING §4, CT), as `port_theorem3_a` (needs `cor_two_value`), and
-- at every `n ≥ 2` by `mlrp_gap_upper` (auditor E, round 2; see `port_theorem7_a_ge3`).
/-- **Port of DRT Thm 7 (sup over λ).** (PORTING #30(a); orchestrator decision 7.) For every `n`
and `ε > 0` there is an MLRP setting with `n` actions and `3` outcomes where curved contracts lose
a factor of at least `n − ε`, and all `n` actions are implemented by curved contracts with
`α ∈ [0, 1]` (`N_cur = n`, the port of DRT's `N = n`). -/
def port_theorem7_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ NcurvedAny M = n

theorem port_theorem7_a_verdict : port_theorem7_a := by
  sorry

-- EXPECTED FALSE: by `mlrp_gap_upper` (auditor E, round 2): on every MLRP setting with
-- `n ≥ 2` actions, `OPT ≤ (n − 1)·CUR`, so `(n − ε)·CUR ≤ OPT` fails for `ε < 1` (take `n = 3`,
-- `ε = 1/2`). The implication "bound ⇒ ¬ this claim" is kernel-checked in auditor E's scratch.
/-- **Variant of port `port_theorem7_a`; not in DRT.** As `port_theorem7_a`, but only for
`n ≥ 3` actions. The original is refuted at `n = 2` (auditors C and E, round 1: main.tex Cor 28's
`CUR = OPT` on two-action MLRP settings). For `n ≥ 3` it is expected false too, by
`mlrp_gap_upper` (auditor E, round 2). -/
def port_theorem7_a_ge3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ NcurvedAny M = n

theorem port_theorem7_a_ge3_verdict : port_theorem7_a_ge3 := by
  sorry

/-- **New claim (not in main.tex or DRT; found by auditor E in audit round 2).** On an MLRP
setting with `n ≥ 2` actions, the optimal contract beats the best curved contract by a factor of
at most `n − 1`: `OPT ≤ (n − 1) · CUR`.

With `port_theorem6` (DRT Thm 6 ported: some MLRP setting has `(n − 1 − ε) · CUR ≤ OPT`), this
would make the worst case of `OPT / CUR` over MLRP settings exactly `n − 1`, settling main.tex
Open question 1 for MLRP settings; linear contracts lose up to `n` there (DRT Thms 3, 7). It
refutes `port_theorem3_a_ge3` and `port_theorem7_a_ge3`.

Paper proof (auditor E; checked independently by auditors B, C and D in audit round 3; not yet
formalized). Let `top` be the action with the largest `R`, which under A1 is strictly the
costliest. (1) Every `a ≠ top` has `welfare a ≤ (n − 1) · ALG`, argued **in the full setting**:
if `N ≤ n − 1`, by DRT Thm 2 (welfare); if `N = n`, `top` is the last action of `I_N`, and DRT
Lemma 4 on the prefix `e₀ … e_k` (`k ≤ n − 2`) bounds the welfare by `k + 1` linear payoffs
(Cors 1, 3), each at most `ALG`. (Deleting `top` and re-applying Thm 2 would need
`ALG (M − top) ≤ ALG M` and a version of Thm 2 without A2, which can fail once `top` is removed.)
(2) `CUR ≥ R_top − minpay(top)`: MLRP, reachability and A1 give `F_{top,ℓ} > F_{b,ℓ}` at the top
outcome `ℓ` for every `b ≠ top`; a one-line dual bound shows `top`'s minimal payment is a bonus on
`ℓ`; and as `λ → ∞` curved contracts keep `top` a best response with payment tending to it, which
needs `StrictMono M.reward` (a unique top outcome; with tied top rewards, `x = (0, 1, 1)`, the bound
fails at `n = 2`). (3) An optimal contract implements some `a ≠ top` (bound (1) and `ALG ≤ CUR`)
or `top` (bound (2), and `n − 1 ≥ 1`).

Numerics (audit round 3): no violation of the bound anywhere. Step (1) in exact rationals on
tens of thousands of settings (ratio at most 1, with equality cases). On DRT's Thm 6 family,
`OPT / CUR` approaches `n − 1` from below (1.98, 2.96, 3.94 at `n = 3, 4, 5`); adversarial
hill-climbing on `OPT / ((n − 1) · CUR)` peaks at about 0.97. `2 ≤ n` is needed: with one action,
A3 forces `c = 0`, so `OPT = R > 0` is possible while `(n − 1) · CUR = 0`. -/
def mlrp_gap_upper : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsMLRPSetting M → 2 ≤ n →
    OPT M ≤ ((n : ℝ) - 1) * CUR M

theorem mlrp_gap_upper_verdict : mlrp_gap_upper := by
  sorry

/-- **Port of DRT Thm 7 (fixed λ).** (PORTING #30(b).) For every curvature `λ`, `n` and `ε > 0`
there is an MLRP setting with `n` actions and `3` outcomes where curved contracts of curvature `λ`
lose a factor of at least `n − ε`, and all `n` actions are in `curvedImpl M λ` (`N_λ = n`).

Note (auditor C, round 1): as for `port_theorem3_b`, with `∀ λ ∃ M` this follows from DRT Thm 7
by rescaling (effective curvature `k λ → 0`), so it carries little information beyond DRT; the
order `∃ M ∀ λ` would essentially coincide with the sup port `port_theorem7_a`. -/
def port_theorem7_b : Prop :=
  ∀ lam : ℝ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ Ncurved M lam = n

theorem port_theorem7_b_verdict : port_theorem7_b := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S with `H = 16`, at `λ = ln 2`: `K = 2`, and
-- `W_1 = 7 > 4 = 2K · CURat`.
/-- **Port of DRT Thm 4 (fixed λ).** (PORTING #31(a).) If every expected reward lies in `[1, H)`,
then for every curvature `λ`: `R_a − c_a ≤ 2K · CURat λ` for every action, `OPT ≤ 2K · CURat λ`,
and `K ≤ ⌈log₂ H⌉`. The bucket count `K` (`rewardBuckets`) is of expected rewards, a revenue
role: it keeps `R`. -/
def port_theorem4_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ H : ℝ, (∀ a, expReward M a ∈ Set.Ico 1 H) → ∀ lam : ℝ,
      (∀ a, welfare M a ≤ 2 * rewardBuckets M * CURat M lam) ∧
        OPT M ≤ 2 * rewardBuckets M * CURat M lam ∧ rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊

theorem port_theorem4_a_verdict : port_theorem4_a := by
  sorry

/-- **Port of DRT Thm 4 (sup over λ).** (PORTING #31(b).) If every expected reward lies in
`[1, H)`, then `R_a − c_a ≤ 2K · CUR` for every action, `OPT ≤ 2K · CUR`, and `K ≤ ⌈log₂ H⌉`. -/
def port_theorem4_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ H : ℝ, (∀ a, expReward M a ∈ Set.Ico 1 H) →
      (∀ a, welfare M a ≤ 2 * rewardBuckets M * CUR M) ∧
        OPT M ≤ 2 * rewardBuckets M * CUR M ∧ rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊

theorem port_theorem4_b_verdict : port_theorem4_b := by
  sorry

-- OPEN: PORTING §5.3 (an instance of main.tex Open question 1). Trivial for `n ≤ 2`
-- (`n/2 ≤ 1`, `CUR ≤ OPT`); for `n ≥ 3` it needs an MLRP family with `n` outcomes, expected
-- rewards in `[1, H)` and `OPT ≥ (n/2) CUR`, and none is known.
/-- **Port of DRT Cor 6 (sup over λ).** (PORTING #32(a).) For every range `[1, H)` there is an
MLRP setting with `n = ⌈log₂ H⌉` actions and `n` outcomes, with all expected rewards in `[1, H)`,
where curved contracts lose a factor of at least `n/2`. -/
def port_corollary6_a : Prop :=
  ∀ H : ℝ, 1 < H → ∀ n : ℕ, n = ⌈Real.logb 2 H⌉₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < CUR M ∧ (n / 2) * CUR M ≤ OPT M

theorem port_corollary6_a_verdict : port_corollary6_a := by
  sorry

/-- **Port of DRT Cor 6 (fixed λ).** (PORTING #32(b); expected verdict: unclear, since the
scaling argument of `port_theorem3_b` would move the rewards out of `[1, H)`.) For every curvature
`λ` and every range `[1, H)` there is an MLRP setting with `n = ⌈log₂ H⌉` actions and `n`
outcomes, with all expected rewards in `[1, H)`, where curved contracts of curvature `λ` lose a
factor of at least `n/2`. -/
def port_corollary6_b : Prop :=
  ∀ lam : ℝ, ∀ H : ℝ, 1 < H → ∀ n : ℕ, n = ⌈Real.logb 2 H⌉₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < CURat M lam ∧
        (n / 2) * CURat M lam ≤ OPT M

theorem port_corollary6_b_verdict : port_corollary6_b := by
  sorry

-- EXPECTED FALSE: PORTING §4 instance S′ (no A3; `IsCostRangeSetting` with `C = 4`) at
-- `λ = ln 2`: `L = 2`, `CURat = 1` and `W_1 = 10 > 8 = 4L · CURat`.
/-- **Port of DRT Thm 5 (fixed λ).** (PORTING #33(a).) If every cost lies in `[1, C)`
(`IsCostRangeSetting`: A1, A2, no A3), then for every curvature `λ`: `R_a − c_a ≤ 4L · CURat λ`
for every action, `OPT ≤ 4L · CURat λ`, and `L ≤ ⌈log₂ C⌉`. -/
def port_theorem5_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (C : ℝ), IsCostRangeSetting M C →
    ∀ lam : ℝ,
      (∀ a, welfare M a ≤ 4 * costBuckets M * CURat M lam) ∧
        OPT M ≤ 4 * costBuckets M * CURat M lam ∧ costBuckets M ≤ ⌈Real.logb 2 C⌉₊

theorem port_theorem5_a_verdict : port_theorem5_a := by
  sorry

/-- **Port of DRT Thm 5 (sup over λ).** (PORTING #33(b).) If every cost lies in `[1, C)`, then
`R_a − c_a ≤ 4L · CUR` for every action, `OPT ≤ 4L · CUR`, and `L ≤ ⌈log₂ C⌉`. -/
def port_theorem5_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (C : ℝ), IsCostRangeSetting M C →
    (∀ a, welfare M a ≤ 4 * costBuckets M * CUR M) ∧
      OPT M ≤ 4 * costBuckets M * CUR M ∧ costBuckets M ≤ ⌈Real.logb 2 C⌉₊

theorem port_theorem5_b_verdict : port_theorem5_b := by
  sorry

-- OPEN: PORTING §5.3 (an instance of main.tex Open question 1). Trivial for `n = 3`
-- (`(n − 1)/2 = 1`); open for `n ≥ 4`.
/-- **Port of DRT Cor 7 (sup over λ).** (PORTING #34(a).) For every range `[1, C)` with
`log₂(2C) ≥ 3` there is a setting with `n = ⌊log₂(2C)⌋` actions and `n` outcomes, satisfying
MLRP, with all costs in `[1, C)`, where curved contracts lose a factor of at least `(n − 1)/2`. -/
def port_corollary7_a : Prop :=
  ∀ C : ℝ, 1 < C → 3 ≤ Real.logb 2 (2 * C) → ∀ n : ℕ, n = ⌊Real.logb 2 (2 * C)⌋₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CUR M ∧ ((n - 1) / 2) * CUR M ≤ OPT M

theorem port_corollary7_a_verdict : port_corollary7_a := by
  sorry

/-- **Port of DRT Cor 7 (fixed λ).** (PORTING #34(b); expected verdict: unclear, as for
`port_corollary6_b`: the cost range is fixed.) For every curvature `λ` and every range `[1, C)`
with `log₂(2C) ≥ 3` there is a setting as in `port_corollary7_a` where curved contracts of
curvature `λ` lose a factor of at least `(n − 1)/2`. -/
def port_corollary7_b : Prop :=
  ∀ lam : ℝ, ∀ C : ℝ, 1 < C → 3 ≤ Real.logb 2 (2 * C) → ∀ n : ℕ,
    n = ⌊Real.logb 2 (2 * C)⌋₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CURat M lam ∧ ((n - 1) / 2) * CURat M lam ≤ OPT M

theorem port_corollary7_b_verdict : port_corollary7_b := by
  sorry

/-- **Port of DRT Ex 2 (fixed λ and sup over λ).** (PORTING #49; it is also PORTING's witness
X2.) In DRT's Example 2 (`x = (1, 3)`, deterministic, `c = (0, 4/3)`), the contract `(0, 4/3)`
implements `a₂` with payoff `5/3 = OPT`. Curved contracts approach but never attain it:
`CUR = 5/3`, and every curved contract earns less. For every curvature `λ`, the best payoff of
curvature `λ` is `max(1, U(λ))` with `U(λ) = 5/3 − (4/3)/(e^{2λ} + e^λ)`: `α = 0` implements `a₁`
with payoff `1`, and the share `α_λ = (4/3)/(φ_λ(3) − φ_λ(1))` (DRT's `2/3` at `λ = 0`)
implements `a₂` with payoff `U(λ)`. -/
def port_example2 : Prop :=
  ∀ M : Model (Fin 2) (Fin 2), IsExample2 M →
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ CUR M = 5/3 ∧
    (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) < 5/3) ∧
    (∀ lam : ℝ, CURat M lam = max 1 (5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam))) ∧
    (∀ lam : ℝ, Implements M (curvedWage M 0 lam) 0 ∧ payoff M (curvedWage M 0 lam) = 1) ∧
    ∀ lam : ℝ,
      Implements M (curvedWage M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) 1 ∧
        payoff M (curvedWage M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) =
          5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam)

theorem port_example2_verdict : port_example2 := by
  sorry

/-! ### (G2) Claims that never mention linear contracts, ported

Not ported (PORTING §5.4; listed in the module docstring): `proposition1`,
`proposition1_converse_fails`, `optimalContract_exists_sparse`, `observation4`, `lemma6`,
`example3`–`example6`. -/

/-- **Port of DRT §2, "there is always an individually rational choice of action" (fixed λ).**
(PORTING #3.) Under A1–A3, every curved contract with `α ≥ 0` implements some action (curved
contracts have limited liability, main.tex Prop 2(b)). -/
def port_exists_implements_of_limitedLiability : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α : ℝ, 0 ≤ α → ∀ lam : ℝ, ∃ a : A, Implements M (curvedWage M α lam) a

theorem port_exists_implements_of_limitedLiability_verdict :
    port_exists_implements_of_limitedLiability := by
  sorry

/-- **Port of DRT §2, "an optimal contract exists, and it is a min-pay contract" (fixed λ;
attained).** (PORTING #4(a); orchestrator decision 5.) For every curvature `λ`, some curved
contract `(α, λ)`, `α ≥ 0`, implements an action `a` at the minimal payment `P_a(λ)`
(`minCurvedPayment`) and attains the best payoff `CURat λ` of curvature `λ`. Both ports of this
row are attainment claims: this one at a fixed curvature, `port_optimalContract_exists_b` over
all curvatures (neither is a supremum reading). -/
def port_optimalContract_exists_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    ∃ (a : A) (α : ℝ), 0 ≤ α ∧ Implements M (curvedWage M α lam) a ∧
      α * expTransfer M lam a = minCurvedPayment M lam a ∧
      payoff M (curvedWage M α lam) = CURat M lam

theorem port_optimalContract_exists_a_verdict : port_optimalContract_exists_a := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): `CUR = 5/3` is not attained.
/-- **Port of DRT §2, "an optimal contract exists, and it is a min-pay contract" (sup over λ;
attained).** (PORTING #4(b); orchestrator decision 5.) Some curved contract `(α, λ)`, `α ≥ 0`,
implements an action `a` at the least payment of all curved contracts making `a` a best
response, and attains `CUR`. -/
def port_optimalContract_exists_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∃ (a : A) (α lam : ℝ), 0 ≤ α ∧ Implements M (curvedWage M α lam) a ∧
      M.payment (curvedWage M α lam) a =
        sInf {M.payment (curvedWage M β l) a |
          (β : ℝ) (l : ℝ) (_ : 0 ≤ β ∧ M.BestResponse (curvedWage M β l) a)} ∧
      payoff M (curvedWage M α lam) = CUR M

theorem port_optimalContract_exists_b_verdict : port_optimalContract_exists_b := by
  sorry

-- EXPECTED FALSE: witness P3 (PORTING §4; `IsSetting`, sorted rewards): the monotone contract
-- `t = (0, 0, 5/7, 5/7)` makes action 1 a best response, but `Λ_1 = ∅`. (Only `⟸` fails; `⟹` is
-- main.tex Cor 22, first sentence.)
/-- **Port of DRT Prop 3 (sup over λ).** (PORTING #37; orchestrator decision 6.) An action is
curved-implementable (`Λ_a ≠ ∅`: a best response to some curved contract; DRT: monotonely
implementable) iff no convex combination of the other actions has a first-order stochastically
dominating distribution at a lower cost. Hypothesis added: `Monotone M.reward`, which ties the
outcome order (of first-order dominance) to the rewards that curved contracts see; DRT's §2
convention assumes it.

Note (auditor D, round 1): as in Stage B, there is no setting hypothesis, and in particular no
hypothesis of nonnegative rewards. With negative rewards curved contracts need not have limited
liability, unlike DRT's monotone contracts. The expected refutation (witness P3) is an
`IsSetting` instance, so this does not affect it. -/
def port_proposition3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O), Monotone M.reward →
    ∀ a : A, (CurvedImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a)

theorem port_proposition3_verdict : port_proposition3 := by
  sorry

-- EXPECTED FALSE: witness E5 (PORTING §4; the PAPER_ERRATA §5 instance, not MLRP): `OPT = 5/4`,
-- while `CUR ≤ MON = 1`.
/-- **Port of DRT Prop 5 (sup over λ; `CUR = OPT`).** (PORTING #43(a); orchestrator decision 5.)
With two actions, if an optimal contract implements the costly action `a₂`, curved contracts are
optimal in the limit: `CUR = OPT`. (DRT's optimal contract pays on one outcome only; curved
contracts approach paying on the top outcome only as `λ → ∞`.) -/
def port_proposition5_a : Prop :=
  ∀ {O : Type} [Fintype O] (M : Model (Fin 2) O), IsSetting M → M.cost 0 = 0 →
    (∃ t, IsOptimalContract M t ∧ Implements M t 1) → CUR M = OPT M

theorem port_proposition5_a_verdict : port_proposition5_a := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): `CUR = OPT = 5/3` is not attained.
/-- **Port of DRT Prop 5 (sup over λ; attained).** (PORTING #43(b); orchestrator decision 5.) With
two actions, if an optimal contract implements the costly action `a₂`, some curved contract
(`α ≥ 0`) is optimal and implements `a₂`. -/
def port_proposition5_b : Prop :=
  ∀ {O : Type} [Fintype O] (M : Model (Fin 2) O), IsSetting M → M.cost 0 = 0 →
    (∃ t, IsOptimalContract M t ∧ Implements M t 1) →
      ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam) ∧
        Implements M (curvedWage M α lam) 1

theorem port_proposition5_b_verdict : port_proposition5_b := by
  sorry

-- EXPECTED FALSE: witness T (PORTING §4; tied top rewards, which `IsOrderedSetting` allows): the
-- minimum payment is `1/10`, the curved infimum `3/20`. (Likely true under
-- `StrictMono M.reward`: that variant is `port_lemma7_a_strict`.)
/-- **Port of DRT Lemma 7 (sup over λ; infimum).** (PORTING #44(a); orchestrator decisions 5
and 8.) Under MLRP, if the highest-cost action `a` is implementable, curved contracts reach its
minimum payment in the limit: the infimum of the payments of the curved contracts (`α ≥ 0`, any
`λ`) that make `a` a best response with participation equals the payment of a min-pay contract
for `a`. (The infimum is written directly, not via `minCurvedPayment`.) -/
def port_lemma7_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ t, M.IsMinPay 0 t a ∧
          sInf {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
            (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
              M.Participates 0 (curvedWage M α lam) a)} = M.payment t a

theorem port_lemma7_a_verdict : port_lemma7_a := by
  sorry

/-- **Variant of port `port_lemma7_a`; not in DRT.** As `port_lemma7_a`, plus
`StrictMono M.reward` (`IsOrderedSetting` gives only `Monotone M.reward`). It excludes the
counterexample of auditors C and E (round 1, witness T): tied top rewards `x = (0, 1, 1)`, where
curved contracts must pay equally on the two top outcomes (minimum payment `1/10`, curved
infimum `3/20`). -/
def port_lemma7_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ t, M.IsMinPay 0 t a ∧
          sInf {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
            (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
              M.Participates 0 (curvedWage M α lam) a)} = M.payment t a

theorem port_lemma7_a_strict_verdict : port_lemma7_a_strict := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): the minimum payment `4/3` for `a₂` is
-- never attained, since curved contracts pay `φ_λ(1) α > 0` at `x = 1`.
/-- **Port of DRT Lemma 7 (sup over λ; attained).** (PORTING #44(b); orchestrator decision 5.)
Under MLRP, if the highest-cost action `a` is implementable, some curved contract (`α ≥ 0`) is a
min-pay contract for `a`. -/
def port_lemma7_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ α lam : ℝ, 0 ≤ α ∧ M.IsMinPay 0 (curvedWage M α lam) a

theorem port_lemma7_b_verdict : port_lemma7_b := by
  sorry

-- EXPECTED FALSE: witness T (PORTING §4; CDFP is automatic for two actions):
-- `CUR = 3/5 < 13/20 = OPT`. (Likely true under `StrictMono M.reward`: see
-- `port_proposition6_a_strict`.)
/-- **Port of DRT Prop 6 (sup over λ; `CUR = OPT`).** (PORTING #45(a); orchestrator decision 5.)
Under MLRP, if some action satisfying CDFP is implemented by an optimal contract, curved contracts
are optimal in the limit: `CUR = OPT`. -/
def port_proposition6_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M

theorem port_proposition6_a_verdict : port_proposition6_a := by
  sorry

/-- **Variant of port `port_proposition6_a`; not in DRT.** As `port_proposition6_a`, plus
`StrictMono M.reward` (`IsOrderedSetting` gives only `Monotone M.reward`). It excludes the
counterexample of auditors C and E (round 1, witness T): tied top rewards `x = (0, 1, 1)`, where
`CUR = 3/5 < 13/20 = OPT`. -/
def port_proposition6_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M

theorem port_proposition6_a_strict_verdict : port_proposition6_a_strict := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): no optimal curved contract.
/-- **Port of DRT Prop 6 (sup over λ; attained).** (PORTING #45(b); orchestrator decision 5.)
Under MLRP, if some action satisfying CDFP is implemented by an optimal contract, some curved
contract (`α ≥ 0`) is optimal. -/
def port_proposition6_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) →
        ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)

theorem port_proposition6_b_verdict : port_proposition6_b := by
  sorry

/-- **Port of DRT Prop 7 (sup over λ; `CUR = OPT`).** (PORTING #46(a); orchestrator decision 5.)
With `m = 2` outcomes, curved contracts are optimal in the limit: `CUR = OPT`. -/
def port_proposition7_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → Fintype.card O = 2 → CUR M = OPT M

theorem port_proposition7_a_verdict : port_proposition7_a := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2, `m = 2`): no optimal curved contract.
/-- **Port of DRT Prop 7 (sup over λ; attained).** (PORTING #46(b); orchestrator decision 5.) With
`m = 2` outcomes, some curved contract (`α ≥ 0`) is optimal. -/
def port_proposition7_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → Fintype.card O = 2 →
      ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)

theorem port_proposition7_b_verdict : port_proposition7_b := by
  sorry

-- EXPECTED FALSE: witness T (PORTING §4): welfare `1/2 < 7/10` increases with cost, and
-- `CUR = 3/5 < 13/20 = OPT`. (Likely true under `StrictMono M.reward`: see
-- `port_proposition8_a_strict`.)
/-- **Port of DRT Prop 8 (sup over λ; `CUR = OPT`).** (PORTING #47(a); orchestrator decision 5.)
Under MLRP, if welfare strictly increases with cost, curved contracts are optimal in the limit:
`CUR = OPT`. -/
def port_proposition8_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') → CUR M = OPT M

theorem port_proposition8_a_verdict : port_proposition8_a := by
  sorry

/-- **Variant of port `port_proposition8_a`; not in DRT.** As `port_proposition8_a`, plus
`StrictMono M.reward` (`IsOrderedSetting` gives only `Monotone M.reward`). It excludes the
counterexample of auditors C and E (round 1, witness T): tied top rewards `x = (0, 1, 1)`, where
`CUR = 3/5 < 13/20 = OPT`. -/
def port_proposition8_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') → CUR M = OPT M

theorem port_proposition8_a_strict_verdict : port_proposition8_a_strict := by
  sorry

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2, welfare `1 < 5/3`): no optimal curved
-- contract.
/-- **Port of DRT Prop 8 (sup over λ; attained).** (PORTING #47(b); orchestrator decision 5.)
Under MLRP, if welfare strictly increases with cost, some curved contract (`α ≥ 0`) is
optimal. -/
def port_proposition8_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') →
        ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)

theorem port_proposition8_b_verdict : port_proposition8_b := by
  sorry

/-- **Port of DRT Ex 1 (sup over λ).** (PORTING #48.) In DRT's Example 1, `CUR = 231/80` (the
welfare `R_{a₄} − c_{a₄}` of the top action), no curved contract (`α ≥ 0`) attains it, and every
curved contract making `a₃` a best response pays more than `112/55` for it. -/
def port_example1 : Prop :=
  ∀ M : Model (Fin 4) (Fin 6), IsExample1 M →
    CUR M = 231/80 ∧ (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) < 231/80) ∧
      ∀ α lam : ℝ, 0 ≤ α → M.BestResponse (curvedWage M α lam) 2 →
        112/55 < M.payment (curvedWage M α lam) 2

theorem port_example1_verdict : port_example1 := by
  sorry

/-! ### (G3) Ports that coincide with a main.tex claim

DRT Prop 2's port (PORTING #36) is identical to main.tex Prop 13(d), and is stated once, as
`prop_carry_d` (hypothesis-free, citing both; orchestrator decision 9). The ports of DRT Obs 3 and
Thm 6 are kept beside their main.tex counterparts (`prop_joint_c`, `thm_gaps_b`). -/

/-- **Port of DRT Obs 3 (fixed λ).** (PORTING #9; kept beside main.tex Prop 15(c),
`prop_joint_c`, whose first part assumes only `Φ_i(λ) ≠ Φ_k(λ)`.) If `Φ_a(λ) < Φ_{a'}(λ)` and
`c_a < c_{a'}`, the curved contract at the indifference share `α_{a,a'}(λ)` makes the agent
indifferent between `a` and `a'`. Hypothesis ported: DRT's `R_a < R_{a'}` is a slope condition,
so it becomes `Φ_a(λ) < Φ_{a'}(λ)` (keeping `R` would allow `Φ_a(λ) = Φ_{a'}(λ)`, where the share
is the junk value `0`). -/
def port_observation3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam : ℝ) (a a' : A),
    expTransfer M lam a < expTransfer M lam a' → M.cost a < M.cost a' →
      indiffShareCurved M lam a a' * expTransfer M lam a - M.cost a =
        indiffShareCurved M lam a a' * expTransfer M lam a' - M.cost a'

theorem port_observation3_verdict : port_observation3 := by
  sorry

/-- **Port of DRT Thm 6 (sup over λ).** (PORTING #35; kept beside main.tex Thm 31(b),
`thm_gaps_b`, whose lower half it strengthens: MLRP and `4` outcomes.) For every `n` and `ε > 0`
there is an MLRP setting with `n` actions and `4` outcomes where curved contracts lose a factor of
at least `n − 1 − ε` (`0 < CUR` and `(n − 1 − ε) CUR ≤ OPT`). -/
def port_theorem6 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 4), IsMLRPSetting M ∧ 0 < CUR M ∧ (n - 1 - ε) * CUR M ≤ OPT M

theorem port_theorem6_verdict : port_theorem6 := by
  sorry

end CurvedContracts
