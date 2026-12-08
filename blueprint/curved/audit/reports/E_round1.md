# Auditor E, round 1: holistic audit of `CurvedContracts/Showcase.lean`

## Verdict

**SATISFIED.** I found no class E finding (E-def, E-stmt or E-junk).

- **E findings:** none.
- **F findings:** 8 main.tex claims and 33 ported claims are false as stated. Every one is already
  marked `-- SUSPECT` or `-- EXPECTED FALSE` in the file, and I disagree with none of the file's
  expected verdicts. Six of the eight main.tex refutations are now kernel-checked in Lean.
- **New data:** exact witnesses for `port_theorem1_a` and `port_optimalLinear_exists_a`, whose
  comments say "numerical only, no exact certificate yet"; an exact witness for the `cor_two`
  tie case; and independent confirmation of 31 of the 33 expected-false ports (own witnesses,
  main.tex and DRT examples recomputed, or random instances).
- **S findings:** 9 optional suggestions, none blocking.

Scope covered: all 60+ definitions (lines 336–768), all 92 main.tex and contrast claims (lines
781–2185), all 61 ports (lines 2218–3041), and the module docstring. I did not read `PORTING.md`,
the other auditors' directories, or `c1a/`, `c1b/`, `porting/`.

## How I checked

- **Reading.** `main.tex` and `proposal.tex` in full; the Stage B `Definition.lean` and
  `Showcase.lean`; the atlas-lean hidden-action files; the audited file twice, the second time
  looking for degenerate cases (zero-reward action, single action, `x ≡ 0`, ties, `λ = 0` junk).
- **Lean** (`lake env lean`, scratch files only, one process at a time, no project file edited):
  - `audit/E/Scratch2.lean`: six refutations, each `¬ claim`, axioms `propext`,
    `Classical.choice`, `Quot.sound` only (no `sorryAx`).
  - `audit/E/Scratch3.lean`: the `λ = 0` reductions the docstrings promise, all proved:
    `curvedWage M α 0 = linearWage M α`, `expTransfer M 0 = expReward M`, `CURat M 0 = ALG M`,
    `curvedImpl M 0 = linImpl M`, `Ncurved M 0 = N M`, `minShareCurved M 0 = minShare M`,
    `indiffShareCurved M 0 = indiffShare M`, `IsCurvedImplEnum M 0 e ↔ IsLinImplEnum M e`,
    `chainShareCurved M 0 e = chainShare M e`, `affineCurvedWage … 0 = affineWage …`,
    `S.IsOptimalCurved 0 α ↔ S.IsOptimalLinear α`; also `curvedWage M α lam = linearWage
    (transformedModel M lam) α` by `rfl`, and `BestResponse (curvedWage M α lam) a` unfolds to
    `∀ b, α Φ_b − c_b ≤ α Φ_a − c_a`.
  - `audit/E/Scratch1.lean`: `#print` of the elaborated claims. `∑ lam ∈ Z, f lam + 2` in
    `prop_orders_c` parses as `(∑ …) + 2` (also proved by `rfl`); the `ℕ`/`ℝ` coercions in
    `thm_gaps`, `port_corollary6_a`, `port_corollary7_a` are as intended.
  - A script confirmed the format: 153 claims, each with `theorem X_verdict : X := by sorry`, no
    `axiom`, 153 `sorry`. The docstring counts (91 + 1 + 61) match.
- **Numerics** (numpy only; scripts in `audit/E/`): all numbers of Examples 20, 35, 36, 37 and of
  the ports of DRT Examples 1 and 2; random `IsSetting`, TP₂ and TP₃ instances (400–600 per test,
  20,000 for the zero-count bound); the witnesses below.

One caveat on the numerics: my first TP₃ run flagged six "Λ is not a down-set" cases. They were
artifacts of an absolute tie tolerance in my toolkit at `|λ| ≈ 8`; after I made the comparison
scale-free they disappeared. Two remaining "ratio not monotone" flags are instances where
`r_{kil}` is exactly constant (`m = 2`, or two rows sharing a two-point support), which
`Monotone` allows. `thm_tp3` has no counterexample that I can find.

## Class E findings

None.

## Class F findings: main.tex claims

All eight are mathematical defects of main.tex's own statement inside main.tex's own setting
(`x ≥ 0`, `c ≥ 0`, `c_1 = 0`; it never assumes `x_max > 0` or `R_a > 0`). None exploits a Lean
junk value. The statements should stay as they are; the verdicts become `¬ claim`.

| # | Claim (line) | Severity | Counterexample | Checked |
|---|---|---|---|---|
| F1 | `prop_limits_b` (961) | minor | `O = Fin 1`, `x ≡ 0`, `β = 1`: the function is `≡ 0`, the claimed limit is `β` | Lean |
| F2 | `prop_limits_not_closed` (986) | major | `O = Fin 2`, `x = (0, 1)`, `β = 1`: the top bonus `(0, β)` is `β·x`, a linear contract | Lean |
| F3 | `prop_extreme_top` (1209) | minor | one action, one outcome, reward 0, cost 0 (`IsSetting` holds): `Φ ≡ 0` is not `∼ 1/λ` | Lean |
| F4 | `prop_breaks_a` (1410) | minor | same instance: `R_a − αΦ_a ≡ 0` is not strictly decreasing | Lean |
| F5 | `cor_equal_means` (1751), spread conjuncts | minor | two actions, both reward 1 surely, costs `(0, 1)` (weak setting holds): `i` is a trivial spread of `k`, but `Φ_k < Φ_i` never holds | Lean |
| F6 | `rem_curved_vs_general` (1820), third conjunct | minor | `c_A = c_H = 1`: `t = (0, 1, 1)` is monotone and makes the middle action a best response, so `MonotonelyImplementable ↔ c_A < c_H` fails | Lean |
| F7 | `cor_local` (1893), `R_k = 0` part | major | see below | numerics, by hand |
| F8 | `cor_two` (1971), non-attainment conjunct | minor | see below | numerics, by hand |

Notes on individual findings.

- **F2.** Under the universal reading the claim fails for a whole family (any `x = (0, x_2)`),
  and main.tex Prop 5(a) itself contradicts it. The exact truth is: both limits fail to be curved
  iff `x` takes two distinct positive values. See S1.
- **F5.** The convex order is the standard definition of a mean-preserving spread and admits the
  trivial spread, so this is a boundary defect of main.tex, not an encoding artifact. The
  conjuncts are true for a non-trivial spread.
- **F6.** The refutation uses the best-response reading of "implementable by a monotone
  contract" (`MonotonelyImplementable`), the same agent-side reading the file uses for `Λ_a`.
  With ties broken for the principal the monotone side would also fail at `c_H = c_A` (the
  principal prefers the top action), and main.tex's sentence would be true. The file's reading is
  consistent with the settled decision, so I class it F, not E.
- **F7.** `x = (0, 1, 2)`; `k = δ_0` (cost 0), `k' = 0.8 δ_0 + 0.2 δ_2` (cost 0.3), `i = δ_1`
  (cost 0.5). `R = (0, 0.4, 1)`, welfare `(0, 0.1, 0.5)`, so A1–A3 hold. `ALG = 0.5` at
  `α = 0.5`, which implements `i`; `UniqueBindingConstraint M 0 i k` holds (`k'` gets `−0.1 < 0`)
  and `R_k = 0`. At `λ = log 3 ∈ Λ_i`: `Φ_i = 2/log 3`, `Φ_{k'} = 1.6/log 3`, so the constraint
  against `k'` needs `α ≥ 0.5 log 3`, and `P_i(log 3) = 1 ≠ 0.5 = c_i − c_k`. This is the file's
  own witness; I recomputed it. main.tex's "for every `λ`" is simply wrong; only the local
  statement is true (S2).
- **F8.** Exact witness: `x = (0, 1, 2)`, `F_0 = (1/2, 1/4, 1/4)`, `F_1 = (1/4, 1/4, 1/2)`,
  `c = (0, 1/4)`. `R = (3/4, 5/4)`, welfare `(3/4, 1)`, so `IsSetting` holds; the three `2 × 2`
  minors are `1/16, 3/16, 1/16`, so TP₂ holds; the likelihood ratio is not constant on the
  positive-reward outcomes (`1/8 ≠ 1/16`). The top-only contract `(0, 0, 1)` ties the agent
  (`1/4` each), the principal prefers action 1 (`3/4` against `1/2`), and its payoff `3/4` equals
  `OPT = max(R_0, R_1 − (1/4)/(1 − 1/2)) = 3/4`. So an optimal contract implements action 1, yet
  `α = 0` earns `R_0 = 3/4 = CUR`: the supremum is attained. This is a knife-edge tie; the claim
  is true when implementing action 2 is strictly optimal.

## Class F findings: ports

I agree with all 33 `EXPECTED FALSE` marks. `PORTING.md` was off limits, so the witnesses below
are mine, rebuilt from the statements; where the file's comment gives numbers, mine reproduce
them. None exploits an encoding artifact.

**New exact witnesses for the two "numerical only" claims.**

- **`port_theorem1_a` (2518)** and **`port_optimalLinear_exists_a` (2493).** Ambiguous setting
  `S`: `O = Fin 3`, `x = (0, 1, 2)`, two actions, `R = (1/2, 1)`, `c = (0, 1/10)`, `λ = log 4`
  (any `λ > log 3` works). `IsAmbiguous` holds (three distinct nonnegative rewards, a zero
  reward, A1–A3, compatible laws exist).
  - The linear contract `α = 1/5` ties the agent (`1/10` each) under every compatible `F`, the
    principal prefers action 1, and the payoff is `4/5`. So `worstCase = 4/5`.
  - Under `F^A`: `F_0 = (3/4, 0, 1/4)`, `F_1 = δ_1`, `Φ_0 = 15/(4 log 4) > Φ_1 = 3/log 4`, so
    action 1 is never a best response and every curved `(α, log 4)` earns `1/2 − αΦ_0 ≤ 1/2`.
    Hence `worstCase (curvedContract α (log 4)) ≤ 1/2 < 4/5` for every `α ≥ 0`: this refutes
    `port_theorem1_a`.
  - Under `F^A` the only optimal share is `α = 0`. Under `F^B`: `F_0 = (1/2, 1/2, 0)`,
    `F_1 = δ_1`, the share `α = log 4/15` earns `4/5 > 1/2`. No share is optimal under both:
    this refutes `port_optimalLinear_exists_a`.
  - Numerical confirmation: `audit/E/thm1a_check.py` (20,000 random compatible laws give the
    linear contract exactly `0.8`).

**Other witnesses.** `L = ln 2` below.

| Witness | Data | Refutes |
|---|---|---|
| `S_E` | `x = (0, 8, 16)`, `F_0 = (15/16, 0, 1/16)`, `F_1 = δ_8`, `c = (0, 1)`, `λ = L`. `R = (1, 8)`, `Φ·L = (4095.94, 255)`, so action 1 is never a best response: `N_λ = 1`, `CURat = 1`, `OPT = 7`; linear `1/7` earns `48/7` | `port_lemma5` (2580), `port_theorem2_a` (2592), `port_theorem2_welfare_a` (2612), `port_theorem4_a` (2686; `H = 16`, `K = 2`, `7 > 4`), and with `T = Φ(L)` (the compatible law is unique for `m = 3`) `port_lemma3_b` (2453), `port_theorem1_b` (2534) |
| `S'_E` | `x = (0, 12, 24)`, `F_0 = (11/12, 0, 1/12)`, `F_1 = δ_12`, `c = (1, 2)`, `C = 4`, `λ = L`: `CURat = 1`, `W_1 = 10 > 8 = 4·2·1` | `port_theorem5_a` (2739) |
| `W_E` | `x = (0, 1, 2)`, `F = [δ_1; (1/4, 0, 3/4); δ_2]`, `c = (0, 1/2, 9/10)`, `λ = L`, `α = 2L/5`: actions 0 and 1 give the agent `2/5` and the principal `3/5`; action 2 gives the agent `3/10` | `port_observation2` (2255) |
| `C4_E` | `x = (0, 1, 2)`, `c = (0, 3/5)`; `M`: `F = [δ_0; δ_1]`; `M'`: `F = [δ_0; (1/2, 0, 1/2)]`; `λ = L`, `α = L/2`: `M` implements action 0, `M'` action 1 | `port_corollary4_b` (2410) |
| `T_E` | `x = (0, 1, 1)` (tied top rewards), `F_0 = (1/2, 1/4, 1/4)`, `F_1 = (0, 1/4, 3/4)`, `c = (0, 1/5)`: min-pay `3/10`, curved infimum `2/5`; `OPT = 7/10`, `CUR = 3/5` | `port_lemma7_a` (2903), `port_proposition6_a` (2934), `port_proposition8_a` (2980) |
| main.tex Ex 36 | `OPT = 3/2` via `(0, 1/2, 0)`, which implements the costly action; `CUR = 4/3`, not attained; at `λ = −3` the best `α ∈ [0, 1]` earns `1 < 1.3328` | `port_proposition5_a` (2875), `port_proposition5_b` (2886), `port_linearShare_le_one_wlog_a` (2231), `port_linearShare_le_one_wlog_b` (2243) |
| main.tex Ex 35 | at `λ = 2`, `curvedImpl = {0, 2}`; the welfare maximizer is action 1 | `port_lemma5` (2580) again |
| DRT Ex 2 | every curved contract earns `< 5/3 = OPT = CUR` (`port_example2`, formula confirmed for six `λ`) | `port_optimalContract_exists_b` (2842), `port_proposition5_b`, `port_lemma7_b` (2920), `port_proposition6_b` (2946), `port_proposition7_b` (2967), `port_proposition8_b` (2993) |
| DRT Obs 3 example | at `λ = −L`: `curvedImpl = {0}`, and the share `α_{1,2} = 64L/7` implements action 2 | `port_observation3_example` (2271) |
| two outcomes | for `Model (Fin 2) (Fin 2)` an ordered setting has `CUR = OPT` (`port_proposition7_a`, argued below), so `0 < CUR ∧ (3/2) CUR ≤ OPT` is impossible | `port_theorem3_a` (2635) at `n = 2`, `ε = 1/2` |
| random `IsSetting` instances | 400 instances × 4 curvatures (`audit/E/port_rand.py`); violations found only at `λ ≠ 0` | `port_lemma1_a` (2296; 439 violations), `port_lemma2` (2329; 586), `port_corollary1` (2342; 586), `port_corollary2_a` (2358; 293), `port_observation6` (2550; 328), `port_lemma4` (2565; 157) |

The same random harness found **no** violation at `λ = 0` of any of these, which is DRT's own
theorem and a sanity check of the harness.

**Agreed without my own data** (I checked only that the file's comment is coherent with the
statement): `port_proposition3` (2862), `port_theorem7_a` (2661; needs `cor_two` at `n = 2`).

**Expected true: no counterexample found.** Random instances gave zero violations for
`port_exists_linImplEnum`, `port_lemma1_b`, `port_corollary2_b`, `port_corollary3`,
`port_observation5`, `port_optimalContract_exists_a`,
`port_exists_implements_of_limitedLiability`. I have a pencil proof for each of those and for
`port_observation1`, `port_observation3`, `port_corollary4_a`, `port_lemma3_a` (two-point laws on
`{0, x_max}` make every contract's payment affine in `R_a`), `port_proposition7_a` (with two
outcomes every useful contract is a constant plus a bonus on the high outcome, and curved
contracts approach the pure bonus as `λ → ∞`),
`port_theorem2_b`, `port_theorem2_welfare_b`, `port_theorem4_b`, `port_theorem5_b` (these four
from Stage B plus `ALG ≤ CUR`, `N ≤ NcurvedAny`), and `port_theorem6`, `thm_gaps_b` (Stage B
Thm 6 plus `CUR ≤ MON`). `port_example1` and `port_example2` match numerically (`sup U → 231/80`
never attained; the least curved payment for `a₃` is about `2.7056 > 112/55`).

**Not independently verified:** `port_theorem3_b` and `port_theorem7_b` (the scaling plus
upper-semicontinuity argument is sound in outline, but I did not check that DRT's Thm 7 instance
keeps `N_λ = n` under a small curvature); `port_corollary5_a/b`, `port_optimalLinear_exists_b`
(plausible, argued only). The four open or unclear claims (`port_corollary6_a/b`,
`port_corollary7_a/b`): no opinion.

## Class S findings (optional)

- **S1. `prop_limits_not_closed` (986).** Only the false universal reading is stated, so Prop 4's
  last sentence is recorded purely as a falsity. Consider adding the true companion: if `x` takes
  two distinct positive values, neither limit is a curved contract.
- **S2. `cor_local` (1893).** Likewise consider a companion for the `R_k = 0` part that is true:
  `P_i(λ) = c_i − c_k` for `λ` near `0` (the unique binding constraint persists locally).
- **S3. `cor_two` (1971).** "Implementing action 2 is optimal" is read as "some optimal contract
  implements action 2", which admits the tie in F8. A strict companion (`R_0 < OPT`) would be
  true.
- **S4. `prop_small_m_strict` (1028).** True, but its hypotheses do no work: the constant
  contract `1` is monotone and not curved whenever two rewards differ, so the claim also holds
  for `m = 2, 3`. main.tex's content (a two-dimensional family inside a larger cone) is not
  captured; the docstring's "Not included" list does say so.
- **S5. `prop_phi_c` (827).** The ODE clause quantifies `α ∈ ℝ`, not `α ≥ 0`. The declaration's
  docstring explains why; the module docstring's list of departures does not mention it.
- **S6. Remark 23, first sentence** ("… only through monotonicity failures or through the
  two-dimensionality of the family") is neither stated nor listed under "Not included →
  Informal remarks".
- **S7. `rem_readings_cara` (912).** The second conjunct is close to a restatement of
  `BestResponse` (it is `port_observation1` in another form). Harmless.
- **S8. `port_theorem1_a` (2518).** The `∃`-form is a recorded departure and is the right call.
  DRT's implication form could be stated beside it for completeness; it would be vacuously true
  on my witness, which is the point the docstring already makes.
- **S9. Comment at 2263** (`port_observation3_example`): "action 2 needs `α ≥ 128 ln 2/31`" is
  the indifference share with action 0. The actual least share is `α_{1,2} = 64 ln 2/7 ≈ 6.34`.
  The conclusion (`> 1`, so `curvedImpl = {0}`) is unaffected.

## Definitions: what I checked

No definition is wrong. The points I probed hardest:

- **`curvedTransform` (336), `curvedWage` (341), `expTransfer` (355).** Verbatim main.tex;
  `λ = 0` branch exact; `Φ_a ≥ 0` under nonnegative rewards, and `Φ_a ≡ 0` iff `R_a = 0`.
- **`curvatureSet` (450).** Matches main.tex's own definition word for word (some `α ≥ 0` with
  `U_A(i) ≥ U_A(i')` for all `i'`). Under A3 a zero-cost action is always in every `Λ`, so
  `bestCurvedValue` never takes a supremum over the empty set.
- **`curvatureThreshold` (460).** `⊥` iff `Λ_a = ∅`, `⊤` iff unbounded above;
  `{lam | ↑lam ≤ λ̄}` is `∅`, `Iic r` or `univ` as intended.
- **`minCurvedPayment` (471), `curvedUtility` (475).** A genuine infimum, equal to
  `α_min · Φ_a` since `Φ_a ≥ 0`. Junk `0` only for `λ ∉ Λ_a`; every claim that uses `P_a` or
  `U_a` is restricted to `Λ_a`, or to an action whose `Λ` is `ℝ`, or to a neighbourhood where
  membership is implied. I checked each use.
- **`CURat` (494), `CUR` (498).** Suprema of a nonempty set bounded above by the welfare.
  `eq_payment_value` (`CURat = U*`) holds by argument and on 400 random instances.
- **`UniqueBindingConstraint` (512).** Implies `λ₀ ∈ Λ_i`, that `α₀` is the least implementing
  share, and that the property persists near `λ₀`. It is what Prop 24 needs.
- **`OnLowerHullIncreasing` (523).** Equivalent, by Farkas, to "no mixture has `Φ ≥ Φ_a` and
  cost `< c_a`", hence to `λ ∈ Λ_a`.
- **`IsTP2`, `IsTP3`, `MinorsNonneg` (552–561).** Ordered minors via `Fin p ↪o`, in the direction
  "higher action, more weight on higher outcomes". With `StrictMono M.reward` and injective laws
  this gives `Φ_1 < ⋯ < Φ_n`; with A1 it forces costs increasing in the index, so `thm_mlrp`
  needs no separate cost hypothesis.
- **`IsMeanPreservingSpread` (590), `signChanges` (598), `survival` (364).** Standard. `S_a ≡ 1`
  on `s < 0`, so no spurious sign changes there.
- **`detPayment` (637), `minPosReward` (435), the empty `⨆`s** in `eq_payment`, `thm_det_d`,
  `cor_candidates`. The junk `0` never changes the outer `max`, because the other branch is
  `≥ R_0 ≥ 0` or the `∨ 0` absorbs it.
- **Divisions.** Every `ρ`, `η`, `indiffShareCurved`, `x/φ(x)` and `log` in a claim is guarded
  by a hypothesis, or its denominator is positive by the setting. `chainShareCurved` at `i = 0`
  with `Φ = 0` gives `0/0 = 0`, which is the correct least share.
- **Port objects (685–768).** Keep the cap `α ∈ [0, 1]`, use `Implements`, and reduce to the DRT
  objects at `λ = 0` (Lean-checked). `OnUpperEnvelope` is reused with slopes `Φ(λ)`.
- **Instance predicates (646–671).** Data match main.tex Examples 20, 35, 36, 37 and Remark 23.
- **Settings.** `IsSetting`, `IsWeakSetting`, `IsDetSetting`, `IsTP2Setting`, `IsTP3Setting` are
  all satisfiable (Example 35 satisfies the last three), so no claim is vacuous. The five
  weak-setting claims are exactly the five listed.

## Statements: what I checked

- **Quantifiers and strictness.** `Monotone`/`StrictMono` choices follow main.tex's wording
  everywhere. `thm_tp3` correctly asks only `Monotone` of `r_{kil}` (it can be constant).
  `cor_two`'s strictness hypothesis (likelihood ratio not constant on positive-reward outcomes)
  is exactly the condition for `ρ_{12}` to be strictly decreasing.
- **`prop_orders_c` (1191).** True: `Φ_i − Φ_k` is `1/λ` times an exponential sum with
  coefficient sum `0`, so it has at most `m − 2` zeros with multiplicity, and at most the sign
  changes of `S_i − S_k` (variation diminishing). 20,000 random pairs, `m ≤ 6`: the sign-change
  count never exceeded either bound. Multiplicities were not tested numerically.
- **`thm_finite` (1568).** True, including isolated points: `Z` zeros give at most `Z + 1`
  components. Random instances: at most 3 components against a bound of 10.
- **Thm 17 (`thm_det…`, 1581–1659), Cor 27 (`cor_candidates`, 1932), `thm_mlrp` (1915),
  `prop_elasticity` (1858).** Derived by hand; the elasticity formulas and `η(0) = μ₂/(2R)` also
  match finite differences on 300 instances.
- **Thm 31 (`thm_gaps…`, 2018–2055).** The existential parts are true by explicit two-action
  constructions (a gamble against a safe action, scaled).
- **Examples (2067–2185).** Every number recomputed: `13/8`, `57/40`, `3/2`, `(log 4/40, log 4)`,
  `(3/40, 3/8, 63/40)`, `4/3`, the three shares `0.601, 2.007, 6.667`, the thresholds
  `1/(10(e − 1))` and `3/(4(e − 1)(2e − 3))`, uniqueness of the optimal contract `(0, 1/2, 0)`,
  `MON = 4/3` (attained by `(0, 2/3, 2/3)`).
- **Coverage.** Every numbered environment of main.tex is stated or listed as excluded, except
  the sentence in S6.

## Ports: the two roles of R

I checked every port against its Stage B statement. The agent's slope becomes `Φ(λ)` in
payments, envelope slopes, indifference shares, enumeration sort keys and `c/Φ` in
`chainShareCurved`. The principal's revenue stays `R` in `R_a − αΦ_a`, welfare, A1–A4,
`IsAmbiguous`, and the bucket hypotheses. The flagged departures (ported slope hypotheses in
Obs 3 and Obs 6, `Monotone M.reward` in Prop 3, the `Φ`-preserving bijection in Cor 4(a), the
`∃`-form of Thm 1(A)) are each necessary and documented. The nine non-ported rows have no curved
content. No finding.

## Files

All under `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/`:

- `Scratch2.lean`: Lean refutations `AuditE.not_prop_limits_b`, `not_prop_limits_not_closed`,
  `not_prop_breaks_a`, `not_prop_extreme_top`, `not_rem_curved_vs_general`,
  `not_cor_equal_means` (reusable as verdict proofs).
- `Scratch3.lean`: `λ = 0` reductions. `Scratch1.lean`: `#print` checks.
- `cc.py` (toolkit), `ex_checks.py`, `port_checks.py`, `rand_tests.py`, `tp_tests.py`,
  `zeros_tests.py`, `finite_tests.py`, `analytic_checks.py`, `port_rand.py`,
  `witness_checks.py`, `thm1a_check.py`.
