# Auditor B (main.tex fidelity), round 1

Scope: the 91 main.tex claims of `CurvedContracts/Showcase.lean` (lines 781–2187, including
`prop_carry_d`) plus `contrast_breaks_c`. All line numbers refer to that file.

I read all of main.tex and proposal.tex, and the definitions the claims use (lines 333–770). I also
read atlas-lean's `BestResponse`, `Selected`, `Participates`, `IsMinPay` and `linearWage`, and
DRT-Lean's `IsSetting`, `payoff`, `ALG`, `MON` and `MonotonelyImplementable`.

Work directory: `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/B/`
- `Refute1.lean`: six Lean refutations. It compiles with no `sorry`; `#print axioms` shows only
  `propext`, `Classical.choice` and `Quot.sound`.
- `examples.py`: recomputes every number in Examples 20 and 35–37.
- `counterex.py`: the Cor 25 and Cor 28 counterexamples.
- `random_checks.py`: Prop 9(c) on 3000 random pairs and Thm 16 on 400 instances, no violations.
- `tp3_exact.py`: Thm 18 on 1397 exact-rational TP₃ instances, no violations.
- `tp_checks.py`: Thm 26 on 600 TP₂ instances, no violations.
- `elasticity.py`: Prop 24 on 2792 cases, maximum relative error 4e-5.
- `cand.py`: Cor 27.
- `carry.py`: Prop 13(b), Prop 13(e) and `eq_payment_value` on 1499 instances, no violations.

## Summary

| class | count | claims |
|---|---|---|
| **F** (false as faithfully stated) | 7 | `prop_limits_b`, `prop_limits_not_closed`, `prop_extreme_top`, `prop_breaks_a`, `rem_curved_vs_general`, `cor_local`, `cor_two` |
| **E-stmt** | 1 (minor, borderline) | `cor_equal_means`: the mean-preserving-spread conjuncts |
| **S** | 9 | listed at the end |
| true and faithful | the other 84 | |

All 8 `-- SUSPECT:` comments are confirmed with exact data. Six are also refuted in Lean. No
unflagged false claim was found. Every example number was recomputed and matches the Lean
statements.

---

## F findings (counterexamples; keep the statements)

### F1. `prop_limits_b` (line 961). Severity: minor (degenerate case)
- **Counterexample.** `O = Unit`, `x = 0`, `β = 1`. Then `x_max = 0`, so `t_j(λ) = λ·φ_λ(0) = 0`
  for every `λ`. The claimed limit is `β·1[x_j = x_max] = 1`.
- **Lean:** `AuditB.not_prop_limits_b`.
- **Nature.** The counterexample defeats the mathematical claim: an all-zero reward vector is
  allowed by main.tex's setting and by `IsSetting`, with one action. main.tex's proof divides out
  `e^{−λ x_max} → 0`, which needs `x_max > 0`. The claim is true whenever `x_max > 0`.

### F2. `prop_limits_not_closed` (line 986). Severity: major (a genuine overgeneralization)
- **Counterexample.** `O = Unit`, `x = 1`, `β = 1`: the top bonus `t = (1)` is `1·φ_0(1)`, a linear
  and hence curved contract.
- **Lean:** `AuditB.not_prop_limits_not_closed`.
- The same happens for `x = (0, x₂)`, the case of main.tex's own Prop 5(a), and for any `x` with at
  most one distinct positive value.
- **Exact truth condition.** The literal ∀-claim holds for `x` iff `x` has at least two distinct
  positive values:
  - with `0 < a < b` among the rewards, the top bonus would need `α = 0`, and the any-success bonus
    would need `φ_λ(a) = φ_λ(b)`, so neither is curved;
  - with one positive value `v`, both limits are `(β/φ_λ(v))·φ_λ(x)`, which is curved;
  - with all rewards `0`, the any-success bonus is the zero contract, which is curved.
- See also S1 on the added `β > 0`.

### F3. `prop_extreme_top` (line 1209). Severity: minor (degenerate case)
- **Counterexample.** One action with one outcome, reward `0` and cost `0`; it satisfies
  `IsSetting`. Then `Φ ≡ 0`, `x̄ = 0` and `p̄ = 1`, so the right-hand side is `1/λ`, and
  `0 ∼ 1/λ` fails.
- **Lean:** `AuditB.not_prop_extreme_top`.
- **Nature.** Mathematical: a reward-0 action is allowed. The claim is true when `x̄_a > 0`.

### F4. `prop_breaks_a` (line 1410). Severity: minor (degenerate case)
- **Counterexample.** The same unit model, with `α = 1`: `U_P ≡ 0`, which is not strictly
  decreasing.
- A non-trivial instance also works: `x = (0,1)`, action 0 = `δ_0` with cost `0`, action 1 = `δ_1`
  with cost `0.5` (A1–A3 hold), and `a` = action 0.
- **Lean:** `AuditB.not_prop_breaks_a`.
- **Nature.** Mathematical. The claim is true when `R_a > 0`.

### F5. `rem_curved_vs_general` (line 1820). Severity: minor (boundary case)
- **Counterexample.** `c_A = c_H = 1`. The monotone limited-liability contract `t = (0, 1, 1)` gives
  all three actions agent utility `0`, so `MonotonelyImplementable M 1` holds while `c_A < c_H`
  fails. Curved implementation is impossible here: it would need `α(φ(2) − φ(1)) ≤ 0` together with
  `α ≥ c_A/φ(1) > 0`. So the claimed equivalence fails at the boundary.
- **Lean:** `AuditB.not_rem_curved_vs_general`.
- **Reading check.**
  - The writer reads "implementable by a monotone contract" agent-side (best response, no
    tie-break). That is the definition in main.tex §1 and in the proposal, so the reading is the
    most faithful one.
  - Under a tie-break reading the remark would be true: action 2 is weakly preferred by the agent
    whenever action 1 is, and selecting action 1 would need `t₃ − t₂ ≥ 1 > 0`.
- The other three conjuncts are true. In particular `Λ = (−∞, log(c_H/c_A − 1)]` holds, because the
  constraint reduces to `e^λ ≤ c_H/c_A − 1`.

### F6. `cor_local` (line 1893), the `R_k = 0` conjunct. Severity: major (a substantive main.tex error)

Data:

| action | law | cost | `R` |
|---|---|---|---|
| `k` | `δ_0` | 0 | 0 |
| `k'` | `0.8·δ_0 + 0.2·δ_2` | 0.3 | 0.4 |
| `i` | `δ_1` | 0.5 | 1 |

Rewards are `x = (0, 1, 2)`. The setting satisfies A1–A3, with welfare `(0, 0.1, 0.5)`.

The hypotheses hold:
- The optimal linear contract is `α = 1/2`. It implements `i` (tie with `k`, broken for `i`), and
  `ALG = 1/2`.
- At `α₀ = 1/2`, action `k'` has agent utility `−0.1 < 0`, so the constraint against `k` is the
  unique binding one.
- `R_k = 0`.

The conclusion fails:
- For `λ ∈ (log 2, log 4)`, action `i` is in `Λ_i` (it has the largest `Φ`).
- There `P_i(λ) = max(0.5, 0.2/(1 − 0.2(e^λ + 1))) > 0.5`.
- Exactly: at `λ = log 3`, the constraint against `k'` gives `α ≥ (1/2)·log 3`, and
  `P_i = (1/2)·log 3 · 2/log 3 = 1 ≠ c_i − c_k = 1/2`.
- Numerical check in `counterex.py`.

No Lean refutation: it would require computing `ALG` as an `sSup`. The other conjuncts are true;
`R_k > 0` follows from Prop 24, which was checked numerically.

### F7. `cor_two` (line 1971), the non-attainment conjunct. Severity: minor (a tie)

Data:
- `x = (0, 1, 2)`, `F_1 = (1/2, 3/10, 1/5)`, `F_2 = (1/5, 3/10, 1/2)`, `c = (0, 9/25)`.
- TP₂ holds: the minors are `0.09`, `0.21` and `0.09`.
- The likelihood ratio on the positive-reward outcomes is `(1, 2/5)`, so it is not constant.
- `F_{2m} = 1/2 > 0`.
- A1–A3 hold: `R = (7/10, 13/10)` and welfare `(0.7, 0.94)`.

The conclusion fails:
- The minimum payment for action 2 is `(9/25)/(1 − 2/5) = 3/5`, so
  `R_2 − 3/5 = 7/10 = R_1 = OPT`.
- The min-pay contract `(0, 0, 6/5)` is optimal and implements action 2. Both actions give the agent
  utility `6/25`; the principal's profits are `0.46` for action 1 and `0.7` for action 2.
- Yet the curved contract `α = 0` has payoff `7/10 = CUR`, so a curved contract attains `CUR`.

No Lean refutation: it would require computing `OPT` and `CUR`. The other conjuncts are true:
`Λ_2 = ℝ` holds because A1 forces the two laws to differ.

Alternative reading: "implementing action 2 is uniquely optimal" makes the conjunct true. The
literal reading includes ties, so the writer's encoding is faithful.

---

## E finding

### E1. `cor_equal_means` (line 1751), the last two conjuncts. Class E-stmt. Severity: minor (borderline; F under the alternative reading)

**Problem.**
- `IsMeanPreservingSpread` (line 590) is the reflexive convex order, so it includes the **trivial
  spread** (identical laws).
- The two conjuncts claim *strict* `Φ_k < Φ_i` for all `λ > 0` (respectively all `λ < 0`). For a
  trivial spread, `Φ_i ≡ Φ_k`.
- The trivial spread is the **only** source of falsity. For a non-trivial spread, `φ_λ` is strictly
  convex (respectively concave), so the inequality is strict.

**Counterexample (also refuted in Lean).**
- `Model (Fin 2) Unit` with reward `0`, identical laws, and costs `(0, 1)`. `IsWeakSetting` holds.
- **Lean:** `AuditB.not_cor_equal_means`.

**Why I classify it E rather than F.**
- "Mean-preserving spread" means a genuine spreading: Rothschild–Stiglitz's transformation,
  "spreading out" mass.
- main.tex's own context presupposes non-triviality. The sentence chains "holds for small `λ>0` if
  `i` has the larger variance … for all `λ > 0` if `i` is a mean-preserving spread of `k`", and the
  following parenthesis treats "variances also equal" as a separate case. A trivial spread has equal
  variance.
- So the falsity comes from the encoding of the term, not from main.tex's mathematics.
- `prop_orders_b` uses the same predicate, but there the conclusions are weak inequalities, so the
  trivial case is harmless.

**Fix.**
- Add `RewardLawsDiffer M i k` to the antecedent of the `IsMeanPreservingSpread M i k` conjunct, and
  `RewardLawsDiffer M k i` to the other.
- Record this as the reading "non-trivial spread", next to the existing MPS encoding bullet.
- Remove the SUSPECT comment.
- If the orchestrator prefers the convex-order reading as written, reclassify as **F**; the Lean
  refutation is ready.

---

## Interpretive readings: judgement

| reading (claim) | verdict |
|---|---|
| plain "increasing/decreasing" = non-strict (module convention) | **Acceptable, but not clearly the most faithful.** See S2. |
| "the optimal α is one of the breakpoints" = *some* least share attains `CURat` (`prop_carry_e`) | **Faithful.** The "every optimal α" reading is false when an `R=0` action is optimal on an interval. |
| "best curvature is (exactly) the threshold" = `U_i(λ) ≤ U_i(λ̄_i)` on `Λ_i`, with `λ̄_i ∈ Λ_i` (`thm_det_d`, `cor_candidates`) | **Faithful.** A uniqueness reading fails when `y_1 = 0`: there `P_i ≡ c_i` on a range below `λ̄_i`. |
| multiplicity via `analyticOrderAt` in `ℕ∞` (`prop_orders_c`, `cor_equal_means_empty`) | **Good.** Reading the refinement with multiplicity is right too: the variation-diminishing property of the ETP kernel `e^{λs}` counts multiplicities. |
| "chosen" = best response, closed intervals (`prop_carry_b`); every best response at `α < α'` (`prop_carry_c`) | **Faithful**, and true. |
| ODE solutions with `α ∈ ℝ` (`prop_phi_c`) | **Acceptable.** The solution set of a linear ODE is the natural reading; with `α ≥ 0` the claim fails trivially (`−φ_λ`). Not in the module departures list (S3). |
| Remark 3(iii) "optimal curvatures scale" = `CURat M λ = CUR M ↔ CURat G_k (λ/k) = CUR G_k` | **Faithful**, and true. |
| Prop 10 "α needed … blows up" restricted to constraints against cheaper `k` (`prop_extreme_positive`) | **Needed and faithful.** If `c_k ≥ c_i`, then `α = 0` may satisfy the constraint. |
| Thm 17(c) monotonicity and limits stated for the formula on ℝ; strictness when a maximizing `k` has `y_k > 0` at every `λ` | **Faithful.** It implies main.tex's statement on `Λ_i`, and `λ → +∞` only makes sense for the formula when `i` is interior. |
| Cor 25 "`P_i = c_i − c_k` for every λ" read on `Λ_i` | **Faithful** (`P_i` is junk off `Λ_i`), and still false (F6). |
| Remark 23 "implementable by a monotone contract" = `MonotonelyImplementable` (best response) | **Faithful.** It is main.tex §1's agent-side notion (F5). |
| Cor 28 "implementing action 2 is optimal" = some optimal contract implements action 2 | **Faithful**, literal (F7). |
| Prop 14(b) "α ∈ [0,1] w.l.o.g." as `CURat = sup over [0,1]`; "can have α > 1" as an existence claim with a strict gain | **Faithful**, and true (Ex 36 at `λ = −3`: `α ≈ 2.0066`, `U_A ≈ 1.3328 > 1`). |
| Ex 35 "U* falls to ≈ 1.425" as the right limit `57/40`, plus `StrictMonoOn` on `(log 4, ∞)` and `→ 3/2` | **Faithful**, exact. |
| Ex 36 "limit contract is the any-success bonus `β = 2/3`" via wages at `minCurvedShare` | **Faithful**, true. |
| Ex 37 intervals via `Implements` (ties broken for the principal) | **Faithful.** main.tex's closed interval for A matches the tie-breaks at `α₁` and `α₂`. |

## Junk-value hypotheses: check

| claim | hypothesis | needed? | meaning changed? |
|---|---|---|---|
| `prop_expost`, `prop_expost_convex` | `∃ j, 0 < x j` | yes (`x⁺_min` and `0/0`; with all-zero rewards the convex part is false) | no; main.tex presupposes it |
| `prop_breaks_b` | `0 < R_a` | yes (`R/Φ = 0/0`) | no |
| `prop_joint_c` | `RewardLawsDiffer` | **not** needed for truth: the excluded case is junk-true (`x/0 = 0`, `log 0 = 0`) | no; harmless |
| `cor_two` | `0 < F_{2m}` | yes (`0/0` would give a wrong limit) | no; main.tex divides by it |
| `prop_usc` | `0 ≤ L` | yes | no |
| `thm_gaps_a` | `0 < ALG` | yes (trivial satisfaction otherwise) | no |
| `thm_gaps_c` | `0 < K` | yes (`ALG/0 = 0` would be false by junk) | no |
| `rem_curved_vs_general` | `0 < c_A` | yes (`log(c_H/0 − 1)`) | no |
| `thm_gaps_b` | `0 < CUR`, inside the existential | yes | no; **unrecorded** in the module list (S3). True: DRT Thm 6's instance has `R = 1` at the zero-cost action. |
| `cor_local` | `∀ λ ∈ Λ_i` | yes (junk `P_i = 0` off `Λ_i`) | no; **unrecorded** in the module list (S3) |
| `prop_noise` | `λ ≠ 0` (lump sum) | yes (`/0`) | no; **unrecorded** in the module list (S3) |
| `prop_limits_not_closed` | `0 < β` | **not** junk: it removes a case where main.tex is false (S1) | slightly |

The settled decisions are implemented correctly:
- the setting is `IsSetting` (A1–A3);
- the five weak-setting exceptions use `IsWeakSetting` (A2, A3, nonnegative rewards): Cor 21 (both
  claims), Ex 20, Ex 37, Prop 14(c) (both claims) and Prop 9(b);
- the contrast claim is stated;
- `Λ` is agent-side (`BestResponse` at some `α ≥ 0`), while `CUR`/`CURat` use the tie-broken
  `payoff`;
- `P_a` is the infimum;
- main.tex's objects use `α ≥ 0` (no cap).

## Truth checks on the claims not listed above

- **Examples.** Every number was recomputed in `examples.py`:
  - Ex 35: `λ̄₂ = log 4`, `P₂ = 0.3(1+e^{−λ})`, `U₂(log 4) = 13/8`, right limit `57/40`,
    `α* = log4/40`, `t = (3/40, 3/8, 63/40)`, all agent utilities `3/40`, `OPT = 17/10`,
    `ALG = 7/5`, and the least shares `3/10` and `6/5`.
  - Ex 36: `ρ_GA = (1+e^{2λ})/4`, `U_A = 2 − 2/(3−e^{2λ})`, `Λ_A = (−∞, ½ log 3)`; the implementing
    `α` is `0.60103`, `2.00663` and `6.66667`, inside the stated tolerances; `MON = 4/3` via
    `(0, 2/3, 2/3)`; `OPT = 3/2` with the unique optimum `(0, 1/2, 0)`; `μ₂/R` is `2` and `4`.
  - Ex 37: `Φ(1/2) = (0, 3.43656, 5.11124)`, `α₁ = 0.058198`, `α₂ = 0.179139`; the
    selected-action intervals match.
  - Ex 20: both means are `1.3`; the factorization `0.1·φ_λ(1)(u−1)(u−2)` holds, and
    `Λ₂ = (−∞,0) ∪ (log 2, ∞)`.
- **Deferred claims** (both depend on Descartes' rule): `prop_orders_c` and `thm_finite` had no
  violation in the random tests. The `thm_finite` proof in main.tex is sound given the zero bound:
  `(n−1) + C(n−1,2) = C(n,2)` functions, each with at most `m−2` zeros, cut ℝ into cells that form at
  most `Z+1` runs.
- **Thm 18.** Checked on exact-rational TP₃ instances (`tp3_exact.py`). An apparent floating-point
  "violation" was a constant ratio on collinear rows, not a real one. The Cauchy–Binet proof was
  checked by hand, including the sign of the generalized Vandermonde minors in all three exponent
  orderings.
- **Verified by hand, confirmed numerically:** `prop_carry_b`, `prop_carry_e`,
  `eq_payment_value`, Prop 24 and Cor 27.
- **Verified analytically:** `prop_usc` (an upper-semicontinuity proof by compactness of `α` or
  divergence of the payment), `cor_never`, `prop_carry_d` (Farkas, with no hypotheses needed),
  `prop_noise`, `prop_breaks_e`, `rem_readings_units`, `thm_det*`, `tp_*`, `thm_gaps*` and
  `contrast_breaks_c` (from `prop_carry_c` and A1).

---

## S findings (optional)

- **S1. `prop_limits_not_closed` (line 986): the added `0 < β`.** main.tex says "for fixed
  `β ≥ 0`". The claim is false at `β = 0` too (both limits are then `0`, which is curved), so `0 < β`
  repairs a case, unlike the policy kept elsewhere (`R_a = 0` and `x̄ = 0` are not excluded). Either
  use `0 ≤ β` or list it in the module departures. The verdict stays F either way.
- **S2. The convention that plain "increasing/decreasing" is non-strict.**
  - main.tex writes "non-decreasing/non-increasing" whenever it means weak monotonicity: Prop 7(b),
    13(a), 13(c), Thm 17(c), 18, 26, Cor 28 and Remark 8. So plain "decreasing" plausibly means
    strict.
  - The strict versions are true for `prop_joint_c` (the curve `α_{ki}`), `ex_concave_curved`
    (`U_A`) and `ex_convex_curved` (`U_2` on `Λ_2`). The non-strict statements there lose content
    but are not false.
  - For `prop_carry_e` the strict reading would be **F** (an `R_a = 0` action has a constant `U_P`
    on its best-response interval).
  - Consider stating the strict versions where they hold, or add a sentence explaining why the
    non-strict reading was chosen despite main.tex's "non-" usage.
- **S3. The module docstring's list of junk-ruling hypotheses is incomplete.** Add:
  - Thm 31(b): `0 < CUR`;
  - Cor 25: `λ ∈ Λ_i`;
  - Prop 11: `λ ≠ 0`;
  - Prop 10 (last sentence): `c_k < c_i`;
  - §5.2: `b_j ≥ 0`;
  - Prop 2(c): `α ∈ ℝ`;
  - Prop 4: `β > 0`.

  Each one is explained in its own docstring.
- **S4. `prop_orders_c` (line 1191) under `IsSetting`.** A1 makes all expected rewards distinct,
  which excludes the equal-mean pairs. The paragraph after Prop 9 highlights exactly that case ("a
  linear contract cannot tell apart two actions with equal means…"). The claim is not vacuous under
  A1, only narrower. Consider `IsWeakSetting`, as for Prop 9(b), or no setting at all, like
  `tp_exponential_family`. This is a user decision.
- **S5. `prop_carry_a` (line 1309)** drops "piecewise linear". It is definitional (a maximum of
  finitely many lines). Fine.
- **S6. `cor_two` (line 1971).** If the orchestrator wants main.tex's evident intent, an extra claim
  under "action 2 uniquely optimal" would be true. Not required.
- **S7. Remark 32 (excluded as informal).** Its last sentence is a mathematical assertion: with
  `m ≤ 3` and a zero reward, curved contracts lose only to non-monotone contracts or contracts that
  pay at the zero outcome. The exclusion is settled; noted only.
- **S8. `prop_joint_c`'s `RewardLawsDiffer`** is not needed for truth; see the table above.
  Harmless.
- **S9. The SUSPECT comment on `prop_limits_not_closed`** could cite the exact truth condition
  ("`x` has two distinct positive rewards") to document the refutation.

---

## Verdict: **NOT SATISFIED**

E findings:
1. **E1 `cor_equal_means` (line 1751), E-stmt, minor, borderline.** The convex-order encoding of
   "mean-preserving spread" admits the trivial spread, which is the sole source of falsity of the
   two strict MPS conjuncts. Fix: add `RewardLawsDiffer` to those two antecedents and record the
   "non-trivial spread" reading. Alternatively, accept the convex-order reading and classify it as
   F; `AuditB.not_cor_equal_means` refutes it.

There are no other E findings. The 7 F findings are confirmed counterexamples to faithful
statements; keep the statements and settle them as refutations. Lean refutations are ready for
F1–F5. F6 and F7 are verified numerically with exact rational data.
