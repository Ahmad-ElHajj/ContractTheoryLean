# Auditor D, round 1: holistic audit of `CurvedContracts/Showcase.lean`

Sources read: `main.tex` (all), `proposal.tex` (via the brief's family), `CurvedContracts/Showcase.lean`
(all 3046 lines), Stage B `LinearContractTheory/Showcase.lean` and `Definition.lean`, the DRT text
(`drt.txt`, §3 and Lemma 2's proof, §4 Lemma 3's proof), atlas-lean `HiddenAction.lean`,
`ImplementableAction.lean`, `MinimumAgencyPayment.lean`. I did not read PORTING.md or other auditors'
files.

Work files (all in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/D/`):
- `Refute.lean`: six sorry-free Lean refutations (checked with `lake env lean`; axioms
  `propext, Classical.choice, Quot.sound` only): `not_prop_limits_b`, `not_prop_breaks_a`,
  `not_rem_curved_vs_general`, `not_prop_extreme_top`, `not_cor_equal_means`,
  `not_prop_limits_not_closed`.
- `cc.py` (numerical model: Φ, best responses, tie-broken implementation, `P_a(λ)`, `U*(λ)`), and
  `check1.py`…`check9.py` (counterexamples, worked examples, random tests).

## Verdict

**NOT SATISFIED**. One E finding: **E1** (`prop_small_m_strict`, minor). Everything else is F
(main.tex is false as stated; all F findings below have counterexamples) or S.

Definitions: I found no encoding error in any definition. Each one means what main.tex (or DRT,
for the port objects) means, and every junk value is either unreachable under the claim's
hypotheses or guarded and recorded. Details are in §4.

---

## 1. E findings

### E1. `prop_small_m_strict` (line 1028), with `monotoneContractSet` (line 426). E-stmt, minor

**Problem.** The comparison class is too large, so the claim is trivially true and its hypothesis does
no work. `monotoneContractSet x` contains every nonnegative, weakly reward-monotone contract. Any such
contract that is not strictly monotone (for example `t ≡ 1`), or that pays at a zero reward, is not
curved. So `curvedContractSet x ⊂ monotoneContractSet x` holds for **every** `m ≥ 2`, including the
cases main.tex contrasts it with (`m = 2`, and `m = 3` with `x_1 = 0`). Concretely, with
`x = (0, x_2)`, the contract `(1, 1)` is monotone but not curved. The hypothesis
`4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)` is therefore idle, and the claim does not express main.tex's
content.

main.tex's content is a dichotomy. Prop 5 is titled "Curved contracts are *everything* when m ≤ 3",
and (a)–(c) identify the curved family with `{t : t = 0 at zero reward, strictly increasing} ∪ {0}`.
The §9 summary says curved contracts "coincide with (strictly) monotone contracts when m≤3 with a
zero outcome". The last sentence ("for m≥4 (or m=3 with x_1>0) it is a strict subset of the monotone
contracts") only makes sense against that class.

**Fix.** Compare with the strictly monotone contracts that vanish at zero reward:

```lean
def strictMonotoneContractSet (x : O → ℝ) : Set (O → ℝ) :=
  {t | (∀ j, x j = 0 → t j = 0) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0}
-- prop_small_m_strict: … → curvedContractSet x ⊂ strictMonotoneContractSet x
```

With this class, Prop 5(a)–(c) are exactly the cases of equality, and the strict inclusion for
`m ≥ 4`, or `m = 3` with all rewards positive, is the dimension statement main.tex intends. The
claim stays true.

(Alternative, if the weak class is kept on purpose: record it as a departure, and add the equality
cases, so that the hypothesis is visibly needed.)

---

## 2. F findings (main.tex false as faithfully stated)

All eight were already marked `-- SUSPECT` in the file. I confirmed each one independently: six by a
Lean refutation, two numerically and by hand. Each counterexample defeats the **mathematical** claim;
none uses Lean junk values. Six of the eight are **degenerate-case** refutations, in which the
substantive content of the claim is true (see S1).

| # | Claim (line) | Counterexample | Checked |
|---|---|---|---|
| F1 | `prop_limits_b` (961) | One outcome, `x ≡ 0`, `β = 1`: `t ≡ 0`, but the claimed limit is `β = 1`. | **Lean** `not_prop_limits_b` |
| F2 | `prop_limits_not_closed` (986) | `x = (0, 1)`, `β = 1`: the top-outcome bonus `(0, 1)` is the curved contract `(α, λ) = (1, 0)`. False exactly when `x` has at most one distinct positive value. | **Lean** `not_prop_limits_not_closed` |
| F3 | `prop_extreme_top` (1209) | One action, one outcome with reward 0, cost 0 (satisfies `IsSetting`): `Φ ≡ 0`, `x̄ = 0`, `p̄ = 1`, and `0 ∼ 1/λ` fails. | **Lean** `not_prop_extreme_top` |
| F4 | `prop_breaks_a` (1410) | The same one-action model: `R − αΦ ≡ 0` is not `StrictAnti`. | **Lean** `not_prop_breaks_a` |
| F5 | `cor_equal_means` (1751) | Two actions with the same law (one outcome, reward 0) and costs `(0, 1)`. This is a weak setting. `i` is a trivial mean-preserving spread of `k` (the convex order holds with equality), but `Φ_k < Φ_i` fails for `λ > 0`. | **Lean** `not_cor_equal_means` |
| F6 | `rem_curved_vs_general` (1820) | `c_A = c_H = 1`: `t = (0, 1, 1)` is monotone and LL and makes the middle action a best response (all utilities are 0), but `c_A < c_H` fails. This is the only failing case (`c_H < c_A` is fine). | **Lean** `not_rem_curved_vs_general` |
| F7 | `cor_local` (1893), `R_k = 0` part | `x = (0,1,2)`; `k = δ_0` (`c = 0`), `k' = 0.8δ_0 + 0.2δ_2` (`c = 0.3`), `i = δ_1` (`c = 0.5`). A1–A3 hold. The optimal linear contract `α = 0.5` implements `i` (payoff `0.5 = ALG`), with `UniqueBindingConstraint M 0 i k` (`k'` has utility `−0.1 < 0`). But `log 3 ∈ Λ_i` has `P_i(log 3) = 1 ≠ 0.5 = c_i − c_k`. In general `P_i(λ) = max(0.5, 0.2/(1 − 0.2(e^λ+1)))` on `λ < log 4`, which exceeds 0.5 on `(log 2, log 4)`. | numerical (`check1.py`) and by hand |
| F8 | `cor_two` (1971), non-attainment conjunct | `x = (0,1,2)`, `F_1 = (0.5,0.3,0.2)`, `F_2 = (0.2,0.3,0.5)`, `c = (0, 0.36)`. TP₂ (minors 0.09, 0.21, 0.09); the likelihood ratio is not constant on positive rewards; IsSetting (`W = (0.7, 0.94)`). The min-pay contract `(0, 0, 1.2)` implements action 2 with payoff `0.7 = OPT`, so "an optimal contract implements action 2" holds. But `α = 0` implements action 1 with payoff `0.7 = CUR`, so the supremum is attained. | numerical (`check1.py`) and by hand |

F7 is not degenerate. Away from `λ = 0` another constraint really does bind. main.tex's "for every
λ" is false; the local version (`∀ᶠ λ in 𝓝 0`) is true. F8 holds only at a tie. All other parts of
`cor_two` (formula, monotonicity, limit, min-pay value, `CUR = OPT`, strict monotonicity) checked
out on 200 random two-action TP₂ instances (`check8.py`).

---

## 3. S findings (optional, but several matter)

**S1 (major): refutations that would discard true content.** F1–F6 and F8 are degenerate-edge
refutations, and F7 sits inside a conjunction. Once a verdict becomes `¬ X`, the true main content of
`X` has no formal counterpart. In particular:
- `cor_local`: the `R_k > 0` first-order test, which is the point of Cor 25;
- `cor_two`: `CUR = OPT`, monotonicity, the limit;
- `cor_equal_means`: the linear non-implementability, the satisfiability criterion, the `O(λ²)`
  expansion, and the variance criteria.

Recommend adding companion claims, each recorded as a departure, and keeping the frozen originals:
- `prop_limits_b`: add `∃ j, 0 < x j`.
- `prop_limits_not_closed`: add "two distinct positive rewards".
- `prop_extreme_top`, `prop_breaks_a`: add `0 < expReward M a`.
- `cor_equal_means`: split the two MPS conjuncts out, or add `RewardLawsDiffer M i k` to them.
- `rem_curved_vs_general`: add `cA ≠ cH` to the monotone-implementability conjunct.
- `cor_local`: split; the `R_k = 0` part becomes local (`∀ᶠ λ in 𝓝 0, P_i(λ) = c_i − c_k`), which is
  true.
- `cor_two`: split the attainment conjunct, and add a strict-optimality version
  (`R_1 < R_2 − c_2/(1 − F_{1m}/F_{2m})`), which is true.

**S2 (major, a dependency of the refutation plan).** The comments on `port_theorem3_a` (2635) and
`port_theorem7_a` (2661) say their refutations at `n = 2` "need `cor_two`", meaning its `CUR = OPT`
conjunct. But `cor_two` is itself going to be refuted (F8), so that conjunct will never be available
as a proved fact. A standalone lemma is needed. Its hypotheses must also bridge DRT's cost-ordered
`IsMLRPSetting` (where the zero-cost action may have index 1) to `cor_two`'s index-ordered `IsTP2`
with `M.cost 0 = 0`. Splitting `cor_two` (S1) solves this.

**S3 (medium, two roles of R): the envelope tie-break in `port_lemma1_a/b` and `port_lemma2`
(2296–2332; decision recorded at 2206).** DRT define `u(α)`'s tie-break "highest `R_a`", and in
Lemma 2's proof justify it as the principal's choice: "since this is the action that maximizes the
principal's expected payoff `(1 − α)R_a`" (drt.txt, D.2). Under linear contracts, highest slope,
highest revenue, highest principal payoff and highest welfare all coincide at a tie. Under curved
contracts they come apart. At an agent tie the principal prefers the action with the highest
**welfare** `R − c`. The port uses the slope `Φ`, so `port_lemma2` is false only because of that
choice. A port that respects DRT's stated rationale, with ties going to the principal's choice, is
true, and close to a definition. If decision 3 is not final, state that reading as a second reading,
as was done for Lemma 1 and Cor 2. If it is final, say in the docstring that DRT's tie-break carries
both roles, and that the slope reading is chosen on purpose.

**S4 (minor, a docstring mismatch).** Lines 159–162 say `optimalContract_exists` is ported "as a
supremum/infimum (`_a`) and as attained (`_b`)". In fact `port_optimalContract_exists_a` (2828) is a
**fixed-λ, attained** claim, and only `_b` is the sup-over-λ version. The brief repeats the same
phrasing. Fix the docstring, or add a sup reading.

**S5 (minor).** In the module docstring, the rationale for the weak setting ("A1 makes them vacuous
or false") does not apply to `prop_breaks_c_monotone` (1454). That claim is true and not vacuous
under A1; the weak setting only makes it more general. Similarly, the *welfare* half of `prop_breaks_c`
does hold under A1–A3. Example: `x = (0,1,2)`, `F_0 = δ_1` (`c = 0`), `F_1 = (0.4, 0, 0.6)`
(`c = 1`), `λ = 2`. Action 0 is implemented at `α = 0` and action 1 at `α = 0.5`, and welfare falls
from 1 to 0.2 (checked). Only the expected-reward half needs to drop A1 (the contrast claim). This
might be worth a docstring sentence. The same instance is also a short, IsSetting witness for
`port_lemma1_a` and `port_corollary2_a` (expected false).

**S6 (minor).** `prop_carry_a` (1309) omits "piecewise linear" from main.tex's description of `V_λ`.
It is immediate from the definition, but it is a stated property.

**S7 (minor).** Remark 32's last sentence is excluded as "informal". It is a checkable mathematical
claim: with `m ≤ 3` and a zero reward, only non-monotone contracts or contracts paying at the zero
outcome can beat curved ones. Consider stating it, or name it in "Not included" as a claim rather
than as commentary.

**S8 (minor).** `port_proposition3` (2862) has no `∀ j, 0 ≤ M.reward j`. With negative rewards,
curved contracts are not limited-liability, unlike DRT's monotone contracts. This is harmless, since
the refutation witness P3 is an `IsSetting` instance, but stating nonnegative rewards would make the
port closer to DRT's LL setting.

---

## 4. Definitions: audit of each (all OK)

| Definition | Verdict / notes |
|---|---|
| `curvedTransform`, `curvedWage`, `transformedModel` | Verbatim piecewise φ; `curvedWage M α 0 = linearWage M α` propositionally. OK. |
| `expTransfer`, `mgf`, `moment`, `variance` | OK (`0^0 = 1` gives `μ_0 = 1`). |
| `survival` | `Pr[x > s]` with strict `<`. OK. On `s < 0` it is 1, so `S_i − S_k = 0` there, which is harmless for `signChanges`. |
| `certaintyEquiv` | `mgf > 0`, so the log is not junk. OK. |
| `curvatureElasticity` | Junk only if `Φ_a(λ) = 0`, which happens iff `R_a = 0`; every use assumes `R > 0` (Prop 7(b)) or has `Φ_i > Φ_k`, `R_k > 0` (Prop 24). OK. |
| `topReward`/`bottomReward`/`topProb`/`bottomProb` | The support is nonempty and finite; `topProb` sums over all outcomes with that reward, which is correct when rewards repeat. OK. |
| `maxWelfare`, `maxReward`, `minPosReward` | `iSup`/`iInf` over finite nonempty index sets wherever they are used; `minPosReward`'s junk is guarded by `∃ j, 0 < x j`. OK. |
| `curvedContractSet`, `linearContractSet`, `IsRewardMonotone` | OK. |
| `monotoneContractSet` | Correct as "monotone LL contracts", but the wrong class for its one use (E1). |
| `curvatureSet`, `CurvedImplementable` | Exactly main.tex §1 (BR at some `α ≥ 0`). Participation is automatic under A3 with nonnegative rewards. OK. |
| `curvatureThreshold` | `sSup` in `EReal`: `⊥` iff empty, `⊤` iff unbounded above. OK. |
| `minCurvedShare`, `minCurvedPayment`, `curvedUtility` | The BR set in `α` is a closed interval, so the infimum is attained when nonempty. Junk `0` / `R_a` off `Λ_a`. I checked every use: each evaluates at `λ ∈ Λ_a` (`thm_det_c/d`, `cor_candidates`, `cor_two` where `Λ_2 = ℝ`, `ex_*`, and `prop_elasticity`, where `λ ∈ Λ_i` in a neighbourhood by persistence of the strict inequalities). OK. |
| `bestCurvedValue`, `CURat`, `CUR` | Bounded and nonempty under A3. `CURat = U*` (I agree that `eq_payment_value` is true: at an agent tie the principal picks the best `R − αΦ`). OK. |
| `transferRatio` | Denominator positive at every use (`Φ_i > Φ_k ≥ 0`; TP₂ with distinct rows forces `R_i > 0` for `i ≥ 1`). OK. |
| `agentValue`, `indiffShareCurved` | Every use of the share has `Φ` strictly ordered. OK. |
| `UniqueBindingConstraint` | Faithful: `α₀ = α_{k,i} > 0`, `i` is a BR at `α₀` tied with `k`, all other constraints are slack. That is exactly "one binding constraint", and it persists near `λ₀`, which gives differentiability. OK. |
| `OnLowerHullIncreasing` | Equivalent to "supported by a line of slope `α ≥ 0`", by separating the hull from the open quadrant `{p.1 ≥ Φ_a, p.2 < c_a}`; the vertical-normal case is handled by `Φ_a` being maximal. So `prop_carry_a`'s second equivalence is true. OK. |
| `IsWeakSetting`, `IsDeterministic`, `IsDetSetting` | OK (`y ≥ 0` follows from nonnegative rewards). |
| `lawMatrix`, `MinorsNonneg`, `IsTP2`, `IsTP3`, `IsTP2Setting`, `IsTP3Setting` | Order embeddings, so strictly increasing row and column indices. TP₃ includes TP₂. OK. |
| `RewardDominates`, `RewardLawsDiffer` | Survival-based, so it concerns the reward law, not the outcome law. OK. |
| `IsMeanPreservingSpread` | Convex order. This includes the trivial spread, which is the source of F5; that is a legitimate reading, so not E. |
| `signChanges` | Standard `S⁻`: zeros are skipped and strict alternation is required. OK. |
| `shiftedModel`, `scaledModel`, `prodLaw`, `noisyModel` | OK (identities hold for any real shift `s`). |
| `detPayment` | Junk `0` only for `i = 0`; `thm_det_c` assumes `0 < i`; denominators are positive. OK. |
| Example instances (20, 23, 35, 36, 37) | Data matches main.tex. OK. |
| `curvedImpl`, `Ncurved`, `minShareCurved`, `IsCurvedImplEnum`, `chainShareCurved`, `NcurvedAny`, `affineCurvedWage` | Cap `[0,1]` as decided, and reduce to DRT at `λ = 0`. Under A1 distinct implemented actions have distinct `Φ`, so the enumeration exists. `chainShareCurved 0 = 0` because `e 0` is the unique zero-cost action. OK. |
| `curvedContract`, `affineCurvedContract`, `CompatibleAt`, `worstCaseAt`, `IsAmbiguousAt`, `IsOptimalCurvedAt`, `IsOptimalCurved` | Mirror DRT; `worstCaseAt` is nonempty and bounded below under `IsAmbiguousAt`. OK. |

## 5. Statements: notes beyond the findings

- **Binders, quantifiers, strictness.** I checked every claim against main.tex: the order of
  `∀ C, ∀ᶠ l, ∀ α` in `prop_extreme_positive`, `∀ λ ∀ n ∀ ε ∃ M` in the fixed-λ ports, and the
  strict and non-strict readings. They follow main.tex and the file's stated convention.
- **Hidden vacuity.** None. I exhibited data satisfying each nontrivial hypothesis bundle:
  `UniqueBindingConstraint`, the hypotheses of `cor_local` and `cor_two` (F7 and F8 satisfy them),
  `IsTP3Setting` (Example 35), `IsAmbiguousAt`, the `StrictAnti` hypothesis of `thm_det_c`, and the
  weak-setting claims.
- **Trivially true claims.** Only `prop_small_m_strict` (E1). `rem_readings_cara`'s second part and
  the first part of `prop_carry_e` are near-tautologies, but main.tex's claims are too.
- **Deferred claims** (`prop_orders_c`, `thm_finite`). Both statements are correct as written,
  including the truncated `m − 2` for `m ≤ 2` and the multiplicity reading. I re-derived
  `thm_finite`'s bound: `(m−2)·C(n,2)` zeros give at most `Z + 1` components, since a union of
  pieces taken from the alternating sequence open cell, point, open cell, … has at most `Z + 1`
  components. On 400 random A1–A3 instances (grid), the component count never exceeded the bound.
- **Junk exploits.** None. Every `/`, `log`, `sSup`, `⨆` and `ℕ`-subtraction is guarded or
  unreachable (§4), and the recorded junk guards are as listed in the module docstring.

## 6. Ports: the two roles of R

I traced every `R` in every ported DRT statement:
- slope uses (payments `αR`, line slopes, `indiffShare`, enumeration keys, `c/R`, the "`R_a < R_{a'}`"
  hypotheses of Obs 3 and Obs 6, Lemma 1's `R_a < R_{a'}`) become `Φ`;
- revenue uses (`(1−α)R → R − αΦ` in Obs 1, Obs 6 and Lemma 4; welfare; A1–A4; buckets; compatibility
  in reading A) stay `R`.

All are consistent, with one exception: the envelope tie-break (S3). The two-reading choices
(Lemma 1 / Cor 2; DRT §4 A/B; Props 5–8 / Lemma 7 sup vs attained) are implemented as decided.

Truth spot-checks of ports:
- `port_example1`, expected true: `sup CUR ≈ 2.8875 = 231/80` (approached as `λ → ∞` via `a₄`).
  `min_λ P_3(λ) ≈ 2.7055 > 2.1`, so `a₃` never beats it. Numerical, `check2.py` (with an
  overflow-safe scaling).
- `port_example2`: `CURat = max(1, 5/3 − (4/3)/(e^{2λ}+e^λ))`, confirmed analytically and numerically.
- `port_corollary3` and `port_corollary2_b`: 0 mismatches on 300 random A1–A3 instances (`check6.py`).
- `port_lemma3_a`, reading A, expected true: true. The extreme-outcome laws `F'` of DRT's proof make
  `t` and the affine-curved contract `(t_1, (t_m−t_1)/φ_λ(x_m))` pay the same at every action
  (case `t_1 ≤ t_m`; DRT's Claim 1 covers `t_1 > t_m` with `α₁ = 0`).
- `port_linearShare_le_one_wlog_a`: the CC witness value is confirmed (`254/191` at
  `α = 24576 ln 2/12033 ≈ 1.4157`).
- `port_lemma1_a` and `port_corollary2_a`: confirmed false with the short witness of S5.

## 7. Other numerical confirmations of main.tex claims (no new F)

- Examples 20, 35, 36 and 37: every exact value, threshold, decimal bound and implemented-action
  pattern checked (`check5.py`, plus an exact Ex 37 check). This includes Ex 35's `57/40` right
  limit and uniqueness of the optimum, and Ex 36's closed-form `α` (`0.6010`, `2.0066`, `6.6667`).
- `thm_det`: Λ_i = `(−∞, min λ_kil]` held on 300 random deterministic instances, with 0 violations.
- `thm_tp3`: `r_kil` monotone and `Λ_i` a down-set on 300 random exponential-family instances, with
  0 violations.
- `thm_mlrp`: `ρ_ki` antitone and `P_i` antitone on `Λ_i` (including disconnected `Λ_i`) on 300
  random TP₂ instances, with 0 violations.
- `cor_equal_means_empty`: the witness exists. Take `x = (0,1,2,3)` and
  `F_i − F_k = 0.1·(1,−3,3,−1)`. Then `Φ_i − Φ_k = −0.1(e^λ−1)³/λ`, which has a zero of order
  exactly 2 at 0 and is negative elsewhere.

## Final verdict

**NOT SATISFIED.** E findings:
- **E1** `prop_small_m_strict` (line 1028; uses `monotoneContractSet`, line 426). E-stmt, minor. The
  comparison class makes the claim trivially true and its `m` hypothesis idle. Compare with the
  strictly monotone, zero-at-zero contracts `∪ {0}`.

F findings for the refutation list: F1–F8. Six of them (F1–F6) have sorry-free Lean refutations in
`/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/D/Refute.lean`.
