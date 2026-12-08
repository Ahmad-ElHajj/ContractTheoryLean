# Where DRT's text is wrong or imprecise

DRT is Dütting, Roughgarden and Talgam-Cohen, *Simple versus Optimal Contracts*, arXiv:1808.03713v3.

This file records the places where the formalization had to depart from the letter of the paper. Each entry gives the claim, why it fails, a concrete counterexample, and what `Showcase.lean` states instead. The findings come from two independent statement audits and from the blueprint writers, in December 2026. Items marked **(to recheck)** rest on an argument the auditors made but nobody has written out in full; verify them before citing.

Conventions: actions and outcomes are 1-indexed as in the paper. `x` denotes rewards, `F_i` the outcome distribution of action `i`, and `c` costs.

---

## 1. Lemma 1: strict inequalities fail when the envelope action does not change

**Claim (§3).** For `0 ≤ α < α' ≤ 1`, either `u(α) = ∅`, or `u(α) = a` and `u(α') = a'` with
1. `R_a < R_{a'}`,
2. `c_a < c_{a'}`,
3. `R_a − c_a ≤ R_{a'} − c_{a'}`.

**Problem.** Nothing prevents `a' = a`, and then (i) and (ii) read `R_a < R_a` and `c_a < c_a`.

**Counterexample.** Take one action, with `c = 0` and `R = 1`. Then `u(α) = u(α') = a` for all `α, α'`.

More generally, every action of `I_N` occupies the envelope on a whole interval, so the failure is generic.

**Lean.** `lemma1` concludes `a' = a ∨ (R_a < R_{a'} ∧ c_a < c_{a'} ∧ W_a ≤ W_{a'})`. This is what the proof in App. D.2 actually shows.

---

## 2. Theorem 5: the cost normalization contradicts A3

**Claim (§5.3).** If `c_a ∈ [1, C)` for *every* action, the loss is at most `4L = O(log C)`.

**Problem.** A3, a standing assumption, requires an action with `c = 0`, which lies outside `[1, C)`. Read literally, with A3, the theorem is vacuous.

The paper's own §3 analysis anticipates settings without A3: the proof of Corollary 3 handles `α_1 = c_1/R_1`.

**Lean.** `theorem5` assumes `IsCostRangeSetting` (A1, A2, nonnegative rewards, every cost in `[1, C)`) and drops A3. When no action is acceptable, the agent may refuse and the principal gets `0`.

### 2b. Theorem 5's proof breaks at the first bucket

**Claim (App. F.3, eq. (13) and the Type 1 step).** The proof uses `α_{h(k−1),h(k)} ≥ α_{l(k)}` (Claim 5 of Theorem 4's proof), with the convention `α_{h(0),h(1)} = 0`.

**Problem.** Without a zero-cost action, `α_{l(1)} = c_{l(1)} / R_{l(1)} > 0`, so `0 ≥ α_{l(1)}` is false.

**Counterexample (to the proof step, not to the theorem).** One action with `c = 1` and `R = 1.01`. Then `α_{l(1)} = 1/1.01 ≈ 0.99 > 0`.

**Status.** The *statement* survived 4,000 random instances without A3; the largest ratio seen was 0.33 of the bound.

**Repair.** For the first term of (13), use `c_{h(1)}/R_{h(1)}` (or `α_1`) instead of `0`. It equals what the welfare telescoping needs, and it is `≥ α_{l(1)}`. See `blueprint/Theorem5.md`. `chainShare` at `i = 0` is defined as `c_1/R_1` for this reason.

---

## 3. Corollary 7: the construction violates its own cost range

**Claim (§5.3, App. F.3).** For every `[1, C)` with `log(2C) ≥ 3` there is a setting with `n = log(2C)` actions, every cost in `[1, C)`, MLRP, and loss at least `n/2`.

**Problem.** The proof uses Theorem 3's construction with `ε = 1/2`. Its costs are `c_i = ½(2^i − i − 1)`, so `c_1 = 0` and `c_2 = 1/2`, both outside `[1, C)`.

**Repair.** Shift every cost up by `1`. The costs then lie in `[1, C)` (A3 now fails, consistent with Theorem 5). In this setting:
- `OPT = (n−1)/2` (full extraction of the top action);
- `ALG = 1`.

So the bound becomes `(n−1)/2` instead of `n/2`. That is still `Ω(log C)`, so DRT's summary claim (c) is unaffected.

**Open.** No shift or rescaling of DRT's construction reaches exactly `n/2` when `C = 2^{n−1}` (auditor's check). Whether *some* other construction achieves `n/2` is open.

**Lean.** `corollary7` concludes `((n−1)/2)·ALG ≤ OPT`, with A3 dropped.

---

## 4. Theorem 7: "at least `n`" is not what the proof shows

**Claim (App. F.2).** For every `n` there is a 3-outcome MLRP setting where the loss is *at least `n`*.

**Problem.** The proof builds a family of settings with `OPT/ALG → n` as `ε, δ → 0`, so it shows only "at least `n − ε` for every `ε > 0`". Moreover, Theorem 2 gives `OPT ≤ N·ALG ≤ n·ALG`.

The auditors argued that a ratio of exactly `n ≥ 2` with `ALG > 0` is impossible: equality throughout chain (5) forces `R_{i−1} = 0` for all `i`, and then `ALG = 0`. **(to recheck)**

**Lean.** `theorem7` concludes `(n − ε)·ALG ≤ OPT` for every `ε > 0` (plus `N = n`, as DRT remark). Theorem 3 is already stated this way in the paper.

---

## 5. §6: the debt-contract remark is false

**Claim (§6).** "It follows from Proposition 8 that there always exists a debt contract which achieves a `1/(n−1)`-approximation to the optimal contract's expected payoff."

**Problem.** DRT derive nothing for this, and it is false without extra assumptions. Debt contracts are monotone, so it suffices to exhibit a setting where every monotone contract loses more than the factor `n − 1`.

**Counterexample (`n = 2`, so the claim is that a debt contract is optimal; checked exactly).**

| | `x = 0` | `x = 1` | `x = 2` | cost | `R` | welfare |
|---|---|---|---|---|---|---|
| `a_1` | 1/2 | 0 | 1/2 | 0 | 1 | 1 |
| `a_2` | 0 | 1/2 | 1/2 | 1/4 | 3/2 | 5/4 |

A1–A3 hold, rewards are sorted, and every outcome is reachable.

- **OPT = 5/4.** Pay `1/2` at `x = 1` only. The agent gets utility `0` from both actions and breaks the tie for `a_2`, so the principal gets the full welfare.
- **MON = 1.** For a monotone `t_0 ≤ t_1 ≤ t_2`:
  - IC for `a_2` needs `(t_1 − t_0)/2 ≥ 1/4`, so `t_1 ≥ 1/2`.
  - Then `a_2`'s payment is `(t_1 + t_2)/2 ≥ t_1 ≥ 1/2`, so the principal gets at most `3/2 − 1/2 = 1`.
  - Implementing `a_1` gives at most its welfare, `1`.

**Note.** This setting violates MLRP: the ratio `F_2/F_1 = (0, ∞, 1)` is not monotone. The remark might hold under MLRP plus increasing welfare, the hypotheses of Proposition 8. That variant is unexplored.

**Lean.** Not stated. The exclusion and the counterexample are recorded in `Showcase.lean`'s module docstring.

---

## 6. Appendix C: the "w.l.o.g." reachability assumption is not without loss

**Claim (§2).** "We assume w.l.o.g. that every outcome has some action leading to it with positive probability."

**Problem.** For Lemma 7 and Propositions 6 and 8 this assumption is *necessary*: without it, the statements are false. Dropping unreachable outcomes is harmless for most results, but it changes which outcome is "the highest".

**Counterexample (machine-checked; a Lean refutation of all three unnormalized statements was written during the audit (scratch file, not kept in the repo)).**
- Setting: two actions, three outcomes, rewards `x = (0, 10, 20)`, action `i` surely yields outcome `i` (so outcome 3 is never reached), costs `(0, 1)`.
- All other hypotheses hold: A1–A3, sorted rewards, MLRP; `a_2` is implementable and satisfies CDFP; welfare `(0, 9)` increases with cost.
- `OPT = 9`: pay `1` at outcome 2.
- Any contract that pays only at the top outcome pays nobody, so it implements `a_1` and earns `0`.

**Lean.** Lemma 7 and Propositions 6–8 assume `IsOrderedSetting` (A1–A3, sorted rewards, every outcome reachable).

**Related proof gap.** DRT prove Proposition 6 by applying Lemma 7 to the sub-model `{a_k : c_k ≤ c_i}`. That sub-model can violate A2 and reachability, so Lemma 7 does not apply as stated. The blueprint uses a weaker auxiliary Lemma 7 instead (`exists_topOnly_lowerIC`, see `blueprint/Lemma7.md`).

---

## 7. Minor imprecisions (not errors)

- **Ambiguous settings (§2 vs §4).** §2 allows ties `x_j ≤ x_{j+1}`, but the proof of Lemma 3 assumes `0 = x_1 < ⋯ < x_m`. `IsAmbiguous` requires distinct rewards.
- **"n = log H" (Corollary 6) and "n = log(2C)" (Corollary 7).** These are not integers in general. The Lean statements read them as `⌈log₂ H⌉` (which matches the `⌈log H⌉` buckets, and is stronger) and `⌊log₂(2C)⌋`.
- **Example 1.** It is given numerically (`t ≈ (0, 0, 0.15, 3.93, 2.04, 0)`, payoff `2.95`). The exact unique optimum is `t = (0, 0, 8/55, 216/55, 112/55, 0)`, with payoff `2597/880`.
- **Proposition 5.** In the cross-multiplied form, "the outcome maximizing `F_{2,j}/F_{1,j}`" is also satisfied by an outcome where both probabilities are `0`. The statement is existential, so a proof just picks a genuine maximizer.

## Formalization pitfalls (Lean artifacts, not paper errors)

- **`Real.logb` of a negative number.** Mathlib's `Real.log x = log |x|`, so `C = −4` satisfied the original hypothesis `3 ≤ logb 2 (2C)` of `corollary7`, and the statement was false. Fixed by adding `1 < C`, which DRT's "range `[1, C)`" presupposes.
- **Junk values.** `sSup ∅ = 0` in `ℝ`. `payoff` relies on this for "the agent refuses"; the other `sSup`/`sInf` definitions are shown to be genuine suprema and infima in `Definition.lean` (`isLUB_*`, `isGLB_worstCase`).
