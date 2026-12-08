# Auditor D, round 2: audit of the round-1 → round-2 diff of `CurvedContracts/Showcase.lean`

**Scope:** everything in `round1_to_round2.diff`.

**Integrity check.** The given diff is exactly `diff Showcase.round1.lean CurvedContracts/Showcase.lean`, and
`Showcase.round2.lean` is byte-identical to the project file. `Showcase.round1.lean` is the file I audited in round 1:
3046 lines, with `prop_small_m_strict` at line 1028.

**Independence.** I did not read other auditors' reports, `PORTING.md`, or the `c1a/`, `c1b/`, `porting/`, `fix1/` or
`fix2/` directories.

**Work files** (in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/D/`):
- `Refute2.lean`: a new sorry-free Lean refutation, `not_prop_carry_e`, using only the axioms
  `propext, Classical.choice, Quot.sound`.
- `check10.py`: a numerical test of `rem_small_m_loss`.
- `mydiff.txt`: my own diff, used for the integrity check.

## Verdict

**NOT SATISFIED.** There is one E finding, **E2** (`prop_small_m_strict_b`, minor). It is a gap in the class I myself
proposed in round 1. Every companion and variant is true, except the two `_ge3` variants, which are labelled open and
which I could not settle either. `rem_small_m_loss` is true: I checked the sketch in full (§3).

---

## 1. E findings

### E2. `prop_small_m_strict_b` (line 1176). E-stmt, minor. This corrects my own round-1 fix

**Problem.** The comparison class is
`{t | (∀ j, x j = 0 → t j = 0) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0}`. It has no positivity condition. When `x` has a
zero reward, strict monotonicity forces `t > 0` at every positive reward. When **all rewards are positive**, nothing
does: the class then contains every strictly increasing contract, including ones with negative or zero entries. Two
consequences follow.

- **The branch main.tex names is trivial.** In the `m = 3 ∧ ∀ j, 0 < x j` branch, and in the case of `m ≥ 4` with all
  rewards positive, the strict inclusion holds for a trivial reason. For example, `x = (1, 2, 3)` and
  `t = (−1, 0, 1)`: `t` is in the class, but it is not curved, because curved contracts are nonnegative. So the
  dimension content is not tested in the `m = 3 ∧ x_1 > 0` case that main.tex singles out.
- **A docstring is false.** The docstrings of `prop_small_m_strict_b` and of the module (line ~170) say that
  "Prop 5(a)–(c) are exactly its cases of equality". That is false for Prop 5(b). With `x = (1, 2)`, the contract
  `(−1, 1)` (or `(0, 1)`) is in the class but not curved, while main.tex's 5(b) says that the curved family is
  `{0 < t_1 < t_2} ∪ {0}`.

**Fix.** Add positivity at the positive rewards to the class:

```lean
{t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0}
```

With this class:
- 5(a) gives `{t_1 = 0 < t_2} ∪ {0}`;
- 5(b) gives `{0 < t_1 < t_2} ∪ {0}`;
- 5(c) gives `{t_1 = 0 < t_2 < t_3} ∪ {0}`.

So Prop 5(a)–(c) are exactly the cases of equality, as the docstring claims. The claim stays true: the class has
dimension `m − (number of zero rewards)` and the curved family has dimension 2, so the inclusion is strict for
`m ≥ 4`, and for `m = 3` with all rewards positive.

(LL alone, `0 ≤ t j`, is not enough: with `x = (1, 2)`, the contract `(0, 1)` would remain in the class and is not
curved.)

---

## 2. Truth of every new or changed statement

### 2.1 Changed statements

| Claim (line) | Change | Verdict |
|---|---|---|
| `prop_carry_a` (1485) | adds piecewise linearity: `∃ B` finite, `V_λ` affine on every `[u,v] ⊆ [0,∞)` whose interior avoids `B` | **True.** Take `B` = the pairwise crossing points of non-parallel lines. On an interval free of them, a single line is the maximum on `(u,v)`, and by continuity on `[u,v]`. The conjunct is not trivial (`B = ∅` fails in general). Faithful. |
| `prop_orders_c` (1347) | `IsSetting` → `IsWeakSetting` | **True and more general.** The Descartes / variation-diminishing argument does not use A1. `RewardLawsDiffer` still excludes `Φ_i − Φ_k ≡ 0`. |
| `prop_carry_e` (1563) | `AntitoneOn` → `StrictAntiOn` (strict reading) | **False (F, degenerate).** It fails for an action whose reward is 0 surely. **Lean:** `not_prop_carry_e` (one action, one outcome, reward 0, `IsSetting`; best-response set `[0,∞)`; `U_P ≡ 0`). The new SUSPECT comment is right. |
| `prop_joint_c` (1765) | `Antitone` → `StrictAnti` | **True.** `Φ_i − Φ_k = ∫ e^{λs}(S_i − S_k)ds` has derivative `∫ s e^{λs}(S_i − S_k) > 0`: the integrand is `≥ 0` and positive on an interval in `[0,∞)` because the laws differ. So `α_{ik}` is strictly decreasing. |
| `tp_exponential_family` | `Monotone θ, s` → `StrictMono` (hypotheses) | **True.** It is weaker than before. Faithful under the convention. |
| `tp3_deterministic` | `Monotone y` → `StrictMono y` (hypothesis) | **True.** It is weaker than before. |
| `ex_convex_curved` | `MonotoneOn` → `StrictMonoOn` on `Λ_2` | **True:** `1.7 − 0.3e^{−λ}` on `(−∞, log 4]`. |
| `ex_concave_curved` | `AntitoneOn` → `StrictAntiOn` on `Λ_A` | **True:** `2 − 2/(3 − e^{2λ})` on `λ < (log 3)/2`. |

**Is the reading convention applied completely?** I rescanned every "increasing"/"decreasing" in main.tex's claims.
- The six re-encoded claims are exactly the plain-word occurrences.
- `prop_carry_b` ("in order of increasing slope") was already strict (`StrictMonoOn`).
- Ex 35's "rising again" was already `StrictMonoOn`.
- Every explicit "non-decreasing/non-increasing" stays weak: Prop 7(b), 9(a), 13(a), 13(c), 15(a), Thm 17(c), 18, 26,
  Cor 28, Remark 8.
- "Shrinks monotonically" (Thm 17(a)) and "larger" (Prop 14(c)) correctly stay weak. A strict "larger R" would be
  false.

Nothing is missed.

### 2.2 New companions (all should be TRUE)

| Companion (line) | Verdict and argument |
|---|---|
| `prop_limits_b_pos` (1070) | **True.** For `x_max > 0`, `t_j = β(e^{−λ(x_max−x_j)} − e^{−λ x_max}) → β·1[x_j = x_max]`. |
| `prop_limits_not_closed_iff` (1110) | **True**, in both directions. (⇐) With two positive values `v < w ≤ x_max`: a curved top bonus forces `φ_λ(v) = 0`, so `v = 0`; a curved any-success bonus forces `φ_λ(v) = φ_λ(w)`, so `v = w`. (⇒) If there is at most one positive value `v`, then `x ≡ 0` makes the any-success bonus `0`, which is curved; otherwise the top bonus is `(β/φ_λ(v))·φ_λ(x)`. `[Nonempty O]` is harmless (not needed). |
| `prop_extreme_top_pos` (1377) | **True.** For `x̄_a > 0`, the `p̄ e^{λx̄}/λ` term dominates both the lower-support terms and the `−1/λ` terms. |
| `prop_carry_e_pos` (1578) | **True.** `R_a > 0` gives `Φ_a(λ) > 0`. |
| `prop_breaks_a_pos` (1618) | **True.** `Φ_a` is strictly increasing when `R_a > 0`. |
| `cor_equal_means_nontrivial` (1995) | **True.** The new conjuncts use the fact that the convex order between distinct finitely supported laws is strict for strictly convex `f`. `φ_λ` is strictly convex on ℝ for `λ > 0` and strictly concave for `λ < 0`. The other conjuncts are as in round 1 (true). |
| `rem_curved_vs_general_ne` (2079) | **True.** `c_A = c_H` was the only failing case; for `c_A < c_H`, `t = (0, c_A, c_A)` works, and `c_H < c_A` is impossible for monotone contracts. |
| `cor_local_near_zero` (2179) | **True.** With `R_k = 0` we have `Φ_k ≡ 0`, and the strict inequalities of `UniqueBindingConstraint` at `λ = 0` persist by continuity in `λ`. So for small `|λ|`, `i ∈ Λ_i` with least share `(c_i − c_k)/Φ_i(λ)`, and `P_i = c_i − c_k`. This matches my round-1 F7 counterexample, where `P_i = 1/2` for `λ < log 2`. The `R_k > 0` parts are unchanged (true). |
| `cor_two_value` (2289) | **True.** Its parts were verified in round 1 (200 random TP₂ instances). The last implication is true even without its hypothesis, since `CURat(λ) = max(R_1, U_2(λ)) → OPT = CUR`. The tie example in the docstring checks out: `R = (3/4, 5/4)`, top-only min-pay `1/2`, all minors positive. |
| `cor_two_strict` (2317) | **True.** `R_1 < OPT` gives `OPT = lim U_2`. A curved contract implementing action 1 earns `≤ R_1 < CUR`; one implementing action 2 earns `≤ U_2(λ) < lim U_2`, using strict monotonicity under a non-constant likelihood ratio. So `CUR` is not attained, and `CURat → CUR`. |
| `port_lemma2_welfare` (2720), `OnUpperEnvelopeWelfare` (814) | **True, essentially by definition.** Agent utility is `αΦ − c`; at an agent tie, profit `R − αΦ = (R − c) − (αΦ − c)`, so the profit ranking is the welfare ranking; `Participates 0` is the first conjunct. The argument order `(T, R, c) = (Φ, R, c)` respects the two roles of R. This resolves my round-1 S3. |
| `port_lemma7_a_strict` (3371) | **True** (argument below). |
| `port_proposition8_a_strict` (3474) | **True** (argument below). |
| `port_proposition6_a_strict` (3415) | **True** (argument below). |
| `port_theorem3_a_ge3` (3057), `port_theorem7_a_ge3` (3101) | **Open**, as labelled. Both are faithful restrictions to `n ≥ 3`. Observation: DRT's own Theorem 7 instance does *not* witness `port_theorem7_a_ge3`. There, only `a″_n` reaches `x_3`, so curved contracts at `λ → ∞` approach the top-only contract and recover `OPT″`. A witness needs a new construction with `CUR ≈ LIN ≈ OPT/n`. This is main.tex's Open question 1, and I do not settle it. |

**`port_lemma7_a_strict`.**
- With DRT's cost-ordered MLRP and `a` the (unique, by A1) top-cost action, MLR gives `F_{b,m} ≤ F_{a,m}`.
  Equality would force `F_b = F_a`. `EveryOutcomeReachable` gives `F_{a,m} > 0`.
- With strictly increasing rewards, `ρ_{ba}(λ) → F_{bm}/F_{am} < 1`, so `P_a(λ)` tends to the top-only min-pay, and DRT
  Lemma 7 says that this is the min-pay.
- The infimum over curved contracts is at most that limit. It is at least the min-pay, since curved contracts are LL.

**`port_proposition8_a_strict`.**
- At an agent tie, the principal's choice is the tied action of highest welfare, which here is the costliest tied
  action.
- So at DRT's top-only optimal contract, the implemented action `i` has slack against costlier actions. Its top-only
  share interval is nondegenerate upward.
- Hence `i ∈ Λ_i` for large `λ`, and `P_i(λ) → β* F_{i,m}`, which gives `CUR ≥ OPT`.

**`port_proposition6_a_strict`.**
- DRT's proof of Prop 6 shows that the top-only contract implements the CDFP action `i`.
- The only delicate case is a knife-edge, where `i` is tied with a cheaper `k` and a costlier `l`, with
  `c_i = θc_k + (1−θ)c_l` and the top probabilities collinear.
- For large `λ`, `i` stays on the lower hull of `(Φ, c)` iff the next-order masses satisfy
  `q_i ≥ θq_k + (1−θ)q_l`. That is exactly the next-tail inequality of CDFP's FOSD for the pair `(k, l)`. If it holds
  with equality, pass to the following tails; if all tails are equal, `F_i` is the mixture and the three stay collinear
  for every `λ`. The hull condition is pairwise, so CDFP for pairs suffices.
- Hence `P_i(λ) → β* p_i` and `CUR ≥ OPT`.

(These three are sketches; I did not run numerical tests for the strict ports, because knife-edge cases have measure
zero.)

## 3. `rem_small_m_loss` (line 2414): TRUE, and the sketch is correct

**Fidelity.** The claim states Remark 32's last sentence faithfully: every LL, reward-monotone contract that is 0 at
the zero reward earns `≤ CUR`, for `m ≤ 3` with a zero reward. Injectivity is Prop 5's standing assumption. It is not
needed, but it is harmless.

**Proof.**
- `m ≤ 2`: every such `t` is linear (`t = (0, t_2)`), hence curved.
- `m = 3`, with `x = (0, x_2, x_3)` and `x_2 < x_3`: by Prop 5(c), `t` is curved unless it lies on a boundary face.
  The faces are top-only `(0, 0, β)` and any-success `(0, β, β)`, with `β > 0`. Let `i` be the implemented action and
  `J` the set of agent-tied rivals. Then `payoff(t + s d) ≥ R_i − T_i(t + s d) → payoff(t)` for any inward direction
  `d` that keeps `d·(F_i − F_j) ≥ 0` for all `j ∈ J`. Such a direction keeps `i` a best response, and the principal's
  choice can only do better.
- **Top-only face.** The inward directions are `{d_2 > 0}`. If none works, Motzkin's theorem gives `κ > 0` and a
  mixture `F̄` of `J` with `F̄_3 = F_{i3}` and `F̄_2 = F_{i2} + κ'`. Then `F̄` has the same payment `βF_3` and the same
  cost (from the ties), but `R̄ − R_i = κ' x_2 > 0`. So some `j ∈ J` has strictly higher profit, which contradicts
  `Selected`.
- **Any-success face.** The inward directions are `{d_3 > d_2}`. Motzkin gives `F̄_1 = F_{i1}` and
  `F̄_3 = F_{i3} + κ'`, so the payment `β(F_2 + F_3)` and the cost are the same, and
  `R̄ − R_i = κ'(x_3 − x_2) > 0`. This is the same contradiction.

**Numerical check** (`check10.py`). On 400 random IsSetting instances with `m = 3` and `x_1 = 0`, I computed 8344
boundary contracts, including every tie breakpoint. The maximum of `payoff(t) − CUR` was `8.4·10⁻⁹`, which is grid
tolerance.

**Suggestion.** Replace "writer's sketch, not checked" in the docstring with the two-face argument above.

## 4. Round-1 findings: status

| Round-1 item | Status |
|---|---|
| **E1** `prop_small_m_strict` | Resolved by stating both readings (`prop_small_m_strict` literal, documented as trivially true; `prop_small_m_strict_b` contextual). But the contextual class has the positivity gap **E2** above. |
| F1–F8 | Originals unchanged, with SUSPECT comments. Repaired companions were added, and all are true (§2.2). |
| S1 (companions) | Done. |
| S2 (`cor_two` dependency) | Done: `cor_two_value` isolates `CUR = OPT`. Planning note: refuting `port_theorem3_a`/`port_theorem7_a` at `n = 2` still needs a bridge. Their instances use the cost-ordered `IsMLRPSetting`, possibly with the zero-cost action at index 1, while `cor_two_value` assumes index-ordered `IsTP2` with `M.cost 0 = 0`. A relabelling lemma is needed; `0 < F_{2,last}` follows from MLRP plus reachability. |
| S3 (envelope tie-break) | Done: `OnUpperEnvelopeWelfare` and `port_lemma2_welfare`, with docstrings. |
| S4 (`optimalContract_exists` docstring) | Fixed. |
| S5 (weak-setting rationale) | Fixed ("vacuous, false or narrower"). The optional welfare-under-A1 note was not adopted, which is fine. |
| S6 (piecewise linear) | Done (true, §2.1). |
| S7 (Remark 32) | Done: `rem_small_m_loss` (true, §3). |
| S8 (`port_proposition3` rewards) | Note added. |

## 5. No collateral changes

Every code-level removed line in the diff falls into one of three groups:
- `prop_orders_c`'s setting;
- `prop_carry_e`, `prop_joint_c`, `tp_exponential_family`, `tp3_deterministic`, `ex_convex_curved` and
  `ex_concave_curved` (the six strict re-encodings);
- the addition to `prop_carry_a`.

Every other change is one of these:
- a docstring, or a comment (EXPECTED FALSE witnesses, junk-value notes on `curvatureElasticity`, `minCurvedShare`,
  `curvedUtility`, `transferRatio`, `indiffShareCurved` and `minShareCurved`; notes on `port_theorem3_b` and
  `port_theorem7_b`);
- a new declaration (`OnUpperEnvelopeWelfare`, `prop_small_m_strict_b`, `rem_small_m_loss`, the 16
  companions/variants).

No definition body changed. The counts in the module docstring are correct: 171 `_verdict` theorems (153 + 2 + 16),
and 67 `port_` definitions (61 + 6).

## Final verdict

**NOT SATISFIED.**

E finding:
- **E2** `prop_small_m_strict_b` (line 1176), E-stmt, minor. The comparison class lacks `∀ j, 0 < x j → 0 < t j`. So
  for all-positive reward vectors the strict inclusion is trivially witnessed by a negative strictly increasing
  contract. The docstring's "Prop 5(a)–(c) are exactly its cases of equality" is false for 5(b) (`x = (1,2)`,
  `t = (−1, 1)`). Fix: add the positivity conjunct; the claim stays true and the docstring becomes correct.

New F, already marked SUSPECT:
- strict `prop_carry_e`. Lean: `not_prop_carry_e` in
  `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/D/Refute2.lean`.
