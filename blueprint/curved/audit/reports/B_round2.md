# Auditor B (main.tex fidelity), round 2

**Scope.** The main.tex-derived statements that are new or changed in
`round1_to_round2.diff`:

- the 10 companions or variants;
- `prop_small_m_strict_b`;
- `rem_small_m_loss`;
- the new piecewise-linear conjunct of `prop_carry_a`;
- `prop_orders_c` (now in the weak setting);
- the six strict re-encodings;
- the reading-conventions section of the module docstring.

I also checked the status of my round-1 findings and that no other main.tex statement changed.

The current `CurvedContracts/Showcase.lean` is identical to `Showcase.round2.lean`; I confirmed this with `diff`.

**New scratch files.** All are in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/B/`.

| file | what it does |
|---|---|
| `Refute2.lean` | Lean proofs, no `sorry` (axioms: `propext`, `Classical.choice`, `Quot.sound` only): `AuditB2.not_prop_carry_e` and `AuditB2.small_m_strict_b_trivial_witness` |
| `defdiff.py` | compares, declaration by declaration, every statement before the ports marker in round 1 and round 2 |
| `small_m_loss3.py` | tests `rem_small_m_loss` on 20000 random boundary contracts with forced agent ties |
| `orders_c_eq.py` | tests `prop_orders_c` on 3177 pairs with equal means, counting multiplicity at λ = 0 |

## 1. No other main.tex statement changed

`defdiff.py` compared the statement bodies, without docstrings, of every declaration before the
ports marker.

- **Removed:** none.
- **Added:**
  - the 11 main.tex-side claims: `prop_limits_b_pos`, `prop_limits_not_closed_iff`,
    `prop_small_m_strict_b`, `prop_extreme_top_pos`, `prop_carry_e_pos`, `prop_breaks_a_pos`,
    `cor_equal_means_nontrivial`, `rem_curved_vs_general_ne`, `cor_local_near_zero`,
    `cor_two_value`, `cor_two_strict`;
  - `rem_small_m_loss`;
  - `OnUpperEnvelopeWelfare`, a port-only definition;
  - the verdicts of all of these.
- **Bodies changed:** exactly `prop_orders_c`, `prop_carry_a`, `prop_carry_e`, `prop_joint_c`,
  `tp_exponential_family`, `tp3_deterministic`, `ex_convex_curved` and `ex_concave_curved`.
  `affineCurvedWage` also showed up, but only as an artifact of my splitting script: the
  `end CurvedContracts` that followed it moved.
- **Docstring-only changes:**
  - `prop_small_m_strict`;
  - `cor_equal_means`;
  - `curvatureElasticity`, `transferRatio`, `indiffShareCurved` and `curvedUtility` (they now
    document their junk values; the definitions are unchanged);
  - `minCurvedShare` and `minShareCurved`.

The seven F originals from round 1 are verbatim: `prop_limits_b`, `prop_limits_not_closed`,
`prop_extreme_top`, `prop_breaks_a`, `rem_curved_vs_general`, `cor_local` and `cor_two`. All other
hunks of the diff are in the ports section, which is outside my scope.

## 2. Companions: fidelity

I diffed each companion's body against its original's body (output of the comparison script).
Each one keeps the original verbatim and changes only what its docstring and the module table say.

| companion | change relative to the original | faithful companion? |
|---|---|---|
| `prop_limits_b_pos` | adds `0 < maxReward x` | yes |
| `prop_limits_not_closed_iff` | adds `[Nonempty O]`; conclusion becomes `(… ∧ …) ↔ ∃ j j', 0 < x j ∧ 0 < x j' ∧ x j ≠ x j'` | yes (the documented iff form; `[Nonempty O]` is harmless, since with an empty `O` both sides are false) |
| `prop_extreme_top_pos` | adds `0 < topReward M a` | yes |
| `prop_carry_e_pos` | adds `0 < expReward M a` in the first conjunct only | yes |
| `prop_breaks_a_pos` | adds `0 < expReward M a` | yes |
| `cor_equal_means_nontrivial` | adds `RewardLawsDiffer M i k` and `RewardLawsDiffer M k i` to the two spread conjuncts; weak setting kept | yes (this is exactly my round-1 E1 fix) |
| `rem_curved_vs_general_ne` | adds `cA ≠ cH` | yes |
| `cor_local_near_zero` | `R_k = 0` part: `∀ λ ∈ Λ_i, P_i = c_i − c_k` becomes `∃ δ > 0, ∀ |λ| < δ, λ ∈ Λ_i ∧ P_i = c_i − c_k`; the rest is verbatim | yes (the documented local form) |
| `cor_two_value` | drops only the non-attainment conjunct | yes |
| `cor_two_strict` | the non-attainment conjunct and `CURat → CUR`, with "∃ optimal contract implementing 2" replaced by `R_1 < OPT` | yes (documented). Under `cor_two`'s hypotheses, `R_1 < OPT` is exactly strict optimality of implementing action 2. |

## 3. Truth of the companions and new claims

All the companions and new claims are true. I found **no false companion**.

- **`prop_limits_b_pos`.** True.
  - For `λ > 0` the contract is `β(e^{−λ(x_max − x_j)} − e^{−λ x_max})`.
  - When `x_max > 0`, this tends to `β·1[x_j = x_max]`.
  - `0 < maxReward x` forces `O ≠ ∅`, so `maxReward` is a genuine maximum.
- **`prop_limits_not_closed_iff`.** True. I checked both directions; this is my round-1 F2
  characterization.
  - **(⇐) Two distinct positive values `0 < a < b`.**
    - Top bonus: it pays `0` at `a`, which forces `α = 0`, but it pays `β > 0` at `x_max`. Not
      curved.
    - Any-success bonus: it needs `φ_λ(a) = φ_λ(b)`, which strict monotonicity forbids. Not curved.
  - **(⇒) By contraposition.**
    - If `x ≡ 0` on a nonempty `O`, the any-success bonus is `0`, which is curved.
    - If there is exactly one positive value `v`, the top bonus is `(β/φ_λ(v))·φ_λ(x)`, which is
      curved.
- **`prop_extreme_top_pos`.** True.
  - `Φ_a(λ) = Σ_j p_j (e^{λx_j} − 1)/λ`.
  - When `x̄ > 0`, the terms with `x_j < x̄` and the `−1/λ` term are `o(e^{λx̄}/λ)`.
  - `topProb > 0`.
- **`prop_carry_e_pos`.** True.
  - If `R_a > 0`, then `Φ_a(λ) > 0` for every `λ`, so `α ↦ R_a − αΦ_a` is strictly decreasing.
  - The second conjunct is unchanged; it was true in round 1 (`carry.py`, 1499 instances).
- **`prop_breaks_a_pos`.** True. If `R_a > 0`, `Φ_a` is strictly increasing (Prop 7(a)).
- **`cor_equal_means_nontrivial`.** True.
  - Take the convex order with distinct laws and equal means (convex order forces them). For a
    strictly convex `C²` function `f`, `E_Y f − E_X f = ∫ f''(t) π(t) dt`, where
    `π(t) = E(Y−t)^+ − E(X−t)^+ ≥ 0`.
  - `π ≢ 0`, so the inequality is strict.
  - Apply this with `f = φ_λ`, `λ > 0`; for `λ < 0` use `−φ_λ`.
  - The other conjuncts were true in round 1.
- **`rem_curved_vs_general_ne`.** True.
  - If `c_H < c_A`, a monotone contract would need `t_2 − t_1 ≤ c_H − c_A < 0`. Impossible, so the
    action is not implementable, and `Λ = ∅`.
  - If `c_H > c_A`, the contract `(0, c_A, c_A)` works.
  - The other conjuncts are as in round 1.
- **`cor_local_near_zero`.** True.
  - `R_k = 0` gives `Φ_k ≡ 0`.
  - The unique binding constraint at `λ = 0` gives, at `α(λ) = (c_i − c_k)/Φ_i(λ)`, a tie with
    `k` and strict inequalities against every other `j`. By continuity these hold for `|λ| < δ`.
  - For `α < α(λ)`, `k` is strictly better. So `α(λ)` is the least share, and
    `P_i = α(λ)Φ_i(λ) = c_i − c_k`.
  - The round-1 counterexample is consistent with this: there `P_i = 1/2` for `|λ| ≤ log 2`, so
    `δ = log 2` works, and the failure at `log 3` lies outside it.
- **`cor_two_value`.** True; these are exactly the conjuncts I verified in round 1.
- **`cor_two_strict`.** True.
  - `R_1 < OPT` gives `OPT = R_2 − c_2/(1 − F_{1m}/F_{2m}) = CUR`.
  - A curved contract that implements action 1 earns at most `R_1 < CUR`.
  - One that implements action 2 earns at most `U_2(λ)`. With a non-constant likelihood ratio,
    `U_2` is strictly increasing (Cauchy–Binet with the strictly TP₂ kernel on the positive
    rewards), so `U_2(λ) < lim U_2 = CUR`.
  - `CURat λ = max(R_1, U_2(λ)) → CUR`.
  - (The docstring's alternative tie example `F_1 = (1/2,1/4,1/4)`, `F_2 = (1/4,1/4,1/2)`,
    `c = (0, 1/4)` is also a genuine tie: `R_1 = 3/4 = 5/4 − 1/2`.)
- **`rem_small_m_loss` (writer's unchecked sketch).** **True; I checked the sketch.**
  - With `m ≤ 3`, distinct rewards and a zero reward, a reward-monotone limited-liability `t` that
    pays `0` at the zero outcome falls into one of these cases:
    - `t = 0`;
    - a linear contract (`m ≤ 2`);
    - an interior point `0 < t_a < t_b` (curved, by Prop 5(c));
    - a boundary point `t = (0, 0, β)` or `t = (0, β, β)`.
  - At a boundary point, let `i` be the selected action. Two cases:
    - **Some inward direction `d` keeps `i` weakly best against every tied rival.** Inward means
      `δ_a > 0`, resp. `δ_b > δ_a`; keeping `i` weakly best means `(F_i − F_j)·d ≥ 0`. Non-tied
      rivals stay strictly worse for small `ε`. Then `payoff(t + εd) ≥ profit_i(t + εd) →
      payoff(t)`, and `t + εd` is curved by Prop 5(c).
    - **No such direction.** Then Motzkin's alternative gives a mixture `q` of tied rivals with
      `F_{q,b} = F_{i,b}` and `F_{q,a} > F_{i,a}`, resp. mass moved from `a` to `b`. That mixture
      has the same payment, and the same cost (it is tied), but reward higher by `(F_{q,a} −
      F_{i,a})·a`, resp. `s'(b − a)`. So some tied rival has a strictly higher profit than `i`,
      which contradicts the principal's selection of `i`.
  - Numerically (`small_m_loss3.py`), over 20000 random boundary contracts with forced multi-way
    agent ties and up to 5 actions, the best curved payoff at `ε ∈ {1e-5, 1e-7}` falls short of
    `payoff(t)` by at most `8.2e-8`, which is `O(ε)`. An earlier run with a coarse direction grid
    showed a gap; the cause was only the sampling.
  - **Fidelity.** It is faithful to "curved contracts can only lose to contracts that are
    non-monotone or pay at the zero outcome". "Distinct rewards" comes from Prop 5's standing
    assumption; it is not needed for truth, and it is harmless.
- **`prop_small_m_strict_b`.** The statement is true, but its comparison class is mis-encoded:
  finding E1 below.
- **`prop_carry_a`, piecewise-linear conjunct.** True and non-trivial.
  - Take `B` = the abscissae of the pairwise crossings of distinct lines.
  - On `[u, v]` with no point of `B` in `(u, v)`, the order of the lines is constant, so a single
    line attains the maximum. By continuity it does so on `[u, v]`.
  - It is a faithful reading of "piecewise linear".
- **`prop_orders_c` under `IsWeakSetting`.** True. The equal-mean pairs (now admitted) obey the
  bound:
  - `g = λ(Φ_i − Φ_k)` has at most `SC(d) ≤ r − 1` zeros counted with multiplicity, including its
    zero at `0`. So `Φ_i − Φ_k` has at most `m − 2`.
  - `orders_c_eq.py`: 3177 pairs with equal means (some also with equal variances), multiplicity
    at `0` computed from the moments; no violation of `m − 2` or of the sign-change bound.
  - Example: the `cor_equal_means_empty` pair has a double zero at `0`, `m − 2 = 2` and
    `SC(S_i − S_k) = 2`, so it is tight.

## 4. Strict re-encodings

All five that are believed true are true:

| claim | strict statement | why it is true |
|---|---|---|
| `prop_joint_c` | `StrictAnti α_{ki}` | `D = Φ_i − Φ_k = ∫ e^{λs}(S_i − S_k)`, with `S_i − S_k ≥ 0` and positive on an interval of `s > 0`. So `D > 0`, `D' = ∫ s e^{λs}(S_i − S_k) > 0`, and `(c_i − c_k)/D` is strictly decreasing. |
| `tp_exponential_family` | strict `θ`, `s` (stronger hypothesis) | generalized Vandermonde `det[(e^{s_j})^{θ_i}] > 0`, scaled by `b_j ≥ 0` and the normalizers `1/Z_i > 0` |
| `tp3_deterministic` | strict `y` (stronger hypothesis) | the rows are point masses at outcomes increasing in `i`; minors are 0 or 1 |
| `ex_convex_curved` | `StrictMonoOn U_2` on `Λ_2 = (−∞, log 4]` | `U_2 = 1.7 − 0.3e^{−λ}` |
| `ex_concave_curved` | `StrictAntiOn U_A` on `Λ_A = (−∞, ½ log 3)` | `U_A = 2 − 2/(3 − e^{2λ})` |

**`prop_carry_e` (strict reading).** The new SUSPECT is **confirmed and refuted in Lean**:
`AuditB2.not_prop_carry_e`. The witness is one action and one outcome with reward `0` and cost
`0`, at `λ = 0`. The best-response set contains `0` and `1`, and `U_P ≡ 0`, so `U_P` is not
strictly decreasing. **F**; the companion `prop_carry_e_pos` is true.

**Handling of phrases (checked by grepping main.tex for every monotonicity word).**

Plain "increasing/decreasing" in a claim occurs at these places, all now strict:
- Prop 13(b) "in order of increasing slope": `StrictMonoOn`, already strict;
- Prop 13(e);
- Prop 15(c), including "the smaller the α";
- §5.2 (both occurrences);
- Ex 35 "`U_2` increases …": now strict; "rising again" was already `StrictMonoOn`;
- Ex 36.

The phrases deliberately left weak are right to be weak:
- **Thm 17(a) "shrinks monotonically":** the set of implementable actions is constant on
  intervals, so a strict version would be false.
- **Prop 14(c) "larger α induces … larger `R_i`":** the same action can be induced at two values
  of `α`, so it must be `≤`.
- **Prop 13(c) "as α increases … non-decreasing":** weak, as written.
- **Prop 11 "the expected payment increases by the lump sum":** an equality, not a monotonicity
  claim.
- **Ex 37 "increasing the commission":** describes a move, not a monotonicity claim.

Every explicit "non-decreasing" or "non-increasing" is still weak:
- Prop 7(b), 9(a), 13(a), 13(c), 15(a);
- Thm 17(c), 18, 26;
- Cor 28;
- Remark 8.

"Strictly" is still strict: Prop 2(b), 2(d), 2(h), 7(a), 14(a); Thm 17(c)'s parenthesis;
Cor 28. The convention is implemented correctly.

## 5. Round-1 findings: status

| round 1 | status |
|---|---|
| E1 `cor_equal_means` (trivial spread) | Reclassified **F** under the no-tweak rule (auditor E's argument accepted). My fix exists as the companion `cor_equal_means_nontrivial`, which is true. The original's docstring now explains the issue. **Resolved.** |
| F1–F7 | Originals unchanged; companions added (`*_pos`, `_iff`, `_ne`, `cor_local_near_zero`, `cor_two_value`, `cor_two_strict`); all companions true. **Resolved.** |
| S1 (`β > 0`) | Recorded in the module docstring's "Other hypotheses". **Resolved.** |
| S2 (strictness) | Strict convention adopted. `prop_carry_e` is now F (refuted in Lean above) with a true companion. **Resolved.** |
| S3 (junk list) | Prop 11, Cor 25 and Thm 31(b) added to the junk list; Prop 2(c), Prop 4, Prop 10 and §5.2 added under "Other hypotheses". **Resolved.** |
| S4 (`prop_orders_c` setting) | Now `IsWeakSetting`, as the sixth exception. **Resolved**, and still true. |
| S5 (piecewise linear) | Added as a non-trivial conjunct. **Resolved**, and true. |
| S6 (`cor_two` unique-optimum reading) | `cor_two_strict`. **Resolved**, and true. |
| S7 (Remark 32, last sentence) | `rem_small_m_loss`. **Resolved**, and true. |
| S8, S9 | `prop_joint_c` keeps `RewardLawsDiffer` (harmless); the truth condition is now `prop_limits_not_closed_iff`. **Resolved.** |

## 6. New finding

### E1. `prop_small_m_strict_b`: the comparison class lacks positivity (limited liability)

**Class:** E-stmt. **Severity:** minor (the claim is true either way).

**The problem.** The class is
`{t | (∀ j, x j = 0 → t j = 0) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0}`. When every reward is
positive, this class contains contracts that are **negative**, or zero at a positive reward, such
as `(−1, 0, 1)`. Such contracts violate main.tex's limited liability, and they are trivially not
curved. Two consequences:

- **The strict inclusion is trivial in main.tex's named branch.** In the branch "`m = 3` with
  `x_1 > 0`", and also for `m ≥ 4` with all rewards positive, the strictness is witnessed by a
  sign violation. That is exactly the triviality that motivated this second reading. Lean:
  `AuditB2.small_m_strict_b_trivial_witness` proves that, for `x = (1, 2, 3)`, `t = (−1, 0, 1)`
  is in the class and is not curved.
- **The docstrings' "Prop 5(a)–(c) are exactly its cases of equality" is false for Prop 5(b).**
  For `m = 2` and `0 < x_1 < x_2`, the class is `{t_1 < t_2} ∪ {0}`, which strictly contains
  main.tex's `{0 < t_1 < t_2} ∪ {0}`, the curved family.

**Fix.** Add positivity at positive rewards to the set-builder:

```lean
{t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0}
```

When a zero reward is present this is automatic, so nothing changes in that case. After the fix:

- Prop 5(a), (b) and (c) are exactly the cases of equality.
- The claim stays **true**, and is no longer trivial. For `m = 3` with positive rewards, the class
  `{0 < t_1 < t_2 < t_3} ∪ {0}` is an open 3-dimensional cone (plus `0`), while the curved family
  is a 2-dimensional surface. For example, at `x = (1, 2, 3)` the contract `(1, 1.5, 3)` is not
  curved: the ratio `1/3` forces `λ = 0`, but then the middle ratio would be `2/3 ≠ 1/2`.

## Verdict: **NOT SATISFIED**

E findings:
1. **E1 `prop_small_m_strict_b`, E-stmt, minor.** The class omits positivity at positive rewards.
   That makes the "`m = 3`, `x_1 > 0`" branch trivially true, and makes the claimed equality with
   Prop 5(b) false. Fix: add `(∀ j, 0 < x j → 0 < t j)` to the set-builder. The claim stays true.

Everything else in my scope is clean:
- No companion is false.
- `rem_small_m_loss` is true; the writer's sketch checks out.
- The five strict re-encodings are true; `prop_carry_e` (strict) is a confirmed F with a Lean
  refutation.
- The reading convention is applied correctly.
- Every round-1 finding is resolved or correctly reclassified.
- No other main.tex statement changed.
