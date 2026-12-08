# Stage C statement audit, round 2: auditor E (independent, holistic)

File under audit: `/home/thinkito/Desktop/BU/ds574/project/LinearContractTheory/CurvedContracts/Showcase.lean` (3540 lines, built).
Scope: everything in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/round1_to_round2.diff`.
Line numbers below are those of the current file.

## 1. Result

**NOT SATISFIED**, because of one minor E finding (a one-conjunct fix). Everything else in the diff is faithfully encoded.

| ID | Claim (line) | Class | Severity | One line |
|---|---|---|---|---|
| E1 | `prop_small_m_strict_b` (1176) | E-stmt | minor | The comparison class omits positivity / limited liability, so with all rewards positive the strict inclusion holds for a trivial reason and Prop 5(b) is not a case of equality. |
| F9 | `port_theorem3_a_ge3` (3057) | F | major | Labelled "open", but false: on every MLRP setting with `n ≥ 2` actions, `OPT ≤ (n − 1)·CUR`. |
| F10 | `port_theorem7_a_ge3` (3101) | F | major | Same refutation. |
| F11 | `prop_carry_e` (1563), strict reading | F | minor | False for an action with `R_a = 0`. Already marked SUSPECT in the file; now refuted in Lean. |

The other 14 companions and variants are true, and so are both new main.tex claims. In particular the unchecked sketch behind `rem_small_m_loss` is correct; a full proof is in section 4.

## 2. E finding

### E1. `prop_small_m_strict_b` (line 1176): E-stmt, minor

**Problem.** The comparison class is

    {t | (∀ j, x j = 0 → t j = 0) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0}

It has no nonnegativity or positivity condition. When some reward is `0` this does not matter, because strict monotonicity forces `t > 0` at positive rewards. When all rewards are positive (the `m = 3 ∧ ∀ j, 0 < x j` branch, and `m ≥ 4` without a zero reward) the class contains vectors with negative payments, for example `t = (−1, 0, 1)` on `x = (1, 2, 3)`. Those are not contracts in main.tex: its contracts have limited liability (line 110), and Prop 2(b) lists "non-negative, pays `0` at reward `0`, strictly monotone". The file's own `monotoneContractSet` (line 506) also includes nonnegativity.

Two consequences:

- In the all-positive branch the strict inclusion is witnessed by a non-contract. This is the same kind of triviality that made the literal reading `prop_small_m_strict` uninformative, which the contextual reading was added to avoid.
- The docstring's justification (line 1173: Prop 5(a)–(c) "identify the curved family with exactly this class") is false for Prop 5(b). For `m = 2`, `0 < x_1 < x_2`, main.tex's class is `{0 < t_1 < t_2} ∪ {0}`, but the encoded class is `{t_1 < t_2} ∪ {0}`.

Kernel-checked: `AuditE2.small_m_strict_b_class_ne_prop5b` in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/Scratch4.lean` shows that for `x = ![1, 2]` the encoded class differs from `curvedContractSet x` (witness `t = ![-1, 1]`). So under the present encoding Prop 5(b) is not a case of equality.

**Proposed fix.** Add positivity at positive rewards:

    curvedContractSet x ⊂
      {t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
           ∀ j j', x j < x j' → t j < t j'} ∪ {0}

- With this class, Prop 5(a), (b) and (c) are exactly the cases of equality. For (b) this is kernel-checked in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/Scratch5.lean`.
- The fixed claim is true. Inclusion: `φ_λ` is strictly increasing with `φ_λ(0) = 0`. Strictness: under either hypothesis there are three distinct positive rewards `a < b < c`; `t_a/t_b ∈ (0, 1)` determines `λ` (Prop 2(h)), then `t_b` determines `α`, so `t_c` is determined, and any other value above `t_b` gives a non-curved member.
- A weaker alternative, `∀ j, 0 ≤ t j`, removes the negative witnesses but leaves Prop 5(b) outside the equality cases.

The claim as currently stated is true, so this is a fidelity defect, not a false statement.

## 3. F findings

### F9, F10. `port_theorem3_a_ge3` (3057) and `port_theorem7_a_ge3` (3101): false, not open

The counterexample is mathematical, not an encoding artifact. It is a general bound, not a single instance.

**Bound.** If `IsMLRPSetting M` and `M` has `n ≥ 2` actions, then `OPT M ≤ (n − 1)·CUR M`.

So for `0 < ε < 1`, `0 < CUR ∧ (n − ε)·CUR ≤ OPT` is impossible. Taking `n = 3`, `ε = 1/2` refutes both variants. The implication "bound ⇒ `¬ port_theorem3_a_ge3 ∧ ¬ port_theorem7_a_ge3`" is kernel-checked (`AuditE2.not_ge3_of_bound`, `Scratch5.lean`). The bound itself is proved on paper below and tested numerically.

**Proof.** Let `top` be the highest-cost action. It is unique and has the largest `R`, by A1; its cost is positive because `n ≥ 2`, so the zero-cost action is another action.

1. *For every `a ≠ top`, `welfare a ≤ (n − 1)·ALG`* (any `IsSetting`; DRT's Theorem 2 argument with `top` removed).
   - Let `V₋(α) = max_{b ≠ top} (α R_b − c_b)` on `[0, 1]`. It is convex and piecewise linear with `K ≤ n − 1` pieces, breakpoints `0 = β_1 < … < β_K < 1` and active actions `j_1, …, j_K`; `V₋(0) = 0`.
   - `welfare a ≤ V₋(1) = Σ_q R_{j_q}(β_{q+1} − β_q) ≤ Σ_q (1 − β_q) R_{j_q}`.
   - At the linear contract `β_q` in the full setting, either `j_q` is a best response or `top` is the only one. Either way the payoff is at least `(1 − β_q) R_{j_q}`, since `R_top` is the largest reward. So each term is at most `ALG`.
2. *`CUR ≥ R_top − T_∞`, where `T_∞ = max_{b ≠ top} (c_top − c_b)/(1 − F_{b,m}/F_{top,m})` and `m` is the top outcome.*
   - MLRP, A1 and `EveryOutcomeReachable` give `F_{top,m} > 0` and `F_{b,m} < F_{top,m}` for `b ≠ top`. MLRP gives first-order dominance, so with strictly increasing rewards `Φ_top(λ) > Φ_b(λ)` for all `λ`.
   - At `α(λ) = max_b (c_top − c_b)/(Φ_top(λ) − Φ_b(λ))`, `top` is a best response and IR holds. So the payoff is at least `R_top − max_b (c_top − c_b)/(1 − Φ_b(λ)/Φ_top(λ))`.
   - As `λ → ∞`, `Φ_b/Φ_top → F_{b,m}/F_{top,m}`, because the top reward is strictly the largest and positive. This step is where `StrictMono M.reward` (part of `IsMLRPSetting`) is used.
3. *Every limited-liability `t` with `top` a best response pays `top` at least `T_∞`.* For each `b`: `c_top − c_b ≤ (F_top − F_b)·t ≤ (1 − F_{b,m}/F_{top,m})·(F_top·t)`, since `F_{b,j}/F_{top,j}` is smallest at `j = m` (MLRP).
4. Let `t` have limited liability and implement `a`.
   - If `a ≠ top`: payoff `≤ welfare a ≤ (n − 1)·ALG ≤ (n − 1)·CUR`.
   - If `a = top`: payoff `≤ R_top − T_∞ ≤ CUR ≤ (n − 1)·CUR`.

**Numerical checks** (scripts in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/`):

| Script | Test | Result |
|---|---|---|
| `r2_mlrp.py` | 4000 random MLRP settings, `n ∈ {2,3,4}`, `m ∈ {3,4}`; `OPT` by exact vertex-enumeration LP | `T_∞` equals the LP minimum payment of `top` in all; `OPT ≤ (n−1)·max(LIN, R_top − T_∞)` in all; largest ratio 1.29 |
| `r2_mlrp2.py` | 1500 settings: `P_top(λ) → T_∞` | all converge, relative error ≤ 6e-9 |
| `r2_adv.py` | hill-climbing to maximize `OPT / max(LIN, R_top − T_∞)` | best 1.83 (`n=3, m=3`), 1.88 (`n=3, m=4`), 1.88 (`n=4, m=3`); never above `n − 1` |
| `r2_dich.py` | 6000 general settings (no MLRP): `OPT ≤ max((n−1)·LIN, R_top − minpay_top)` | 0 violations |

**Consequences for the file** (docstrings and comments only; the statements stay):

- The table rows at lines 382–383 say "open"; they should say false.
- The comments `-- OPEN (main.tex open question 1)` at lines 3052 and 3096 should become EXPECTED FALSE.
- The comments at lines 3039–3040 and 3082–3083 say the question is open for each fixed `n ≥ 3`. In fact `port_theorem3_a` and `port_theorem7_a` fail at every `n ≥ 2`, not only at `n = 2`.
- main.tex's Open question 1 concerns all instances and stays open. What is settled is the MLRP case with strictly increasing rewards: `sup OPT/CUR ≤ n − 1`.

### F11. `prop_carry_e` (1563), first conjunct under the strict reading: false, minor

The counterexample is mathematical under the adopted strict reading, and degenerate.

- Data: one action, one outcome, reward `0`, cost `0` (`IsSetting` holds). The action is a best response for every `α ≥ 0` and `U_P ≡ 0`, so `StrictAntiOn` fails at `α = 0 < 1`.
- Kernel-checked: `AuditE2.not_prop_carry_e` in `Scratch4.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`.
- The file already marks this SUSPECT, and the companion `prop_carry_e_pos` is true.

## 4. Truth of the new claims, companions and variants

"Numerics" refers to `r2_misc.py`, `r2_two.py`, `r2_dbg.py`, `r2_dbg2.py` and the scripts above, all in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/`.

| Claim (line) | Verdict | Why |
|---|---|---|
| `prop_limits_b_pos` (1070) | true | `t_j = β(e^{−λ(x_max − x_j)} − e^{−λ x_max})`, and `x_max > 0`. |
| `prop_limits_not_closed_iff` (1110) | true | Two distinct positive rewards: the top bonus pays `0` at a positive reward, and the any-success bonus pays equally at two rewards, so neither is curved. Otherwise the any-success bonus is `0` or the linear contract `β x / v`. |
| `prop_small_m_strict_b` (1176) | true | But see E1. |
| `prop_extreme_top_pos` (1377) | true | The relative error is `(Σ_{x_j < x̄} p_j e^{−λ(x̄ − x_j)} − e^{−λ x̄})/p̄ → 0`. |
| `prop_carry_e_pos` (1578) | true | `R_a > 0` gives `Φ_a(λ) > 0`. The second conjunct is unchanged: the best-response sets are closed intervals and profit is nonincreasing on each. |
| `prop_breaks_a_pos` (1618) | true | `Φ_a` is strictly increasing in `λ` when `R_a > 0`. |
| `cor_equal_means_nontrivial` (1995) | true | Strict Jensen for the strictly convex (`λ > 0`) or strictly concave (`λ < 0`) `φ_λ` under a non-trivial convex order. Numerics: 24000 checks, 0 violations. |
| `rem_curved_vs_general_ne` (2079) | true | Action 1 is curved-implementable iff `e^λ ≤ c_H/c_A − 1` for some `λ`, iff `c_A < c_H`; monotone-implementable iff `c_A ≤ c_H`; the tie is excluded. |
| `cor_local_near_zero` (2179) | true | `UniqueBindingConstraint M 0 i k` is a finite set of strict inequalities, continuous in `λ`; with `Φ_k ≡ 0` the least share is `(c_i − c_k)/Φ_i(λ)`. The `R_k > 0` part is as in `cor_local` (the derivative of `ρ_{ki}` at `0`). Numerics: 18828 checks at `|λ| x_max ∈ {1e-3, 1e-5}`; the only flags had slack of about 1e-6 at `λ = 0` and hold at `|λ| x_max ≤ 1e-6`, consistent with `∃ δ`. |
| `cor_two_value` (2289) | true | It is `cor_two` minus the conjunct refuted in round 1 (checked mechanically). `CURat → CUR` follows from `U_2(λ) ≤ CURat λ ≤ CUR = OPT`. |
| `cor_two_strict` (2317) | true | Any curved contract earns at most `max(R_1, U_2(λ))`; `R_1 < OPT`, and `U_2(λ) < lim U_2 = OPT` by strict monotonicity. Numerics: 31066 (instance, `λ`) pairs, 0 violations. The round-1 tie witness has `R_1 = OPT = 3/4` and is excluded. |
| `rem_small_m_loss` (2414) | true | Proof below. Numerics: 33427 boundary contracts with engineered 2-, 3- and 4-way agent ties, 0 violations. |
| `port_lemma2_welfare` (2720) | true | Definitional: at an agent tie with common value `V`, `profit b = (R_b − c_b) − V`. Numerics: 4431 engineered ties, 0 mismatches. |
| `port_theorem3_a_ge3` (3057) | **false** | F9. |
| `port_theorem7_a_ge3` (3101) | **false** | F10. |
| `port_lemma7_a_strict` (3371) | true | Steps 2 and 3 of the proof in section 3: the curved infimum is `T_∞`, and `T_∞` is the minimum payment. |
| `port_proposition6_a_strict` (3415) | true | Let `a` be the CDFP action. At the least share against the cheaper actions, CDFP (valid for every outcome-monotone contract) keeps the costlier ones out. The payments converge to the largest single-constraint bound, which is at most the minimum payment. Numerics: 1326 settings, no gap. |
| `port_proposition8_a_strict` (3474) | true | By Stage B `proposition8` an optimal contract pays only at the top outcome. Strictly increasing welfare makes the implemented action the costliest best response there, so it stays a best response for slightly larger bonuses, and curved contracts with `λ → ∞` approach it. Numerics: 524 settings, no gap (worst relative gap 1.4e-3 at the largest curvature tried). |

### `rem_small_m_loss`: the sketch is correct

Only the two boundary rays for `m = 3` need an argument. Write `x = (0, x_2, x_3)` with `0 < x_2 < x_3`. For `m ≤ 2`, or `0 < t_2 < t_3`, or `t = 0`, the contract is itself curved (Prop 5(a), (c)).

Let `t` be on a boundary ray, let `a` be implemented by `t`, and let `B` be the agent's best responses at `t`. Write `p_b = (F_{b,2}, F_{b,3})`.

- **Ray `t = (0, 0, s)`, `s > 0`.** An inward direction is `d = (d_2, d_3)` with `d_2 > 0`. If no inward `d` satisfies `(p_a − p_b)·d ≥ 0` for all `b ∈ B`, Farkas' lemma gives `μ ≥ 0`, `μ ≠ 0`, with `Σ μ_b (p_a − p_b) = (−1, 0)`. The normalized mixture of `B` then has the same `F_3` as `a`, hence the same payment under `t`, and a larger `F_2`. So it has strictly larger expected reward, and some `b ∈ B` has strictly larger profit than `a`. That contradicts `Selected`.
- **Ray `t = (0, s, s)`, `s > 0`.** Inward means `d_3 − d_2 > 0`. Failure gives a mixture with the same `F_2 + F_3` (same payment) and mass moved from outcome 2 to outcome 3, so its reward is larger by a positive multiple of `x_3 − x_2`. Same contradiction.

So an inward `d` exists that keeps `a` a best response against `B`. For small `ε > 0`, `t + εd` is in the interior, hence curved, and `a` is still a best response (the actions outside `B` are strictly worse at `t`). Therefore `payoff (t + εd) ≥ profit_a(t) − O(ε)`, and `payoff t ≤ CUR`.

## 5. Fidelity of the changed statements and the new definition

- **`OnUpperEnvelopeWelfare` (814).** Correct, with the argument order `(T R c α a)` used correctly in `port_lemma2_welfare`. It equals `Implements` for every `α`, not only `α ∈ [0, 1]`.
- **`prop_carry_a` (1485), piecewise-linear conjunct.** Faithful and non-trivial (`α ↦ α²` fails it). Closed gaps `[u, v]` force continuity at breakpoints. True with `B` the pairwise crossing points.
- **`prop_orders_c` (1347) under `IsWeakSetting`.** Only the hypothesis changed. The variation-diminishing argument never uses A1; the weak setting adds the intended equal-means pairs. True.
- **Strict reading.** I checked every plain "increasing/decreasing" in a main.tex claim against the file; the six re-encoded claims are the complete list. `prop_carry_b` already used `StrictMonoOn`.
  - `prop_carry_e`: false (F11).
  - `prop_joint_c` (1760): true. `Φ_i − Φ_k = ∫ e^{λs}(S_i − S_k) ds` is positive and strictly increasing when the laws differ. Numerics: 3000 pairs.
  - `tp_exponential_family` (1891), `tp3_deterministic` (1905): the strict reading strengthens a hypothesis; both stay true.
  - `ex_convex_curved` (2444): `U_2 = 17/10 − (3/10) e^{−λ}` on `Λ_2 = (−∞, log 4]`. True.
  - `ex_concave_curved` (2497): `U_A = 2 − 2/(3 − e^{2λ})` on `Λ_A = {e^{2λ} < 3}`. True.
- **Definition docstrings** (`curvatureElasticity`, `minCurvedShare`, `curvedUtility`, `transferRatio`, `indiffShareCurved`, `IsWeakSetting`, `minShareCurved`): accurate.
- **Companions against originals.** A mechanical comparison of the statement bodies confirms that each companion or variant is its original with exactly the change the docstring names.
- **No new junk or vacuity.** The hypotheses of each companion are satisfiable; the numerics above ran on instances that satisfy them.

Two numerical caveats, so that the raw script output is not misread:

- `r2_misc.py` prints 2 mismatches (of 3882) for `port_lemma2_welfare`. They are tolerance-boundary artifacts: the two sides computed the agent's utilities by different floating-point routes at `λ ≈ 4.3`. `r2_dbg2.py` uses one set of quantities for both sides and finds 0 mismatches in 4431 engineered ties.
- `r2_misc.py` prints many "violations" for `cor_two_strict`. At `λ x_max ≥ 80` the gap `OPT − U_2(λ)` is below double precision. `r2_two.py` skips those saturated points and finds 0 violations in 31066 pairs.

## 6. Round-1 findings

| Round-1 item | Status |
|---|---|
| F1 `prop_limits_b` | Kept, marked SUSPECT; companion `prop_limits_b_pos`. Resolved. |
| F2 `prop_limits_not_closed` | Companion `prop_limits_not_closed_iff` (my S1). Resolved. |
| F3 `prop_extreme_top` | Companion `prop_extreme_top_pos`. Resolved. |
| F4 `prop_breaks_a` | Companion `prop_breaks_a_pos`. Resolved. |
| F5 `cor_equal_means` | Companion `cor_equal_means_nontrivial`. Resolved. |
| F6 `rem_curved_vs_general` | Companion `rem_curved_vs_general_ne`. Resolved. |
| F7 `cor_local` | Companion `cor_local_near_zero` (my S2). Resolved. |
| F8 `cor_two` | Companions `cor_two_value`, `cor_two_strict` (my S3). Resolved. |
| S4 `prop_small_m_strict` | Second reading `prop_small_m_strict_b` added. Resolved, subject to E1. |
| S5 (Prop 2(c), `α ∈ ℝ`) | Listed in the module docstring (line 162). Resolved. |
| S6 (Remark 23, first sentence) | Listed under informal remarks (line 223). Resolved. |
| S9 (comment on `port_observation3_example`) | Corrected: `64 ln 2/7` is the least share, `128 ln 2/31` the indifference share with action 0. Resolved. |
| S7, S8 | Optional; unchanged. No objection. |

My two exact witnesses quoted in the comments of `port_optimalLinear_exists_a` and `port_theorem1_a` (`λ = log 4`) are reproduced correctly; I rechecked the numbers.

## 7. Nothing else changed

- The given diff is byte-identical to `diff -u Showcase.round1.lean Showcase.round2.lean` (snapshots in `/tmp/claude-1000/s/632937414102/scratchpad/curved/`).
- The current project file is byte-identical to the round-2 snapshot, and the round-1 snapshot matches the line numbers of my round-1 report.
- The `.olean` is newer than the source, and my scratch files compile against the new statements.
- Claim format: 171 closed `def X : Prop`, 171 matching `X_verdict : X := by sorry`, no mismatch, no duplicate, no axiom. The count is 93 main.tex + 1 contrast + 61 ports + 16 companions and variants, as the docstring says.

## 8. Suggestions (class S, optional)

- **S10.** Relabel the two `_ge3` variants and the related comments as described under F9/F10. A true replacement the user may want to state: `∀ M, IsMLRPSetting M → 2 ≤ n → OPT M ≤ (n − 1) * CUR M` (it type-checks as `AuditE2.mlrp_opt_le_pred_mul_cur` in `Scratch5.lean`).
- **S11.** `rem_small_m_loss` docstring (line 2410): "writer's sketch, not checked" can become "checked"; the sketch is right as written. Two hypotheses are redundant but harmless: `Model.LimitedLiability t` follows from monotonicity and `t = 0` at the zero reward, and `Function.Injective M.reward` is not needed (equal rewards force equal payments under `IsRewardMonotone`).
- **S12.** `prop_small_m_strict_b` docstring (line 1173): after the E1 fix the sentence about (a)–(c) becomes correct; without it, it is not.
- **S13.** `cor_two_value`: the last conjunct `CURat → CUR` holds without its guard `∃ t, IsOptimalContract M t ∧ Implements M t 1`. If no optimal contract implements action 2, then `OPT = R_1`, and `α = 0` gives `CURat ≡ R_1 = CUR`. Not an error.
- **S14.** `tp_exponential_family`, `tp3_deterministic`: the round-1 versions with weakly monotone hypotheses were also true and slightly more general. The strict reading is a recorded convention, so nothing needs to change.

## 9. Files

All in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/`:

- `Scratch4.lean`: `AuditE2.not_prop_carry_e`, `AuditE2.small_m_strict_b_class_ne_prop5b` (kernel-checked, standard axioms).
- `Scratch5.lean`: the proposed E1 fix (type-checks; equals Prop 5(b)'s class), `AuditE2.not_ge3_of_bound` (kernel-checked implication).
- `r2_mlrp.py`, `r2_mlrp2.py`, `r2_adv.py`, `r2_dich.py`: the MLRP bound, Lemma 7, Props 6 and 8.
- `r2_misc.py`, `r2_two.py`, `r2_dbg.py`, `r2_dbg2.py`: the other companions and `rem_small_m_loss`.

Not done: no Lean proof of the bound in F9/F10 or of `rem_small_m_loss`; both are paper proofs backed by the numerics above.

## Verdict

**NOT SATISFIED.**

E findings:

1. **E1** (E-stmt, minor): `prop_small_m_strict_b`, line 1176. Add `(∀ j, 0 < x j → 0 < t j)` to the comparison class.
