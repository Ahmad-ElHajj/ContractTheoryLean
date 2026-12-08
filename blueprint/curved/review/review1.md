# Review 1: refutations of Stage C claims (commit `00c8f5b`)

Scope: the 14 theorems `X_verdict : ¬ X` listed in the brief. Question: does each refutation defeat the mathematics of its source, or only an encoding artifact?

## Result

**No ENCODING-FAULT.** 6 ACCEPT, 8 ACCEPT-DEGENERATE. No claim needs to be reopened.

"Degenerate" below covers two kinds of witness, named on each line: a trivial instance (zero rewards, one outcome, identical laws) or a knife-edge tie on an otherwise ordinary instance.

Where a line says no non-degenerate witness exists, that is my own hand argument. Of the companions named, only `prop_breaks_a_pos`, `prop_carry_e_pos` and `rem_curved_vs_general_ne` are proved in the current working tree; the others still end in `sorry`.

## Verdicts

| Claim | Verdict | Reason |
|---|---|---|
| `prop_limits_b` | **ACCEPT-DEGENERATE** (trivial instance) | One outcome, `x ≡ 0`, `β = 1`: `t ≡ 0`, but the claimed limit is `β·1[0 = x_max] = 1`. main.tex only requires `x_j ≥ 0`. No non-degenerate witness: for `x_max > 0` the claim is true, which is `prop_limits_b_pos`. |
| `prop_limits_not_closed` | **ACCEPT-DEGENERATE** (formal witness has one outcome), but the falsity is substantive | One outcome, `x = 1`, `β = 1`: the top bonus is `1·φ_0(1)`, a linear contract. A non-degenerate witness exists: `x = (0, 1)`, where both limits are `β·x`; main.tex Prop 5(a) itself says the curved family is the closed set `{t_1 = 0, t_2 ≥ 0}` there. I machine-checked `¬ prop_limits_not_closed` from `x = (0, 1)` in scratch. `prop_limits_not_closed_iff` gives the exact truth condition. |
| `prop_extreme_top` | **ACCEPT-DEGENERATE** (zero-reward action) | Action with reward 0 surely: `Φ ≡ 0`, `x̄ = 0`, `p̄ = 1`, and `0 ~ 1/λ` fails. The proof evaluates at `λ > 0`, so `1/0 = 0` plays no part. No non-degenerate witness: `x̄_a > 0` makes the claim true, which is `prop_extreme_top_pos`. |
| `prop_breaks_a` | **ACCEPT-DEGENERATE** (zero-reward action) | `R_a = 0` gives `Φ_a ≡ 0`, so `U_P ≡ 0` is not strictly decreasing in `λ`. Prop 14(a) silently needs Prop 7's "assuming `R_i > 0`". No non-degenerate witness; `prop_breaks_a_pos` covers `R_a > 0`. |
| `cor_equal_means` | **ACCEPT-DEGENERATE** (trivial spread; borderline, note 1) | Two actions with identical laws and costs `0 < 1`: the convex order holds trivially, `Φ_i ≡ Φ_k`, so the strict spread conjunct fails. Only the trivial spread fails; `cor_equal_means_nontrivial` covers laws that differ. |
| `rem_curved_vs_general` | **ACCEPT-DEGENERATE** (boundary tie `c_A = c_H`; note 2) | `y = (0,1,2)`, `c = (0,1,1)`: the monotone contract `t = (0,1,1)` gives the agent 0 from every action, so the middle action is a best response, yet `c_A < c_H` fails. For `c_A ≠ c_H` all four conjuncts are true, which is `rem_curved_vs_general_ne`. |
| `prop_carry_e` (strict reading) | **ACCEPT-DEGENERATE** (zero-reward action; note 3) | `R_a = 0`, `λ = 0`: the action is a best response on `[0, ∞)` and `U_P ≡ 0` there, so it is not strictly decreasing. This refutes the strict reading only. No non-degenerate witness; `prop_carry_e_pos` covers `R_a > 0`. |
| `cor_two` | **ACCEPT-DEGENERATE** (knife-edge tie on an ordinary instance) | `x = (0,1,2)`, `F_1 = (1/2,1/4,1/4)`, `F_2 = (1/4,1/4,1/2)`, `c = (0,1/4)`: `R_1 = 3/4 = R_2 − c_2/(1 − F_{1m}/F_{2m}) = OPT`. The bonus `(0,0,1)` optimally implements action 2, but `α = 0` attains `CUR = 3/4`. By my analysis the other conjuncts hold, and non-attainment fails only on the tie `R_1 = OPT`; `cor_two_value` and `cor_two_strict` cover the rest. |
| `cor_local` | **ACCEPT** | `x = (0,1,2)`, `k = δ_0` (cost 0), `k' = (4/5,0,1/5)` (cost 3/10), `i = δ_1` (cost 1/2). The optimal linear contract `α = 1/2` implements `i` with the unique binding constraint against `k`, and `R_k = 0`; but `log 3 ∈ Λ_i` and `P_i(log 3) = 1 ≠ 1/2`. The failure is robust: `P_i(λ) = 1/(4 − e^λ) > 1/2` on all of `(log 2, log 4)`. main.tex's "for every `λ`" overclaims; the local version is `cor_local_near_zero`. |
| `port_observation2` | **ACCEPT** | W′ at `λ = ln 2`, `α = 2 ln 2/13`: agent utilities `(2/13, 2/13, −11/26)` and profits `11/13 = 11/13`, so two actions are implemented. The witness needs a welfare tie `W_0 = W_1`, and that is the content: DRT's argument gets `R_a = R_b` and A1 excludes it; here the double tie gives only `W_a = W_b`, which A1–A3 allow. |
| `port_observation3_example` | **ACCEPT** | DRT's own instance at `λ = −ln 2`: `α_{1,2} = 64 ln 2/7` and agent utilities `(32/7, 7, 7)`, so the first action is not a best response. It fails for every `λ < λ̄ ≈ −0.1644`, including `λ = −0.2` where every share is below 1 (numerical). |
| `port_corollary4_b` | **ACCEPT** | C4 at `λ = ln 2`, `α = ln 2/5`: same `R = (0,2)` and `c = (0,1)`, but agent utilities are `(0, −2/5)` in `M` and `(0, 1/2)` in `M′`. A mean-preserving spread changes `Φ` and not `R`; the mechanism is generic. |
| `port_observation6` | **ACCEPT** | P at `λ = ln 2`: `Φ·ln 2 = (15/4, 7)`, `W = (1, 11/10)`, `α_{0,1} = 38 ln 2/65 ≈ 0.405`; left side `1/10`, right side `3 − 266/65 = −71/65`. Both `Φ_0 < Φ_1` and `R_0 < R_1` hold, so the witness does not depend on how the hypothesis was ported. |
| `port_lemma2` | **ACCEPT** | main.tex Example 35 at `(α, λ) = (log 4/40, log 4)`: all three agent lines equal `3/40`, profits are `(37/40, 13/8, 57/40)`, so action 1 is implemented while the slope tie-break picks action 2. It also fails with DRT's literal "highest `R`" tie-break (scratch Lean), so it is not an artifact of orchestrator decision 3. |

## Checks applied to all 14

- **Kernel status.** Each verdict has type `¬ X` and depends only on `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`), checked against the built modules.
- **Frozen statements.** Each `def` is textually identical to the one in `CurvedContracts/Showcase.lean`. The working tree has moved past `00c8f5b` (`PropCarry.lean`, `PropBreaks.lean` and `PortCorollary4.lean` now hold other proofs), but all 14 `def`s and verdict proofs are unchanged since that commit.
- **Hypotheses.** Every witness type is inhabited and every hypothesis is instantiated with a proof term. I rechecked A1–A3 (or the weak setting), TP₂, `StrictMono` rewards, `F_{2m} > 0` and the non-constant likelihood ratio by hand.
- **Junk values.** None is the cause of falsity.
  - `sSup`/`sInf`: `maxReward`, `topReward`, `CUR`, `OPT`, `ALG`, `payoff` and `minCurvedPayment` are all evaluated on nonempty bounded sets or at an implemented action.
  - Division: every `indiffShareCurved` denominator is nonzero (`7/(64 ln 2)`, `13/(4 ln 2)`, `1`); `transferRatio` is not used.
  - `log`: only `log 2`, `log 3`, `log 4` occur. The junk `log 0` in `rem_curved_vs_general` sits in a conjunct guarded by `c_A < c_H` that the refutation does not use.
  - `λ = 0`: wherever a witness uses it (`prop_limits_not_closed`, `prop_carry_e`, `cor_two`, `cor_local`), it is the intended linear or zero contract.
  - No `EReal`, `toReal` or `Nat` subtraction is involved.
- **Numerics.** I recomputed every witness in exact arithmetic (`fractions`, with `e^λ ∈ {2, 3, 4, 1/2}` symbolic); all figures in the table match.

## Notes for the orchestrator

1. **`cor_equal_means` depends on the trivial spread counting as a mean-preserving spread.** The convex order is the standard definition and is reflexive, and main.tex says "if the two reward distributions differ" where it needs it (Prop 9(c)), so I read this as a boundary defect of main.tex. If the user reads "spread" as necessarily non-trivial, the fix is exactly the existing `cor_equal_means_nontrivial`; nothing further is needed either way.
2. **`rem_curved_vs_general` depends on "implementable" meaning "a best response".** That is the source's own definition (main.tex §1 uses `≥`; the proposal says "makes `i` a best response"), and the claim uses it on both sides. With ties broken for the principal, the flat contract would select the top action and main.tex's sentence would hold at `c_A = c_H`.
3. **`prop_carry_e` is refuted only under the strict reading of "decreasing".** Under the weak reading its first conjunct is true. The strict reading matches main.tex's usage (it writes "non-increasing" for the weak sense).
4. **The zero-reward refutations do not rely on the one-action model.** Zero-reward actions are part of main.tex (Example 37's action `O`; "assuming `R_i > 0`" in Prop 7; "`R_k = 0`" in Cor 25). I also machine-checked `¬ prop_breaks_a` at the zero-reward action of a two-action, three-outcome `IsSetting` model (`PortCorollary4.C4M`) in scratch; `prop_extreme_top` and `prop_carry_e` fail there by the same mechanism (`Φ_a ≡ 0`), which I did not check in Lean.
5. **`prop_limits_not_closed` could carry the stronger witness `x = (0, 1)`.** Optional; the current proof is valid.
6. **Two ports rest on documented porting conventions.** `port_observation3_example` uses the `∀ λ` convention (PORTING decision 8). `port_observation6` reads DRT's `(1 − α)R_a` as the principal's profit `R_a − αΦ_a`; the port is equivalent to `α_{a′,a}Φ_{a′} ≤ R_{a′}`, which fails on P (`57/26 > 1`).
7. **`port_lemma2` also has a non-knife-edge witness.** PORTING's W at `λ = ln 2`, `α* = 3 ln 2/13` is a two-way tie at an ordinary breakpoint (agent `3/13` each, profits `10/13 > 7/26`), and it survives perturbing `c_1`. I checked it in exact arithmetic, not in Lean.
8. **`port_observation2` has no repaired companion.** A variant assuming injective welfare would be true (two actions implemented by one contract are tied for the agent and for the principal, hence have equal welfare); say if you want it stated.

## Scratch files

All in `/tmp/claude-1000/s/632937414102/scratchpad/curved/review1/`:

- `Ax.lean`: types and axioms of the 14 verdicts, and the frozen statements as elaborated.
- `Robust.lean`: `¬ prop_limits_not_closed` from `x = (0, 1)`; `port_lemma2` under the "highest `R`" tie-break.
- `Robust2.lean`: `¬ prop_breaks_a` at the zero-reward action of a two-action setting.
- `spot.py`, `spot2.py`: exact and numerical recomputation of the witnesses.

All three Lean files compile without errors or `sorry`. Each run took under two seconds. The editor's `lean --server` was running throughout, and another `lake env lean` job was active during the last run, so my runs were not strictly the only Lean processes on the machine. I edited no project file.
