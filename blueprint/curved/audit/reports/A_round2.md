# Auditor A (definitions), round 2

**Audited file.** `CurvedContracts/Showcase.lean`, built version of 2026-12-08 13:36. It is byte-identical to `Showcase.round2.lean`.

**Diff reviewed.** `audit/round1_to_round2.diff`, 1097 lines.

## 1. No other definition body changed

**Method.** I took the definitions region of round 1 and of round 2: the text from `@[expose] public section` to `/-! ## main.tex claims -/`. I removed all comments and docstrings from both and diffed what remained (`audit/A/defdiff.py`).

**Result.** The only code difference is the new definition:

```
+def OnUpperEnvelopeWelfare (T R c : A → ℝ) (α : ℝ) (a : A) : Prop :=
+  0 ≤ α * T a - c a ∧ (∀ b, α * T b - c b ≤ α * T a - c a) ∧
+    ∀ b, α * T b - c b = α * T a - c a → R b - c b ≤ R a - c a
```

Every removed line in that region is a docstring line. So **no other definition body changed.** This includes `OnLowerHullIncreasing`, which the module docstring says is unchanged.

## 2. `OnUpperEnvelopeWelfare` (Showcase.lean:814)

**What it says.** Action `a` satisfies three conditions:
- its line `α T_a − c_a` is nonnegative;
- it lies on the upper envelope at `α`;
- among the actions tied with it on the envelope, it has the highest welfare `R − c`.

**Argument order.** In its only use, `port_lemma2_welfare`, the arguments are `T = expTransfer M lam` (slope), `R = expReward M` (revenue) and `c = M.cost`. That order is correct.

**Junk values.** There are none: no division, `sSup`/`sInf`, `log` or `Nat` subtraction. `α` is unrestricted in the definition, and the claim restricts it to `[0, 1]`. For an empty action type the predicate is vacuous, but `IsSetting` makes the action type nonempty.

**Meaning (proved).**
- **It is exactly `Implements`.** `implements_curvedWage_iff_onUpperEnvelopeWelfare` states, for every `α` and `λ` and with no hypothesis on the setting:
  `Implements M (curvedWage M α λ) a ↔ OnUpperEnvelopeWelfare (expTransfer M λ) (expReward M) M.cost α a`.
  - The reason is as follows. At an agent tie, the principal's profit `R_b − αΦ_b` differs from welfare `R_b − c_b` by the common envelope value. The first conjunct is the participation constraint `Participates 0`.
  - The docstring's claim ("this is the tie-break of `Implements`") is therefore correct, and holds in a stronger form than stated.
  - As a consequence, **`port_lemma2_welfare` is definitional**. It is proved as a one-line `example` in the tests. Its docstring says "close to definitional".
- **At λ = 0** (`implements_linearWage_iff_onUpperEnvelopeWelfare`), it is the principal's tie-break among linear best responses.
- **Relation to DRT's `OnUpperEnvelope` when slope = revenue (λ = 0).** At a tie, `W_b − W_a = (1 − α)(R_b − R_a)`. Hence:
  - for `α < 1`: `OnUpperEnvelopeWelfare R R c α a ↔ OnUpperEnvelope R c α a`, with no hypothesis (`onUpperEnvelopeWelfare_iff_onUpperEnvelope`, `onUpperEnvelopeWelfare_zero_iff`). Composed with the λ = 0 lemma, this reproduces Stage B's `implements_linearWage_iff_onUpperEnvelope` (checked as an `example`);
  - for `α = 1`: they agree under A2 (`onUpperEnvelopeWelfare_one_iff`), because a tie on the envelope at `α = 1` is a tie between welfare maximizers;
  - for `α > 1`: they differ. With `R = (0, 1)`, `c = (0, 2)` and `α = 2`, both actions tie; welfare picks action 0 and DRT's tie-break picks action 1 (proved `example`). This case is outside every claim, which use `α ∈ [0, 1]`.
- **Example 35 at `(log 4/40, log 4)`.** All three lines tie at 3/40.
  - `OnUpperEnvelopeWelfare` holds for action 1 (0-indexed), whose welfare 1.7 is the highest.
  - Therefore `Implements` holds for action 1, with **payoff 13/8** (`implements_convexModel_log4`).
  - DRT's slope tie-break `OnUpperEnvelope (expTransfer …)` fails for action 1 and holds for action 2 (`onUpperEnvelope_convexModel_log4`).
  - So **`¬ port_lemma2` is proved** on an `IsSetting` instance with `α = log 4/40 ∈ [0, 1]`. This is a second exact witness beside PORTING's W, kept as an `example` in the tests. The orchestrator may reuse it for `port_lemma2`'s refutation.

**Verdict on the definition:** OK.

## 3. Docstring changes to definitions

Each new docstring statement below was checked against a proof.

| Definition | New docstring text | Check |
|---|---|---|
| `curvatureElasticity` | junk 0 if `Φ_a(λ) = 0`; with nonnegative rewards, iff `R_a = 0` | Correct. `expTransfer_eq_zero_iff`: `Φ_a(λ) = 0 ↔ R_a = 0` for every `λ` when rewards are nonnegative. `curvatureElasticity_of_expReward_eq_zero`. |
| `minCurvedShare` | agent side, no cap; attained when `λ ∈ Λ_a`; junk 0 off `Λ_a`; cross-reference to `minShareCurved` | Correct: `isLeast_minCurvedShare`, `minCurvedPayment_of_notMem`. |
| `curvedUtility` | junk `R_a` if `λ ∉ Λ_a` | Correct: `curvedUtility_of_notMem`. |
| `transferRatio` | junk 0 if `Φ_a(λ) = 0`, iff `R_a = 0` | Correct: `transferRatio_of_expReward_eq_zero`. |
| `indiffShareCurved` | junk 0 if the two `Φ` are equal, as in DRT | Correct: `indiffShareCurved_of_eq`. |
| `IsWeakSetting` | six exceptions (adds Prop 9(c)) | Correct. The claims under `IsWeakSetting` are exactly `cor_equal_means`, `cor_equal_means_empty`, `ex_disconnected`, `ex_nonmono`, `prop_breaks_c`, `prop_breaks_c_monotone`, `prop_orders_b`, `prop_orders_c`, plus the companion `cor_equal_means_nontrivial`. |
| `minShareCurved` | cross-reference to `minCurvedShare` | Correct. |
| `OnUpperEnvelopeWelfare` | (new) | Correct; see §2. |
| Module docstring, contract shapes | a nonempty `O` gives a setting; on the empty `O`, `maxReward x = 0` | Correct: `⨆` over an empty type is `sSup ∅ = 0`. |
| Module docstring, envelope tie-break | ties to the highest slope; the principal breaks ties by welfare | Correct (§2). Its last sentence is stale (S1). |

**Round-1 suggestions.**
- S1, S2 and S6 were adopted as proposed.
- S4 was handled by amending the docstring. In addition, `prop_limits_not_closed_iff` adds `[Nonempty O]`.
- S3 (`.toReal` in `thm_det_d`) was not adopted. It was optional and harmless.
- S5 needed no action.

## 4. New and changed claims: does any definition break their meaning?

No. I checked every definition that the 16 companions and variants and the six strict re-encodings use.

**Companions with a positivity hypothesis.** The added `0 < R_a` in `prop_carry_e_pos` and `prop_breaks_a_pos` gives `Φ_a(λ) > 0` for every `λ` (by `expTransfer_eq_zero_iff`). So `StrictAntiOn` / `StrictAnti` are genuine, not junk. This also confirms the SUSPECT on the strict `prop_carry_e`: with `R_a = 0`, `U_P` is constant.

**Companions guarded by nonempty data.**
- `prop_extreme_top_pos` assumes `0 < topReward`, which is genuine (round 1).
- `prop_limits_b_pos` assumes `0 < maxReward x`, which forces `O ≠ ∅`.
- `prop_limits_not_closed_iff` has `[Nonempty O]`.

**`cor_local_near_zero`.** In its `R_k = 0` part, `transferRatio M λ k i = 0` holds because the **numerator** `Φ_k ≡ 0` (`expTransfer_eq_zero_iff`), not because of junk. Its `minCurvedPayment` is guarded by `λ ∈ Λ_i` in the same conjunct.

**`cor_two_value` and `cor_two_strict`** have the same structure as `cor_two`. Under `IsSetting` with two actions, A1 makes the rows distinct. Then TP₂ and strictly increasing rewards give `Φ_1 > Φ_0` for every `λ`. So `Λ_1 = ℝ`, the `∀ λ` statement about `curvedUtility` uses no junk, and `ρ` has a positive denominator. TP₂ with distinct rows also forces `F_{0m} < F_{1m}`, so `1 − F_{0m}/F_{1m} ≠ 0`.

**`rem_curved_vs_general_ne`** takes `log(c_H/c_A − 1)` only under `0 < c_A < c_H`, where the argument is positive.

**Strict re-encodings.**
- In `prop_joint_c`, `RewardDominates`, `RewardLawsDiffer` and `c_k < c_i` give `Φ_i − Φ_k > 0`. So `indiffShareCurved` and its `log` are genuine.
- `ex_convex_curved` and `ex_concave_curved` are consistent with the round-1 values: `U_2(log 4) = 13/8` and `0 ∈ Λ_2`.
- `tp_exponential_family` and `tp3_deterministic` only strengthen hypotheses.

**`port_lemma2_welfare`** is a tautology of the definitions (§2). Its meaning is intact, but it adds no content beyond the definitions.

**`rem_small_m_loss`, the `_ge3` variants and the `_strict` variants** use `IsRewardMonotone`, `CUR`, `NcurvedAny` and `IsMinPay`, all of which are genuine under their hypotheses.

## 5. Deliverable: `CurvedContracts/DefinitionTests.lean` (extended)

**Status.** The file now has 1271 lines, up from 1073. It contains no `sorry`; the only occurrence of the word is in the module docstring. `lake env lean CurvedContracts/DefinitionTests.lean` compiles it with **no errors and no warnings** (about 3.7 s). `#print axioms` on the new results gives only `propext`, `Classical.choice` and `Quot.sound`. The round-1 version is kept at `audit/A/DefinitionTests.round1.lean`.

**Added in round 2.**
- **Docstring pins:** `payment_eq_zero_iff`, `expTransfer_eq_zero_iff`, `transferRatio_of_expReward_eq_zero`, `curvatureElasticity_of_expReward_eq_zero`, `indiffShareCurved_of_eq`, `curvedUtility_of_notMem`.
- **`OnUpperEnvelopeWelfare`:** `implements_curvedWage_iff_onUpperEnvelopeWelfare`, `implements_linearWage_iff_onUpperEnvelopeWelfare`, `onUpperEnvelopeWelfare_iff_onUpperEnvelope` (`α < 1`), `onUpperEnvelopeWelfare_one_iff` (`α = 1`, A2), `onUpperEnvelopeWelfare_zero_iff`, the `α > 1` difference (`example`), the consistency check with Stage B (`example`), and `port_lemma2_welfare` (`example`).
- **Example 35:** `agentLine_convexModel_log4`, `onUpperEnvelopeWelfare_convexModel_log4`, `onUpperEnvelope_convexModel_log4`, `implements_convexModel_log4` (payoff 13/8), and `¬ port_lemma2` (`example`).

## Findings

| # | Lean name (line) | Class | Severity | Problem | Proposed fix |
|---|---|---|---|---|---|
| S1 | Module docstring, "Envelope tie-break" (Showcase.lean:207–208) | S | minor | It says a "principal tie-break" reading of the envelope is "a possible alternative port, not stated here". It is now stated, as `port_lemma2_welfare`, and listed in the companions table. | Replace with "stated as the variant `port_lemma2_welfare`". |
| S2 | `port_lemma2` docstring (Showcase.lean:2699–2700) | S | minor | It says this reading is "left for the user to decide (auditor D, round 1, S3)". This is stale for the same reason. | Point to `port_lemma2_welfare`. |
| S3 | `OnUpperEnvelopeWelfare` (814), `port_lemma2_welfare` docstrings | S | minor | They could record what is now proved. First, the equivalence with `Implements` holds for every `α` and needs no `IsSetting`, so `port_lemma2_welfare` is *definitional*, not just "close to definitional". Second, with slope = revenue (λ = 0) the predicate equals DRT's `OnUpperEnvelope` for `α < 1`, and for `α = 1` under A2, but differs for `α > 1`. | Optional docstring additions. The proofs are in `DefinitionTests.lean`. |
| info | `port_lemma2` | — | — | `¬ port_lemma2` is proved exactly on Example 35 (`IsSetting`, `λ = log 4`, `α = log 4/40`, action 1): `Implements` selects action 1, while the slope envelope selects action 2. | The verdict can reuse the `example` in `DefinitionTests.lean`. |

There are no E-def, E-stmt or E-junk findings.

## Verdict

**SATISFIED.** No E findings.
