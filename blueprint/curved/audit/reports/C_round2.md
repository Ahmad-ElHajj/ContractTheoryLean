# Auditor C (port fidelity), round 2

**Scope (coordinator, round 2).**
1. Fidelity of the six new port variants.
2. Whether the welfare tie-break is the right "principal tie-break" reading of DRT's envelope.
3. Truth of the variants:
   - hunt hard for counterexamples to the three `_strict` variants;
   - check the roles of IR and `α ∈ [0, 1]` in `port_lemma2_welfare`;
   - give evidence on the `_ge3` claims.
4. No collateral changes, and the round-1 suggestions applied correctly.

**Inputs.**
- `round1_to_round2.diff`.
- The current `CurvedContracts/Showcase.lean` (`cmp` shows it is byte-identical to `Showcase.round2.lean`).
- The Stage B originals.
- DRT §5 and App. F.2.

**Work directory:** `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/C2/`.
- `lean/Lemma2Welfare.lean` and `lean/Lemma2Reduce.lean`: two Lean proofs. Both compile, and `#print axioms` shows only `propext, Classical.choice, Quot.sound`.
- `core2.py`: the float engine.
  - OPT and MON (an LP over contracts, solved by vertex enumeration).
  - CUR, computed through the normalized contract `φ_λ(x)/φ_λ(x_max)`, which stays stable for |λ| up to 2·10⁴.
  - The curved infimum payment.
  - Checks for MLRP, CDFP and `IsSetting`.
- `hunt_strict.py` and `hunt_targeted.py`: counterexample hunts for the `_strict` variants.
- `ge3_search.py` and `ge3_family.py`: evidence on the `_ge3` claims. Logs are in `ge3_n3m3.log` and `ge3_more.log`.

## Verdict: **SATISFIED** (no E findings)

- All six variants are their originals plus exactly the stated change.
- No other port statement and no port definition changed.
- The round-1 suggestions that were applied are correct.
- `port_lemma2_welfare` is the right principal-tie-break reading. It is **proved in Lean**, for every `α` and every model.
- The three `_strict` variants are **true**: proof sketches below, and no counterexample in 15,558 random and degenerate instances.
- The `_ge3` claims remain OPEN. The numerics are inconclusive, and I explain why below.

There are four new S items (§6).

---

## 1. No collateral changes (item 4)

**Port statements.** I extracted every `def port_*` and `prop_carry_d` body from round 1 and round 2 and compared them.
- All 62 round-1 bodies (61 ports + `prop_carry_d`) are **byte-identical**.
- The only new port defs are the six variants.

**Definitions used by the ports.** I stripped comments and diffed the code of the two rounds.
- The only change is the new `OnUpperEnvelopeWelfare`.
- The other definition hunks are docstring-only: `curvatureElasticity`, `minCurvedShare`, `curvedUtility`, `transferRatio`, `indiffShareCurved`, `IsWeakSetting`, `minShareCurved`.

The main.tex claims that changed are outside my scope:
- `prop_orders_c`, `prop_carry_a`, `prop_carry_e`, `prop_joint_c`;
- `tp_exponential_family`, `tp3_deterministic`;
- `ex_convex_curved`, `ex_concave_curved`.

None is a port; `prop_carry_d` is unchanged.

**Round-1 suggestions.**

| Round-1 item | Status | Check |
|---|---|---|
| S1: exact RA certificates (`port_optimalLinear_exists_a`, `port_theorem1_a`) | applied | Correct. The `port_theorem1_a` comment uses `F_A = F1` (z = (3/4,0,1/4)); my script used z = (1/2,1/2,0). Both work: when i* is implemented the payoff depends only on i*'s law, and when z is implemented it is ≤ 1/2. Auditor E's added λ = log 4 witnesses are also correct, re-derived by hand: under `F^A`, `Φ₀ = 3.75/ln4 > Φ₁ = 3/ln4` with `c₀ < c₁`; under `F^B` the share `log 4/15` gives a tie 1/10 = 1/10, which the principal breaks to action 1 for 4/5; the linear 1/5 ties under every compatible F and earns 4/5. |
| S2: Thm 3(a) refutation via `port_proposition7_a` | not applied (optional) | no harm |
| S3: rescaling notes on `port_theorem3_b` / `port_theorem7_b` | applied | Accurate. For 7(b) the rescaling route also needs `N_λ = n` to survive the perturbation. It does: in DRT's F.2 instance every action is implemented on a nondegenerate α-interval in `[0, 1]`, with `α''_n < 1`. |
| S4: Lemma 3(B) witness independent of m = 3 | applied | correct |
| S5: "expected rewards in `[1, H)`" | applied | correct |
| S6: n ≥ 3 version of Thm 3(a)/7(a) | done as `_ge3` (user decision C3) | see §5 |
| S7: α' = ln 2 in Lemma 1(a)'s comment | not applied (optional) | no harm |
| O3 comment (auditor E's correction) | changed | Correct. Action 2 is a best response iff `s ≥ max(128/31, 64/7)`, so the least share is `64 ln 2/7`. My round-1 "needs `α ≥ 128 ln 2/31`" was only a necessary condition. |

---

## 2. Fidelity of the variants (item 1)

I diffed each variant's body against its original. Each differs only as stated:

| Variant | Only change vs original |
|---|---|
| `port_lemma2_welfare` | RHS `OnUpperEnvelope (expTransfer M lam) M.cost α a` → `OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a` |
| `port_theorem3_a_ge3` | `0 < n` → `3 ≤ n` |
| `port_theorem7_a_ge3` | `0 < n` → `3 ≤ n` |
| `port_lemma7_a_strict` | `+ StrictMono M.reward` (after `IsOrderedSetting M`) |
| `port_proposition6_a_strict` | same |
| `port_proposition8_a_strict` | same |

**Roles of `R` in `OnUpperEnvelopeWelfare T R c`.** `T = Φ(λ)` is the slope and `R = expReward` is the revenue. No role swap.

**Docstrings.**
- Each docstring starts "Variant of port …; not in DRT".
- The module docstring's companions table lists all six, with the right "what changes" column.
- The counts are right: 16 companions (10 main.tex, 6 ports); 171 claims in all.

---

## 3. `port_lemma2_welfare`: the welfare tie-break (items 2 and 3)

**It is the right reading.** DRT's own proof of Lemma 2 (App. D.2) says the envelope `u(·)` breaks ties "in favor of the action with the highest expected outcome `R_a`", and that the implementability map does the same "since this is the action that maximizes the principal's expected payoff `(1 − α)R_a`". So DRT's tie-break *is* the principal's choice.

Under a curved contract:
- the principal maximizes `R_b − αΦ_b(λ)`;
- at an agent tie this equals `W_b − u`, where `u` is the common envelope value;
- so the principal's tie-break is "highest welfare".

`OnUpperEnvelopeWelfare` encodes exactly this.

**Proved in Lean**, in `lean/Lemma2Welfare.lean`:
- `AuditC2.implements_iff_welfare`: `Implements M (curvedWage M α lam) a ↔ OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a`. This holds for **every** `M`, `lam`, `α ∈ ℝ` and `a`, with no `IsSetting`.
- `AuditC2.port_lemma2_welfare_true : port_lemma2_welfare` follows at once. The orchestrator can use it as the verdict proof.

**Role of IR.** It is the same on both sides: `Participates 0` is `0 ≤ α Φ_a − c_a`, which is the predicate's first conjunct. DRT's `OnUpperEnvelope` has the same conjunct.

**Role of `α ∈ [0, 1]` and of `IsSetting`.** Both are inert. They are kept only so the variant is `port_lemma2` "apart from the stated change", which is right.

**It reduces to DRT at λ = 0.** `lean/Lemma2Reduce.lean`, `AuditC2.welfare_envelope_eq_drt`: under A2 and `α ∈ [0, 1]`, `OnUpperEnvelopeWelfare R R c α a ↔ OnUpperEnvelope R c α a`.
- For α < 1: at a tie, `W_b − W_a = (1 − α)(R_b − R_a)`.
- At α = 1: tied envelope actions are welfare maximizers, hence equal by A2.

So at λ = 0 the variant is exactly DRT Lemma 2. It is the faithful port, and `port_lemma2` fails only because of the slope tie-break.

---

## 4. The three `_strict` variants: TRUE (item 3)

**Notation.**
- `top` is the top outcome, unique under `StrictMono`; `F_top` is its probability.
- `ε_j(λ) = φ_λ(x_j)/φ_λ(x_top)`. It is nonnegative and nondecreasing in the outcome order (rewards are monotone).
- As `λ → ∞`, `ε_j(λ) → 0` for `j ≠ top`. This needs `x_j < x_top` and `x_top > 0`, which `StrictMono` and nonnegative rewards give when `m ≥ 2`; `m = 1` is trivial.
- A curved contract is `γ·ε(λ)` with `γ = α φ_λ(x_top) ≥ 0`.
- `F̃_b(λ) = Σ_j F_{b,j} ε_j(λ) → F_{b,top}`.

### `port_lemma7_a_strict` (a = the top-cost action)

**Step 1 (`≥`).** Curved contracts with α ≥ 0 are limited-liability contracts (rewards ≥ 0). So `IsMinPay`'s minimality bounds the infimum below by the min payment.

**Step 2 (`F_{a,top} > F_{b,top}` for every b ≠ a).** Under MLRP, `F_{a,top} ≤ F_{b,top}` for a cheaper b would give `F_{a,j} ≤ F_{b,j}` for every j (cross-multiplied). Then `F_a = F_b` with `c_b < c_a`, so a could never be a best response, which contradicts weak implementability. `F_{a,top} > 0` follows from reachability and MLRP.

**Step 3 (min payment).** The top-only contract `s·1[top]`, with `s = max_b (c_a − c_b)/(F_{a,top} − F_{b,top})`, is a min-pay contract:
- there are only downward IC constraints, since a has the highest cost;
- the dual certificate `y_{b*} = F_{a,top}/(F_{a,top} − F_{b*,top})` is feasible exactly by MLRP;
- IR holds by A3.

**Step 4 (approximation).** For large λ, a is a best response for every `γ ≥ L(λ) := max_b (c_a − c_b)/(F̃_a − F̃_b)` (there is no upper constraint). It is IR by A3. Its payment `L(λ)F̃_a(λ) → s F_{a,top}`, the min payment.

### `port_proposition8_a_strict`

**Step 1.** Stage B's `proposition8` gives an optimal `t* = β·1[top]`. If β = 0, then `t*` is the zero contract, which is curved.

**Step 2 (β > 0).** Let `b₂` be the action the principal selects among the agent-tied actions at `β`.
- At a tie the principal's profit is `W − u`, so `b₂` has the highest welfare in the tie set.
- By `hW` it then has the highest cost.
- Since β > 0, it then has the highest `F_top`.

So `b₂` is the right-hand continuation of the envelope, and the unique strict best response for `s ∈ (β, β + δ)`.

**Step 3.** A strict best response survives the perturbation `F_top → F̃(λ)` for large λ. The payoff `R_{b₂} − sF̃_{b₂}(λ)` tends to `OPT` as `λ → ∞` and then `s ↓ β`.

### `port_proposition6_a_strict` (self-contained; Stage B's Prop 6 is not needed)

Let a be the CDFP action implemented by an optimal contract.

**Step 1 (`F_{a,top} > F_{b,top}` for every cheaper b).**
- If a = z, the zero contract is curved.
- Otherwise, CDFP for a straddling pair, plus reachability, gives `F_{a,top} > 0`.
- Then MLRP gives `F_{a,top} > F_{b,top}` for every cheaper b, as in Lemma 7.

**Step 2 (a's min payment is top-only).**
- On the downward constraints alone, `s_a·1[top]` is optimal (the same dual certificate).
- For a costlier `b'`, take the binding cheaper `b*` (where `U_{b*} = U_a`). CDFP for the pair `(b*, b')` gives `F_{a,top} ≥ θF_{b*,top} + (1−θ)F_{b',top}`. Hence `U_a ≥ θU_{b*} + (1−θ)U_{b'}`, so `U_{b'} ≤ U_a`.
- Therefore `R_a − s_a F_{a,top} = R_a − minpay_a = OPT`.

**Step 3 (a is a curved best response).** For large λ, a is a curved best response for `γ ∈ [L(λ), U(λ)]`. The condition `L ≤ U` holds pair by pair:
- it reads `F̃_a ≥ θF̃_b + (1−θ)F̃_{b'}`;
- CDFP's first-order dominance gives it by Abel summation, because `ε(λ) ≥ 0` is nondecreasing.

**Step 4.** The payoff at `γ = L(λ)` is `≥ R_a − L(λ)F̃_a(λ) → OPT`. And `CUR ≤ OPT` always.

### Numerical hunt (`hunt_strict.py`, `hunt_targeted.py`)

**Engine check first.** On known witnesses the engine reproduces the gaps exactly:
- T: OPT 0.65 vs CUR 0.6; min pay 0.1 vs curved infimum 0.15;
- E5: OPT 5/8 vs MON = CUR = 1/2;
- X2: CUR = OPT.

So the hunts can detect gaps.

**Random and degenerate instances.** 15,558 instances satisfying `IsOrderedSetting`, `StrictMono` rewards, MLRP and reachability:
- n ≤ 4 actions, m ∈ {2, 3, 4} outcomes, x₀ = 0 or x₀ > 0;
- 4,623 of them deliberately degenerate: three agent lines concurrent in the top-only family, the case where a tie-break could strand the optimal action.

| Claim | Instances tested | Nontrivial (OPT > R_z) | Worst gap |
|---|---|---|---|
| Lemma 7 | all 15,558 | — | 9.6·10⁻¹² |
| Prop 6 (hypothesis holds) | 15,503 | 7,040 | 5·10⁻¹³ |
| Prop 8 (hypothesis holds) | 5,614 | 3,719 | 5·10⁻¹³ |

**Targeted instances.** 542 targeted m = 4 instances in which the middle concurrent action fails CDFP, so that large λ lifts it above the hull. No gap, even without the hypotheses.

**Conclusion.** No counterexample. All three variants are expected **TRUE**, and the proof sketches above are complete enough to formalize.

**Side note (not a defect).** `StrictMono M.reward` is stronger than needed. A unique top reward suffices for Lemma 7 and Prop 8; Prop 6's Abel step uses only `Monotone`. `StrictMono` is the natural repair and matches PORTING.

---

## 5. The `_ge3` claims: OPEN; the numerics are inconclusive (item 3)

The claims need instances with OPT/CUR → n (n ≥ 3), with `MON = OPT` (Thm 3) or `NcurvedAny = n` and m = 3 (Thm 7). Three structural facts:

**(a) DRT's own lower-bound families do not transfer.** Both give OPT/CUR → 1.
- DRT's Thm 3 instance is deterministic, and the top-welfare action is the top-cost action. The top-only limit (λ → ∞) recovers OPT (cf. main.tex Thm 17(d)).
- DRT's Thm 7 instance (App. F.2) is optimized by the top-only contract `c_n/δ · 1[x₃]`, which curved contracts approach.
- `ge3_family.py` probes DRT's Thm 3 instance perturbed by neighbour leakage η ∈ {0, 0.01, 0.05, 0.15}, with ε ∈ {0.3, 0.1, 0.03} and x₀ ∈ {0, R₁}. The largest OPT/CUR is 1.39; it is 1.00 for the deterministic instances, which have OPT/LIN up to 2.94.

**(b) For `port_theorem3_a_ge3` at n = m = 3, a witness needs x₀ > 0.** With a zero outcome and 3 outcomes:
- every monotone limited-liability contract can be shifted down to `t₀ = 0` without losing payoff;
- the closure of the curved family contains all monotone contracts with `t₀ = 0`;
- so `CUR ≥ MON = OPT`.

This is the content of `rem_small_m_loss`.

**(c) Local search finds only moderate ratios, but it is demonstrably weak.** Random restarts plus hill climbing (`ge3_search.py`, reward gaps ≥ 0.04, CUR refined on a dense λ grid) found these best ratios:

| n | m | best OPT/CUR | MON = OPT? | other |
|---|---|---|---|---|
| 3 | 3 | 1.593 | yes | |
| 3 | 3 | 1.601 | yes | |
| 3 | 3 | 1.654 | yes | |
| 3 | 3 | 1.696 | yes | all 3 actions curved-implemented with α ≤ 1 (sampled) |
| 4 | 3 | 1.721 | yes | |
| 4 | 4 | 1.650 | no | |

But at n = 4, m = 4 the known `port_theorem6` instance gives OPT/CUR ≥ 3 − ε (through CUR ≤ MON). The search misses it. It does not satisfy `MON = OPT`, but it shows that extreme instances lie outside the search's reach.

**Conclusion.** No evidence for the `_ge3` claims, and no known construction for them. The best n = 3 ratio found (≈ 1.70) is far below 3, but given (c) this is **not** evidence of falsity. The OPEN label is right.

---

## 6. S findings (optional; docstrings and comments only)

- **S1 (stale text, minor).** Two passages still describe the principal-tie-break reading as "not stated" or "left for the user", which no longer holds now that `port_lemma2_welfare` exists (user decision C3):
  - module docstring, lines 202–208: "a choice left open for the user …";
  - `port_lemma2` docstring, lines 2699–2700: "left for the user to decide (auditor D, round 1, S3)".

  Suggested replacement: "the principal-tie-break reading is stated as `port_lemma2_welfare`".
- **S2.** The `port_lemma2_welfare` docstring could say that the equivalence holds for every `α` and every model (so `IsSetting` and the cap are inert), and that at λ = 0 under A2 it is DRT Lemma 2. Both facts are proved in `lean/Lemma2Welfare.lean` and `lean/Lemma2Reduce.lean`. The proofs can be pasted as the verdict proof.
- **S3.** The OPEN comments of the `_ge3` claims could note two facts from §5:
  - DRT's Thm 3 and Thm 7 families give OPT/CUR → 1;
  - for the Thm 3 variant at n = 3, a witness needs x₀ > 0.
- **S4 (optional).** The `_strict` docstrings say "likely". The proof sketches in §4 could replace "true (likely)" with "true" in the companions table, once someone formalizes them.

## Verdict

**SATISFIED.** E findings: none.
