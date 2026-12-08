# Auditor C (port fidelity), round 1

**Scope.** The 61 `port_*` claims after `/-! ## Ported DRT claims (Stage B → curved) -/` in
`CurvedContracts/Showcase.lean` (lines 2190–3046), plus `prop_carry_d` (line 1365), which also ports
DRT Prop 2.

**Checked against:**
- the Stage B originals: `LinearContractTheory/Showcase.lean` and `Definition.lean`;
- `blueprint/curved/PORTING.md`;
- the DRT text (`paper/drt.txt`), where needed: §2's `0 ≤ x1 ≤ ⋯ ≤ xm` (line 274), Thm 1 (l. 492), Obs 6 (l. 643), and the proofs of Obs 2 and Lemma 2 (App. D).

**Work directory:** `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/C/`
- `core.py`: exact Fraction engine at `λ = k ln 2`.
- `witnesses.py`: every PORTING §4 witness checked against the Lean statement. **ALL PASS.**
- `robustA.py`: reading-A witness RA, with an exact certificate.
- `likely_true.py`, `prop7.py`, `ct.py`, `example1.py`: counterexample searches against the "likely true" ports.
- `lean/`: five Lean refutations, plus a λ = 0 reduction check.

## Verdict: **SATISFIED** (no E findings)

Results:
- Every port is the natural "same statement for curved contracts".
- I found no role swap of `R`.
- Hypotheses are verbatim, except the recorded departures.
- No port silently weakens or strengthens its original.
- Every Lean statement agrees with its PORTING row.
- Every `-- EXPECTED FALSE` witness refutes the claim **as stated in Lean**, with genuine mathematics. None depends on a junk value or an encoding artifact.

Below: the cross-cutting checks (§1), the per-port table (§2), the F findings with data (§3), and the S suggestions (§4).

---

## 1. Cross-cutting checks

### 1.1 Recorded departures (brief item 2)
All four are recorded in the module docstring (lines 145–168) **and** in the declaration's own docstring.

| Departure | Module docstring | Declaration docstring |
|---|---|---|
| Prop 3: added `Monotone M.reward` | l. 148–150 | `port_proposition3` (l. 2856–2861) |
| Obs 3 / Obs 6: `R`-hypothesis ported to `Φ` | l. 151–153 | `port_observation3` (l. 3020–3025), `port_observation6` (l. 2545–2549) |
| Reading B: `IsAmbiguous → IsAmbiguousAt lam T` (and `IsOptimalLinear → IsOptimalCurvedAt`) | l. 153–156 | `port_lemma3_b`, `port_corollary5_b`, `port_optimalLinear_exists_b`, `port_theorem1_b` |
| Cor 4(a): added `hΦ` | l. 157–158 | `port_corollary4_a` (l. 2388–2392) |

Other changed forms are also recorded (l. 163–168):
- `port_theorem1_a` is in ∃-form;
- `port_lemma7_a` writes the infimum directly;
- `NcurvedAny`/`Ncurved` replace `N` in Thm 7;
- `CurvedImplementable` replaces "monotonely implementable" in Prop 3.

I found **no unrecorded departure** in the hypotheses. I compared every binder list with its Stage B original: 61 rows plus `prop_carry_d`, §2.

### 1.2 Two roles of `R` (brief item 1)
`R` becomes `Φ` exactly in its slope roles:
- payments;
- envelope slopes and tie-break;
- `indiffShareCurved`;
- the enumeration sort key;
- `chainShareCurved`'s `c/Φ`;
- Obs 3 / Obs 6 hypotheses.

`R` stays `R` in its revenue roles:
- profit `R − αΦ` (Obs 1, Obs 6, Lemma 4);
- welfare (Lemma 1(a), Cor 2(a), Lemma 5, Thm 2/4/5);
- A1–A4;
- the bucket hypothesis and `K` in Thm 4.

**No role swap found.** The `Φ − c` readings `port_lemma1_b` and `port_corollary2_b` are the recorded second reading (decision 2), not swaps.

DRT's own Lemma 2 proof (App. D.2) motivates `u(·)`'s "highest `R`" tie-break by the principal's payoff `(1−α)R`. In the port, highest-`Φ` equals highest-`R` among tied envelope actions under A1, as PORTING §1.4 item 4 says (checked). The principal's real tie-break, highest `R − αΦ`, differs from both. That difference is why `port_lemma2` and `port_corollary1` are false. It is genuine, and it follows settled decision 3.

### 1.3 Binder order in Thm 3/7(b), Cor 6/7(b) (brief item 3)
`∀ lam, ∀ n, … → ∃ M` is the right fixed-λ reading:
- It matches PORTING §0 ("∀ lam in front") and PORTING's own rows #29–#34(b).
- It is the **only** fixed-λ reading distinct from the sup port. The reverse order, `∃ M ∀ lam`, is equivalent to the sup port (a). The reason: `CUR` is the supremum over λ of `CURat`, so `∀ lam, (n−ε)·CURat M lam ≤ OPT` iff `(n−ε)·CUR ≤ OPT`. Positivity differs only trivially.

It has one consequence, which is not an error (S3). With `∀λ∃M`, `port_theorem3_b` and `port_theorem7_b` follow from DRT by rescaling `G_k = (kc, F, kx)`, which has effective curvature `kλ → 0`, together with upper semicontinuity of the payoff at λ = 0. So they say little. For Cor 6/7(b) the fixed reward and cost range blocks rescaling, so the reading has content there ("unclear" is fair).

The other ∃-claims also let the witness depend on λ, which is natural:
- `port_optimalContract_exists_a`, `port_lemma3_a/b` and `port_corollary5_a/b`;
- `port_optimalLinear_exists_a/b` and `port_theorem1_a`.

### 1.4 λ = 0 reduction (machine-checked)
`lean/Reduce.lean` compiles. It shows the following, each by `simp`:
- `curvedWage M α 0 = linearWage M α`;
- `expTransfer M 0 = expReward M`;
- `curvedImpl M 0 = linImpl M`;
- `indiffShareCurved M 0 = indiffShare M`;
- `IsCurvedImplEnum M 0 e ↔ IsLinImplEnum M e`;
- `chainShareCurved M 0 e = chainShare M e`;
- `S.IsOptimalCurved 0 α ↔ S.IsOptimalLinear α`;
- `S.CompatibleAt 0 S.expReward F ↔ S.Compatible F`.

So every fixed-λ G1 port specializes at λ = 0 to its Stage B original, except the recorded ∃-form of `port_theorem1_a`. That form is equivalent at λ = 0 given DRT's `optimalLinear_exists`/Cor 4.

`#print` with `pp.coercions` confirms that `(n / 2) * CUR M` and `((n - 1) / 2) * CUR M` use real division and subtraction (`↑n / 2`, `(↑n - 1) / 2`), as in Stage B.

### 1.5 Junk and vacuity (brief item 5, E-junk)
No E-junk. Each candidate checked:
- **Lemma 7(a)** (`sInf ∅ = 0`): the set can be empty only if a cheaper action has the same `Φ` profile, and then the minimum payment is > 0. In that case the junk value 0 and the mathematical value +∞ both differ from the minimum payment, so the truth value is unchanged. A minimum payment of 0 forces n = 1, where the set is nonempty. Not exploitable.
- **Thm 5(a)** with `S′` (no A3): `CURat = 1` is attained by a real implementing contract (`α = 1/Φ₀`). The refusal value 0 is not used.
- **Lemma 3(B) / Thm 1(B)** with `S` (m = 3, so `F` is pinned): the refutation survives an unused fourth outcome x = 20, since action 1 is forced to `δ₈` by strict convexity of `2^x`. Not an artifact of `3 ≤ card O`.
- **Lemma 7(a), Prop 6(a), Prop 8(a)** with `T` (tied top rewards): DRT itself allows ties ("0 ≤ x1 ≤ x2 ≤ ⋯ ≤ xm", drt.txt l. 274). `T` is a legitimate DRT instance.
- **Thm 3(a) / 7(a)** at n = 2: Stage B quantifies `∀ n > 0`, faithfully to DRT. The refutation is genuine: for two-action MLRP, `CUR = OPT`. See S6.
- The ported hypotheses of Obs 3 / Obs 6 remove the `x/0 = 0` junk share. `Ncurved − 1` is not truncated (A3 puts the zero-cost action in `curvedImpl`). `chainShareCurved 0 = 0/Φ = 0` coincides with the true value.

---

## 2. Per-port table

Legend:
- **N**: natural port, no role swap.
- **H**: hypotheses are the Stage B ones, verbatim (`+rec` = differs only by a recorded departure).
- **P**: agrees with PORTING.
- **Exp**: PORTING's expected verdict.
- **Mine**: my check.
- In the Mine column, "Lean ✗" means refuted in a Lean scratch file; "exact" means checked in exact rational arithmetic; "num" means a numerical check.

| Line | Claim | N | H | P | Exp | Mine |
|---|---|---|---|---|---|---|
| 2218 | `port_observation1` | ✓ | ✓ (none) | ✓ | T | T (unfolding) |
| 2231 | `port_linearShare_le_one_wlog_a` | ✓ | ✓ | ✓ | F | **F**, CC exact |
| 2243 | `port_linearShare_le_one_wlog_b` | ✓ | ✓ | ✓ | F | **F**, CC num (capped 1.31876 < 4/3) |
| 2255 | `port_observation2` | ✓ | ✓ | ✓ | F | **F**, W′ exact, **Lean ✗** |
| 2271 | `port_observation3_example` | ✓ | ✓ | ✓ | F | **F**, O3 exact, **Lean ✗** |
| 2282 | `port_exists_linImplEnum` | ✓ | ✓ | ✓ | T | T (`Φ` injective on `curvedImpl`; random: 0 fails) |
| 2296 | `port_lemma1_a` | ✓ | ✓ | ✓ | F | **F**, W exact |
| 2311 | `port_lemma1_b` | ✓ (rec. 2nd reading) | ✓ | ✓ | T | T (proof sketch; random: 0 fails) |
| 2329 | `port_lemma2` | ✓ | ✓ | ✓ | F | **F**, W exact |
| 2342 | `port_corollary1` | ✓ | ✓ | ✓ | F | **F**, W exact |
| 2358 | `port_corollary2_a` | ✓ | ✓ | ✓ | F | **F**, W exact |
| 2369 | `port_corollary2_b` | ✓ (rec. 2nd reading) | ✓ | ✓ | T | T (direct: `c' − c ≤ α'(Φ' − Φ) ≤ Φ' − Φ`; random: 0 fails) |
| 2380 | `port_corollary3` | ✓ | ✓ | ✓ | T | T (proof sketch; random: 0 fails) |
| 2393 | `port_corollary4_a` | ✓ | ✓ +rec | ✓ | T | T (utilities and profits preserved) |
| 2410 | `port_corollary4_b` | ✓ | ✓ | ✓ | F | **F**, C4 exact, **Lean ✗** |
| 2424 | `port_observation5` | ✓ | ✓ | ✓ | T | T (random: 0 fails) |
| 2436 | `port_lemma3_a` | ✓ | ✓ | ✓ | T | T (two-point `F′` on `{0, x_max}` argument checked) |
| 2453 | `port_lemma3_b` | ✓ | ✓ +rec | ✓ | F | **F**, S exact (robust to m = 4) |
| 2465 | `port_corollary5_a` | ✓ | ✓ | ✓ | T | T (Obs 5 for each F, then `sInf` monotone) |
| 2478 | `port_corollary5_b` | ✓ | ✓ +rec | ✓ | T | T (same) |
| 2493 | `port_optimalLinear_exists_a` | ✓ | ✓ | ✓ | F | **F**, RA, **exact certificate** (§3) |
| 2504 | `port_optimalLinear_exists_b` | ✓ | ✓ +rec | ✓ | T | T (payoff depends only on `(R, T, c)`, and `CURat` is attained) |
| 2518 | `port_theorem1_a` | ✓ (∃-form rec.) | ✓ | ✓ | F | **F**, RA, **exact certificate** (§3) |
| 2534 | `port_theorem1_b` | ✓ | ✓ +rec | ✓ | F | **F**, S exact (α = 0 is `IsOptimalCurvedAt`, so not vacuous) |
| 2550 | `port_observation6` | ✓ | ✓ +rec | ✓ | F | **F**, P exact, **Lean ✗** |
| 2565 | `port_lemma4` | ✓ | ✓ | ✓ | F | **F**, P exact |
| 2580 | `port_lemma5` | ✓ | ✓ | ✓ | F | **F**, S exact |
| 2592 | `port_theorem2_a` | ✓ | ✓ | ✓ | F | **F**, S exact |
| 2602 | `port_theorem2_b` | ✓ | ✓ | ✓ | T | T (from DRT Thm 2, `N ≤ N_cur`, `0 ≤ ALG ≤ CUR`) |
| 2612 | `port_theorem2_welfare_a` | ✓ | ✓ | ✓ | F | **F**, S exact |
| 2621 | `port_theorem2_welfare_b` | ✓ | ✓ | ✓ | T | T (same) |
| 2635 | `port_theorem3_a` | ✓ | ✓ | ✓ | F | **F** at n = 2 via `CUR = OPT` (num, 6522 instances; S2) |
| 2647 | `port_theorem3_b` | ✓ (binder ✓, §1.3) | ✓ | ✓ | T | T (rescaling + upper semicontinuity) |
| 2661 | `port_theorem7_a` | ✓ | ✓ | ✓ | F | **F** at n = 2 via `cor_two` (S2) |
| 2672 | `port_theorem7_b` | ✓ (binder ✓) | ✓ | ✓ | T | T (rescaling; plausible) |
| 2686 | `port_theorem4_a` | ✓ | ✓ | ✓ | F | **F**, S with H = 16 exact (K = 2; also K_Φ = 2) |
| 2697 | `port_theorem4_b` | ✓ | ✓ | ✓ | T | T (from DRT Thm 4) |
| 2712 | `port_corollary6_a` | ✓ | ✓ | ✓ | open | open |
| 2725 | `port_corollary6_b` | ✓ (binder ✓) | ✓ | ✓ | unclear | unclear |
| 2739 | `port_theorem5_a` | ✓ | ✓ | ✓ | F | **F**, S′ exact |
| 2750 | `port_theorem5_b` | ✓ | ✓ | ✓ | T | T (from DRT Thm 5) |
| 2763 | `port_corollary7_a` | ✓ | ✓ | ✓ | open | open |
| 2776 | `port_corollary7_b` | ✓ (binder ✓) | ✓ | ✓ | unclear | unclear |
| 2793 | `port_example2` | ✓ | ✓ | ✓ | T | T (`CURat = max(1, U)` at 5 λ; `α_λ`: tie-break favours a₂ by 2/3) |
| 2816 | `port_exists_implements_of_limitedLiability` | ✓ | ✓ | ✓ | T | T |
| 2828 | `port_optimalContract_exists_a` | ✓ | ✓ | ✓ | T | T (descent argument; random: 0 fails) |
| 2842 | `port_optimalContract_exists_b` | ✓ | ✓ | ✓ | F | **F**, X2 (`CUR = 5/3` not attained) |
| 2862 | `port_proposition3` | ✓ | ✓ +rec | ✓ | F | **F**, P3 (exact discriminant + λ grid) |
| 2875 | `port_proposition5_a` | ✓ | ✓ | ✓ | F | **F**, E5 (CUR ≤ 1 by a direct bound, < 5/4) |
| 2886 | `port_proposition5_b` | ✓ | ✓ | ✓ | F | **F**, X2 |
| 2903 | `port_lemma7_a` | ✓ (rec. direct `sInf`) | ✓ | ✓ | F | **F**, T exact (min pay 1/10 vs 3/20) |
| 2920 | `port_lemma7_b` | ✓ | ✓ | ✓ | F | **F**, X2, **Lean ✗** |
| 2934 | `port_proposition6_a` | ✓ | ✓ | ✓ | F | **F**, T exact (CDFP(1) holds trivially) |
| 2946 | `port_proposition6_b` | ✓ | ✓ | ✓ | F | **F**, X2 |
| 2957 | `port_proposition7_a` | ✓ | ✓ | ✓ | T | T (argument + num: 3863 instances, 0 fails) |
| 2967 | `port_proposition7_b` | ✓ | ✓ | ✓ | F | **F**, X2 |
| 2980 | `port_proposition8_a` | ✓ | ✓ | ✓ | F | **F**, T exact |
| 2993 | `port_proposition8_b` | ✓ | ✓ | ✓ | F | **F**, X2 |
| 3005 | `port_example1` | ✓ | ✓ | ✓ | T | T (exact LP: MON = 231/80; a₃'s monotone min pay is 23/9; `CURat → 2.8875` from below) |
| 3026 | `port_observation3` | ✓ | ✓ +rec | ✓ | T | T (`field_simp`) |
| 3039 | `port_theorem6` | ✓ | ✓ | ✓ | T | T (`CUR ≤ MON`, `0 < R_z ≤ CUR`) |
| 1365 | `prop_carry_d` (DRT Prop 2) | ✓ | ✓ (none) | ✓ | T | T (1-D Farkas; `≥` is the correct dual of `α ≥ 0`) |

**PORTING agreement (brief item 4).** I diffed every row. The Lean matches the table everywhere, up to trivial reorderings:
- `∀ lam` after `hR hc` in `port_corollary4_a`;
- `CurvedImplementable` ≡ `curvatureSet ≠ ∅`;
- `prop_carry_d` in `∉ ↔ ∃` form ≡ PORTING's `∈ ↔ ¬∃`.

No disagreement needs arbitrating.

The module-docstring counts are correct: 61 claims, 24 true, 33 false, 2 open, 2 unclear.

---

## 3. F findings: refutation data (keep the statements; the verdicts become `¬ …`)

All of the following defeat the **mathematical** claim. None is E.

Exact data was checked with `witnesses.py` (ALL PASS). At `λ = k ln 2` the share is `α = s ln 2`, so every quantity below is rational in `s`.

| Claim | Witness and data (all instances satisfy `IsSetting` unless stated) |
|---|---|
| `port_linearShare_le_one_wlog_a` | **CC**, λ = −3 ln 2. `CURat = 254/191`, attained only at `α* = 24576 ln 2/12033 ≈ 1.4157 > 1`. The capped sup is `1`. |
| `port_linearShare_le_one_wlog_b` | **CC**. `CUR = 4/3`: the uncapped sup is `2 − 1/(2(1−ρ))` with `ρ = (1+e^{2λ})/4 > 1/4`, so 4/3 is never attained. The capped sup over λ is `≈ 1.318758` (at λ ≈ −1.373), strictly below 4/3, since the capped region is compact in λ and `ρ > 1/4` there. |
| `port_observation2` | **W′**, λ = ln 2, `α = 2 ln 2/13`. Actions 0 and 1 are both implemented (agent 2/13, principal 11/13); action 2 has utility −11/26. **Lean:** `lean/RefuteWp.lean`, `AuditC.port_observation2_false`. |
| `port_observation3_example` | **O3**, λ = −ln 2. Action 2 needs `α ≥ 128 ln 2/31 > 1`, so `curvedImpl = {0}`. The share `64 ln 2/7` gives utilities `(32/7, 7, 7)`, and the principal picks 2 (−3 > −5). The claim holds iff λ > λ̄ = ln u* = −0.164433 (u* is the root of `u⁴+u³+u²−u−1`); confirmed at −0.1643 / −0.1645. **Lean:** `lean/RefuteO3.lean`. |
| `port_lemma1_a` | **W**, λ = ln 2, α = 0. At α' = 1/2 (float, no ties) or α' = ln 2 (exact, `s = 1`) the envelope action is 1, with `W₀ = 1 > W₁ = 1/2`. |
| `port_lemma2` | **W**, `α* = 3 ln 2/13`. Action 0 is implemented (profit 10/13 > 7/26) but is not `OnUpperEnvelope` (tie with `Φ₁ > Φ₀`). |
| `port_corollary1` | **W**, i = 0, α = α*. `curvedImpl = {0, 1}`; action 1 is implemented on `(α*, 1]`, so `minShareCurved 1 = α*`, and the clause `α* < α*` fails. |
| `port_corollary2_a` | **W**, `e = (0, 1)`, welfare 1 then 1/2. |
| `port_corollary4_b` | **C4**, λ = ln 2, `α = ln 2/5`. `M` implements 0 (utilities 0, −2/5); `M′` implements 1 (utilities 0, 1/2). **Lean:** `lean/RefuteC4.lean`. |
| `port_lemma3_b`, `port_theorem1_b` | **S** as an ambiguous setting, `T = Φ(ln 2)`. The compatible `F` is unique (det = (524280 − 4080)/ln 2 ≠ 0). `t = linear 1/7` earns 48/7 (tie at 1/7; the principal picks 1). Every affine-curved contract earns ≤ 1, because `Φ₀ = 65535/(16 ln 2) > Φ₁ = 255/ln 2` and `c₀ < c₁`. α = 0 satisfies `IsOptimalCurvedAt`, so Thm 1(B) is not vacuous. The refutation is unchanged with a 4th unused outcome x = 20. |
| `port_optimalLinear_exists_a` | **RA** (x = (0,1,2); z: mean 1/2, cost 0; i*: mean 3/2, cost 1/2; λ = 1), **exact certificate**. Take `F1` (z = (3/4,0,1/4), i* = (1/4,0,3/4)) and `F3` (z = (1/2,1/2,0), same i*). Their unique optima are `α*(F1) = 1/(e²−1)` (payoff 3/4) and `α*(F3) = 2/((e−1)(3e+1))` (payoff `3e/(3e+1)`). Uniqueness: below α*, z is chosen and the payoff is ≤ 1/2; above α*, the payoff `3/2 − αΦ_i` strictly decreases. The two optima are equal iff e = 1, so no α is optimal for both. |
| `port_theorem1_a` | **RA**, exact. `worstCase(linear 1/2) = 3/4` for every compatible F. For any α ≥ 0, split at `α*(F_B) = 2/((e−1)(e+3)) ≈ 0.2035`, where `F_B` is z = (3/4,0,1/4), i* = (0,1/2,1/2). If α < α*(F_B), `F_B` gives payoff ≤ 1/2. If α ≥ α*(F_B) (> 1/(e²−1)), `F_A` = (i* = (1/4,0,3/4)) gives payoff < 3/2 − 3/4 = 3/4. The max-min is ≈ 0.5246. |
| `port_observation6` | **P**, λ = ln 2, a' = 0, a = 1. The share is `38 ln 2/65`; LHS = 1/10 > RHS = −71/65. **Lean:** `lean/RefuteP.lean`. |
| `port_lemma4` | **P**. `curvedImpl = {0, 1}` (the tie at α* goes to 1). `W(e 1) = 11/10` > sum `1 − 71/65 = −6/65`. |
| `port_lemma5`, `port_theorem2_a`, `port_theorem2_welfare_a` | **S**, λ = ln 2. `curvedImpl = {0}` (even uncapped), `CURat = 1`. `W₁ = 7 = OPT` via t = (0,1,0); `ALG = 48/7`. |
| `port_theorem4_a` | **S**, H = 16: R = (1, 8), K = 2 ≤ 4, and `7 > 2·2·1`. (Bucketing `Φ` instead also gives 2.) |
| `port_theorem5_a` | **S′** (`IsCostRangeSetting`, C = 4, L = 2), λ = ln 2. `CURat = 1` (at `α = 1/Φ₀`); `W₁ = 10 > 8`. |
| `port_theorem3_a`, `port_theorem7_a` | n = 2, ε = 1/2. On every two-action MLRP setting `CUR = OPT` (random check, 6522 instances, max gap 9e−16), so `0 < CUR ∧ (3/2)CUR ≤ OPT` is impossible. For Thm 3(a) (m = 2) this is `port_proposition7_a`. For Thm 7(a) (m = 3) it is `cor_two`'s `CUR = OPT` conjunct (S2). |
| `port_optimalContract_exists_b`, `port_proposition5_b/6_b/7_b/8_b` | **X2** (DRT Ex 2; `IsOrderedSetting`, MLRP, CDFP(1), m = 2, welfare 1 < 5/3). Every curved payoff is `≤ max(1, 5/3 − (4/3)/(e^{2λ}+e^λ)) < 5/3 = OPT = CUR`. |
| `port_lemma7_b` | **X2**. Any curved best response for a₂ pays `αφ(3) ≥ 4/3 + αφ(1) > 4/3` (α = 0 is not a best response). **Lean:** `lean/RefuteX2.lean`. |
| `port_proposition3` | **P3** (x = (0,1,2,3), sorted). The monotone `t = (0,0,5/7,5/7)` makes 1 a best response, so the RHS holds by DRT Prop 3. `Λ₁ = ∅`: the conditions reduce to `0.15r² − 0.085r + 0.015 ≤ 0`, discriminant −0.001775 < 0. A λ grid on [−8, 8] confirms. |
| `port_proposition5_a` | **E5** (`IsSetting`, c₀ = 0). `(0, 1/2, 0)` implements 1 with payoff 5/4 = max W, so it is optimal. A curved contract is `(0, a, b)`, `0 ≤ a ≤ b`; implementing 1 needs `a ≥ 1/2`, so payoff ≤ 1. Hence CUR ≤ 1 < 5/4. |
| `port_lemma7_a`, `port_proposition6_a`, `port_proposition8_a` | **T** (x = (0,1,1), tied top, allowed by DRT). Curved contracts are `β(0,1,1)`: the minimum payment is 1/10 vs the curved infimum 3/20, and `CUR = 3/5 < 13/20 = OPT`. MLRP, reachability, CDFP(1) and increasing welfare are all verified. |

**The five Lean refutations.** All are in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/C/lean/`. Each imports `CurvedContracts.Showcase`, compiles, and `#print axioms` shows only `propext, Classical.choice, Quot.sound`. Each constructs the instance and proves every hypothesis (`IsSetting` or `IsOrderedSetting`, MLRP, etc.):

| File | Theorem |
|---|---|
| `RefuteWp.lean` | `AuditC.port_observation2_false : ¬ port_observation2` |
| `RefuteO3.lean` | `AuditC.port_observation3_example_false` |
| `RefuteC4.lean` | `AuditC.port_corollary4_b_false` |
| `RefuteP.lean` | `AuditC.port_observation6_false` |
| `RefuteX2.lean` | `AuditC.port_lemma7_b_false` |

The orchestrator can reuse the model definitions (`mix`, `StdSimplex.single`, `exp (log 2 * n) = 2^n`) for the remaining refutations.

---

## 4. S suggestions (optional)

- **S1.** Lines 2487–2488 and 2511–2512 (`port_optimalLinear_exists_a`, `port_theorem1_a`): replace "numerical only, no exact certificate yet" with the exact certificates of §3. These are `F1`/`F3` for the first and `F_A`/`F_B` with split point `2/((e−1)(e+3))` for the second.
- **S2.** Lines 2628–2631 and 2655–2656 (`port_theorem3_a`, `port_theorem7_a` comments):
  - For Thm 3(a) (n = m = 2) the refutation can use `port_proposition7_a` directly (`IsMLRPSetting ⇒ IsOrderedSetting`, `card (Fin 2) = 2`).
  - For Thm 7(a) (m = 3), `cor_two` needs:
    - relabelling, if the zero-cost action is action 1;
    - deriving `0 < F_{2,last}` from MLRP plus `EveryOutcomeReachable`.
  - `cor_two`'s SUSPECT concerns only its non-attainment conjunct, not `CUR = OPT`.
- **S3.** Docstrings of `port_theorem3_b` and `port_theorem7_b`: consider noting the two points of §1.3. `∃M∀λ` would coincide with the sup port. With `∀λ∃M` the claim follows from DRT by rescaling, so it is weak.
- **S4.** Line 2445 (`port_lemma3_b` comment): consider adding that the witness does not rely on m = 3 (§1.5). This pre-empts an "artifact of `3 ≤ card O`" objection.
- **S5.** Lines 2707–2708 (`port_corollary6_a` OPEN comment): "rewards in `[1, H)`" should be "expected rewards in `[1, H)`".
- **S6.** The n = 2 refutations of Thm 3(a)/7(a) settle the stated claims but not the substantive n ≥ 3 question (main.tex Open question 1). If the user wants it tracked, that would be a separate claim. This is a user decision, not an encoding issue.
- **S7.** Line 2289 (`port_lemma1_a` comment): α' = ln 2 (s = 1) gives rational payments and an easier Lean refutation than α' = 1/2. Both refute the claim.

## Verdict

**SATISFIED.** E findings: none.
