# Review 2: refutations of the DRT ports (commits `6eeab97`, `68149a8`, `c9ea51e`)

Scope: the 30 theorems `X_verdict : ¬ X` among the `port_*` claims (`grep -n "_verdict : ¬"`, restricted to the files and claims in the brief). For each one: does the refutation defeat the intended mathematics, or only the encoding?

## Result

**No ENCODING-FAULT.** 27 ACCEPT, 3 ACCEPT-DEGENERATE. No claim needs reopening.

The three degenerate refutations all rest on one boundary configuration: **tied top rewards** `x = (0, 1, 1)`. `IsOrderedSetting` allows this (`Monotone`, not `StrictMono`), and so does DRT §2. For all three, the `StrictMono` companion is **proved** in the current tree, so no non-degenerate witness exists.

## Verdicts

| Claim | Verdict | Reason |
|---|---|---|
| `port_linearShare_le_one_wlog_a` | **ACCEPT** | CC (main.tex Ex. 36) at `λ₀ = −3 ln 2`: `Φ·ln 2 = (1365/16384, 21/64)`. The share `α* = 8192 ln 2/4011 ≈ 1.416` ties the agent, and the principal takes `A` with profit `254/191`. Every `α ∈ [0,1]`, at any `λ`, earns `< 254/191`: IC for `A` forces `αΦ_A(3 − e^{2λ}) ≥ 2`, impossible for `λ ≤ λ₀`, and `> 128/191` otherwise. A generic instance; no ties are exploited. |
| `port_linearShare_le_one_wlog_b` | **ACCEPT** | Same bound, uniform in `λ`: every capped contract earns `< 254/191 ≤ CUR`, so no capped contract attains `CUR`. "α ≤ 1 w.l.o.g." fails substantively: an uncapped contract strictly beats every capped one. |
| `port_lemma1_a` | **ACCEPT** | main.tex Ex. 35 (`y = (1,2,3)`, `c = (0, 3/10, 3/2)`) at `λ = log 3`, lines `s(2,8,26) − c`. At `s = 3/50` the lines are `(3/25, 9/50, 3/50)`, so action 1 is the unique top. At `s = 1/10` (`α' = log 3/10 ≤ 1`) they are `(1/5, 1/2, 11/10)`, so action 2 is the unique top. Welfare drops `17/10 → 3/2`. Strict envelopes, so the witness is generic. |
| `port_corollary1` | **ACCEPT** | Same model, `i = 1`, `α = log 3/15`. Lines `(2/15, 7/30, 7/30)`: actions 1 and 2 tie, and the principal keeps 1 (`W = 17/10 > 3/2`). `minShareCurved (e 2) = log 3/15 = α`, so `α < α_{e 2}` fails. The tie is in the quantified `α`, at a breakpoint that every instance has, and not in the instance data. The instance is generic: perturbing `c` keeps the failure. This is the mechanism review 1 accepted for `port_lemma2`. |
| `port_corollary2_a` | **ACCEPT** | Same model at `λ = log 3`: `curvedImpl = {0,1,2}`, each action the strict best response at some `α ∈ [0,1]` (`s = 0, 3/50, 1/10`). Welfare along the `Φ`-enumeration is `1, 17/10, 3/2`. |
| `port_lemma3_b` | **ACCEPT** | Witness E: `x = (0,1,2)`, `R = (1/2, 1)`, `c = (0, 1/10)`, `λ = log 4`, `T = Φ` under `F^A = ((3/4,0,1/4), δ₁)`, so `T·log 4 = (15/4, 3)`. Since `T₀ > T₁` and `c₀ < c₁`, every affine-curved contract implements action 0 and earns `≤ 1/2` under every `T`-compatible `F`. The linear `1/5` ties the agent (`1/10` each) and earns `4/5` under every `R`-compatible `F`. All of A1–A4 hold. `m = 3` makes the `T`-compatible set a singleton, but the argument uses only `(R, T, c)`, so it survives extra outcomes. |
| `port_theorem1_a` | **ACCEPT** | Witness E, reading A, at `λ = log 4`. The worst case of the linear `1/5` is `≥ 4/5`. Under `F^A`, every curved `(β, log 4)` earns `1/2 − βT₀ ≤ 1/2`. The `∃`-form avoids the vacuity flagged in PORTING. Refuting at one `λ` is the documented fixed-`λ` convention. |
| `port_theorem1_b` | **ACCEPT** | Witness E, reading B. Every curved contract earns `1/2 − βT₀` under every compatible `F`, so `α = 0` genuinely satisfies `IsOptimalCurvedAt`, and its worst case is `≤ 1/2 < 4/5`. Not vacuous: the optimal `α` exists and is used. |
| `port_optimalLinear_exists_a` | **ACCEPT** | Witness E, reading A, at `λ = log 4`. Under `F^A` the only optimal share is `0`. Under `F^B = ((1/2,1/2,0), δ₁)`, `Φ·log 4 = (3/2, 3)` and the share `log 4/15` ties the agent (`1/10` each) and earns `4/5 > 1/2`. No share is optimal under both laws. |
| `port_lemma4` | **ACCEPT** | P at `ln 2`: `Φ·ln 2 = (15/4, 7)` and `α_{0,1} = 38 ln 2/65`. `R₁ − α_{0,1}Φ₁ = −71/65`, so the sum is `−6/65 < 11/10 = W_{e 1}`. `chainShare 0 = 0/Φ₀` with `Φ₀ ≠ 0`, and `1 − 1 = 0` is the intended index, so no junk value is involved. Both profits at the breakpoint are negative (`−31/26` at action 0), so the mechanism is "`R − αΦ < 0` at `α ≤ 1`" and not the tie-break. |
| `port_lemma5` | **ACCEPT** | S₄: `x = (0,7,16)`, `R = (1,7)`, `c = (0,1/2)`. `Φ·ln 2 = (65535/16, 127)`, so action 1 is never a curved best response at `ln 2` and `curvedImpl = {0}`. `N_λ − 1 = 0` is a genuine index (`N_λ = 1`), not truncation. Top welfare `1 < 13/2`. Generic. |
| `port_theorem2_a` | **ACCEPT** | S₄: `N_λ · CURat ≤ 1·1`, while `OPT ≥ 13/2`, via the bonus `1/2` at `x = 7`, a full-extraction contract under A3, with no refusal involved. |
| `port_theorem2_welfare_a` | **ACCEPT** | S₄: `W₁ = 13/2 > 1 ≥ N_λ · CURat`. |
| `port_theorem4_a` | **ACCEPT** | S₄ with `H = 8`: `R ∈ [1, 8)`, `K = 2` (buckets 0 and 2). The proof uses the claim's own `K ≤ ⌈log₂ 8⌉ = 3`, which suffices since `13/2 > 6`. The true `K = 2` gives `13/2 > 4` directly. |
| `port_theorem5_a` | **ACCEPT** | S′: `x = (0,12,16)`, `R = (2,12)`, `c = (1,2)`, `C = 4`, `L = 2`, `Φ·ln 2 = (65535/8, 4095)`, `W₁ = 10 > 8 ≥ 4L·CURat`. **The refusal value is not what makes it false** (checked; see below). |
| `port_proposition3` | **ACCEPT** | P3: `t = (0,0,5/7,5/7)` gives utilities `(0, 0, −17/140)`, so action 1 is a monotone best response. With `r = e^λ` and `s = αφ_λ(1)`, the constraints `s(7r−3) ≥ 5` and `s(3r²−r) ≤ 1/2` need `30r² − 17r + 3 ≤ 0`, whose discriminant is `−71`. So `Λ₁ = ∅`, even for weak best response. `IsSetting` and sorted rewards hold; the robust mechanism is geometric increments. |
| `port_proposition5_a` | **ACCEPT** | E5 (the PAPER_ERRATA §5 *debt-contract* instance; DRT Prop 5 itself holds there): `OPT ≥ 5/4` by paying `1/2` at `x = 1`, the max-likelihood-ratio outcome. A curved best response for action 1 needs `αφ(1) ≥ 1/2`, so it pays `≥ 1/2`, and `CUR ≤ 1`. The hypothesis "an optimal contract implements `a₂`" is derived, not assumed: an optimal contract implementing `a₁` would earn `≤ 1`. Not MLRP, but DRT Prop 5 has no MLRP hypothesis; the MLRP analogue is main.tex Cor two. |
| `port_proposition5_b` | **ACCEPT** | X2 (DRT Ex. 2, `x = (1,3)`): a curved best response for `a₂` has `α > 0`, pays `αφ(1) > 0` on `x = 1` and earns `< 5/3 = OPT`. Non-attainment is structural (the curved family is not closed), on DRT's own example. |
| `port_proposition6_a` | **ACCEPT-DEGENERATE** (tied top rewards) | T: `x = (0,1,1)`, `F = ((1/2,1/4,1/4), (1/4,1/4,1/2))`, `c = (0, 1/20)`, MLRP. Curved contracts pay one `β` on both top outcomes, so `CUR ≤ 3/5 < 13/20 ≤ OPT` (bonus `1/5` on the last outcome). CDFP is genuinely true, not vacuous, for two actions with distinct costs. No non-degenerate witness: `port_proposition6_a_strict` (`StrictMono`) is **proved**. |
| `port_proposition6_b` | **ACCEPT** | X2: MLRP, `IsOrderedSetting`, CDFP for `a₂`, and `(0, 4/3)` optimal; every curved contract earns `< 5/3`. |
| `port_proposition7_b` | **ACCEPT** | X2 (`m = 2`): as above. |
| `port_proposition8_a` | **ACCEPT-DEGENERATE** (tied top rewards) | T: welfare `1/2 < 7/10` increases with cost; `CUR ≤ 3/5 < 13/20 ≤ OPT`. No non-degenerate witness: `port_proposition8_a_strict` is **proved**. |
| `port_proposition8_b` | **ACCEPT** | X2: welfare `1 < 5/3`, MLRP; every curved contract earns `< 5/3`. |
| `port_optimalContract_exists_b` | **ACCEPT** | X2: `CUR ≥ 5/3` (curved contracts approach `(0, 4/3)`) while every curved contract earns `< 5/3`, so `CUR` is not attained. Only the attainment conjunct is used; the `sInf` conjunct plays no role. |
| `port_theorem3_a` | **ACCEPT** | Proved `mlrp_gap_upper` (`OPT ≤ (n−1)·CUR` on every MLRP setting with `n ≥ 2`). At `n = 3`, `ε = 1/2`, the claim needs `(5/2)·CUR ≤ OPT ≤ 2·CUR` with `CUR > 0`, which is impossible. The claim's own `0 < CUR` rules out the trivial case. (The `EXPECTED FALSE` comment mentions `n = 2` via `cor_two`; the proof uses `n = 3`. Both are valid.) |
| `port_theorem3_a_ge3` | **ACCEPT** | Same proof at `n = 3`. |
| `port_theorem7_a` | **ACCEPT** | Same proof (`m = 3` outcomes is a special case of `mlrp_gap_upper`). |
| `port_theorem7_a_ge3` | **ACCEPT** | Same. |
| `port_lemma7_a` | **ACCEPT-DEGENERATE** (tied top rewards) | T: the min payment for `a₂` is `≤ 1/10` (top-only bonus `1/5`), while every curved best response pays `(3/4)β ≥ 3/20`. The `sInf` is over a nonempty set (`α = 1/5, λ = 0`) bounded below, so it is not junk. No non-degenerate witness: `port_lemma7_a_strict` is **proved**. |
| `port_lemma7_b` | **ACCEPT** | X2: the min payment `4/3` (by `(0, 4/3)`) is never attained, because a curved best response pays `αφ(3) ≥ 4/3 + αφ(1) > 4/3`. |

## `port_theorem5_a` and the refusal value (checked)

S′ has no zero-cost action, so a contract can be refused, and `payoff` is then `sSup ∅ = 0`. The refutation uses `CURat ≤ 1` and `CURat ≥ 0`. I checked both.

- **`CURat ≤ 1`** (`CURat_Sp_le`).
  - A curved contract that is accepted implements action 0, because action 1 is never a best response. Its profit is `≤ R₀ − c₀ = 1` by IR.
  - A refused contract contributes the refusal value 0.
  - So the bound holds for *any* refusal value `v ≤ 1`. It also holds if refused contracts are dropped from the supremum. `v = 0` is DRT's outside-option convention anyway.
- **`CURat ≥ 0`** (`CURat_Sp_nonneg`).
  - This one does use the junk value: the witness `α = 0` is refused.
  - It is not load-bearing. `L ≥ 0`, so `CURat < 0` would make `4L·CURat ≤ 0 < 10` anyway.
  - It is also true without junk. I machine-checked (`Thm5Robust.lean`) that `α = 8 ln 2/65535` makes action 0 a best response with `αΦ₀ = c₀ = 1` exactly, so participation binds and the contract is *accepted*, with utilities `(0, −6554/4369)` and profit 1.
  - So `CURat = 1` is attained by a non-refused contract.

The author's argument is correct: the falsity of `W₁ = 10 > 8 ≥ 4L·CURat` does not depend on how refusal is paid.

## Checks applied to all 30

- **Kernel status.** Each verdict has type `¬ X` and depends only on `propext`, `Classical.choice`, `Quot.sound`, checked against the built modules (`Ax.lean`). The same holds for the companions `port_proposition6_a_strict`, `port_proposition8_a_strict`, `port_lemma7_a_strict` and `mlrp_gap_upper`, all proved. The 22 port files contain no `sorry`. They are committed: `git status` shows none of them modified.
- **Hypotheses.** Every witness type is inhabited, and every hypothesis is discharged by a proof term:
  - `IsSetting` (A1–A3), `IsOrderedSetting` (with reachability), `MLRP`, `IsMLRPSetting`;
  - `IsCostRangeSetting` (`C = 4`), `IsAmbiguous` (A1–A4, `3 ≤ m`, injective rewards), `IsAmbiguousAt`;
  - `CDFP`, `WeaklyImplementable`, `IsCurvedImplEnum`, and the optimal-contract existence premises.

  In Prop 5(a) and Prop 6(a), the existential premise is obtained from `optimalContract_exists`, not assumed.
- **Junk values.**
  - `sSup`/`sInf` (`payoff`, `CURat`, `CUR`, `OPT`, `worstCase`, `worstCaseAt`, `minShareCurved`, the Lemma 7 infimum) are evaluated on nonempty, bounded sets. Every model except S′ has a zero-cost action, so the agent never refuses; S′ is discussed above.
  - Divisions: `indiffShareCurved` and `chainShareCurved` denominators are `13/(4 ln 2)`, `18/log 3` and `Φ₀ > 0`, all nonzero.
  - `log`: only `log 2`, `log 3`, `log 4`, `logb 2 4`, `logb 2 8` occur.
  - `ℕ` subtraction: only `1 − 1 = 0` and `i − 1` at `i = 1`, both intended indices.
- **Numerics.** I recomputed every witness in exact arithmetic (`spot.py`, `fractions`, with `e^{λx} ∈ {2^x, 3^x, 4^x, 2^{−3x}}` symbolic); every figure in the table matches.

## Notes for the orchestrator

1. **The three tied-top refutations are one fact used three times** (`port_lemma7_a`, `port_proposition6_a`, `port_proposition8_a`): curved contracts are functions of the reward, so they cannot separate outcomes with equal rewards. The repaired `_strict` claims are proved; nothing further is needed.
2. **The six attainment ports are refuted on DRT's own Example 2.** These are `port_proposition5_b`, `port_proposition6_b`, `port_proposition7_b`, `port_proposition8_b`, `port_lemma7_b` and `port_optimalContract_exists_b`. They fail because the curved family is not closed: the optimum sits at `λ → ∞`. I rate them ACCEPT, not degenerate: X2 is an open-condition instance (the low action has support on a positive, non-top reward), not a boundary case.
3. **`port_proposition5_a` reads Prop 5 as `CUR = OPT` without MLRP.** It fails because curved contracts are monotone and E5's best outcome to pay is not the top one. Even `MON = 1 < OPT` there. This is a correct refutation of the stated port. A reader who wants the "curved analogue" of Prop 5 should look at main.tex Cor two (MLRP).
4. **Stale comments.** These do not affect validity; only the comments and the proofs disagree.
   - `port_theorem3_a`'s `EXPECTED FALSE` comment describes the `n = 2`/`cor_two` route; the proof uses `n = 3` via `mlrp_gap_upper`.
   - `port_lemma3_b` and `port_theorem1_b` cite witness S in their comment and use witness E in the proof. The proofs say so.

## Scratch files

All in `/tmp/claude-1000/s/632937414102/scratchpad/curved/review2/`:

- `Ax.lean`: the types and axioms of the 30 verdicts and the 4 companions.
- `Thm5Robust.lean`: S′ has an accepted curved contract with profit 1, so the refutation is independent of the refusal value.
- `spot.py`: the exact recomputation.

Both Lean files compile without errors or `sorry`. I edited no project file for part 1.
