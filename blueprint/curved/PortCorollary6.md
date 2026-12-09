# Blueprint: `PortCorollary6` (port of DRT Corollary 6)

> **Status (final): proved.** This blueprint predates the proof; see the Lean file and `CURVED_FINDINGS.md` §4.

Lean file: `CurvedContracts/Results/PortCorollary6.lean`. Source: DRT Cor 6; PORTING #32 (G1).
Stage B original: `corollary6` in `LinearContractTheory/Results/Corollary6.lean`, an instance of the
Theorem 3 ladder.

| Claim | Verdict | What is known | Difficulty |
|---|---|---|---|
| `port_corollary6_a` | **open**, reduced to `n = 3` | `n ≤ 2`: trivial; **`n ≥ 4`: a construction from DRT's Thm 6 family (new, below)**; `n = 3`: no route known | deferred-hard (open at `n = 3`) |
| `port_corollary6_b` | **unclear**, open only at (`n = 3`, `λ > 0`) | `n ≠ 3`: as (a); `n = 3`, `λ ≤ 0`: the DRT ladder; `n = 3`, `λ > 0`: none | deferred-hard |

`n = ⌈log₂ H⌉` with `H > 1`, so `n ≥ 1` and `H ∈ (2^{n−1}, 2^n]`. The factor `n/2` is real division
(`↑n / 2`, checked with `#print`).

## `port_corollary6_a`

### Statement

For every `H > 1`, with `n = ⌈log₂ H⌉`, some MLRP setting with `n` actions and `n` outcomes and all
expected rewards in `[1, H)` has `0 < CUR` and `(n/2)·CUR ≤ OPT`.

```lean
def port_corollary6_a : Prop :=
  ∀ H : ℝ, 1 < H → ∀ n : ℕ, n = ⌈Real.logb 2 H⌉₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < CUR M ∧ (n / 2) * CUR M ≤ OPT M
```

### Expected verdict: **OPEN** (PORTING §5.3; the `-- OPEN` comment)

Sources:
- the `-- OPEN` comment: trivial for `n ≤ 2`; for `n ≥ 3` it needs an MLRP family with `n` outcomes,
  rewards in `[1, H)` and `OPT ≥ (n/2)·CUR`, "and none is known";
- PORTING #32: "open problem; DRT's Thm 6 MON family has 4 outcomes and its own reward range".

**New finding (this blueprint): the open part shrinks to `n = 3`.** The construction below handles
every `n ≥ 4`. It is a paper argument built only from proved Stage B bounds and exact transfer
lemmas, with parameters checked numerically for `n = 4…14`. It is not yet in Lean.
`mlrp_gap_upper` (`OPT ≤ (n − 1)·CUR`) does not refute the claim, since `n/2 ≤ n − 1` for `n ≥ 2`.
The verdict therefore stays **open** until `n = 3` is settled either way.

### Route for `n ≤ 2` (true, easy)

Stage B `corollary6 H hH n hn` gives `M` with:
- `IsMLRPSetting M`;
- rewards in `[1, H)`;
- `0 < ALG`.

Then `0 < ALG ≤ CUR` (`ALG_le_CUR`). For `n ≤ 2`, `n/2 ≤ 1`, so `(n/2)·CUR ≤ CUR ≤ OPT`
(`CUR_le_OPT hr`).

### Route for `n ≥ 4` (new construction; likely true)

Write `n = m + 3` with `m ≥ 1`. Start from DRT's Thm 6 model `Theorem6.model m P`, which has `n`
actions and **4** outcomes with rewards `(0, X, X + 1/2, X + 1)`, `X = q^{m+1}`. The parameters are:

```
q := 2 + 1/(2(n−2)),     δ := 1/(9 n²)
```

Stage B (`Theorem6`, all public) gives:
- `IsMLRPSetting` (`isMLRPSetting`);
- `MON ≤ 1 + 2nδ` (`MON_le`);
- `OPT ≥ 1 + (n−2)(1 − 1/q) + δ/2` (`OPT_ge`);
- expected rewards `rewFn k`: `q^k` for the ladder `k ≤ m`, `X + δ/2` for the mid action,
  `X + 1` for the top action.

All expected rewards lie in `[1, q^{n−2} + 1]`.

**Splitting outcome 1 into `g := n − 3` outcomes** (`g = 1` for `n = 4`, where nothing changes).
Define `split : Model (Fin n) (Fin n)` with:
- outcomes `0`, then a group `G = {1, …, g}`, then the mid outcome `g + 1` and the top outcome
  `g + 2`;
- rewards `0`, then `X + (i − (g−1)/2)·θ` for `i = 0, …, g−1`, then `X + 1/2` and `X + 1`. Here
  `θ > 0` is tiny (`(g−1)θ/2 < min(X, 1/2)`), so rewards are strictly increasing, and the group
  rewards average exactly to `X`;
- laws: every action spreads its outcome-1 mass **uniformly** over `G` (mass `w_a/g` each), and keeps
  its other masses;
- costs unchanged.

Then:
1. **Same expected rewards and costs:** `R_split(a) = R(a)`, since the group rewards average to `X`.
   So A1, A2 and A3 transfer verbatim, and the rewards stay in `[1, H)`.
2. **MLRP is preserved** (cross-multiplied form):
   - within `G` the likelihood ratio is constant, so equality holds;
   - between `G` and an outcome outside it, the inequality is the original one at outcome 1, scaled
     by `1/g`.
3. **Every outcome is reachable**: `G` is reached by every ladder action (`prob k > 0`).
   `StrictMono reward` holds by construction.
4. **`MON(split) ≤ MON(orig)`.** Merge a monotone LL contract `t` on `split` into
   `t'` on `orig`: `t'_1 := average of t on G`, other entries unchanged.
   - `t'` is LL and monotone: `t_0 ≤ min_G t ≤ avg ≤ max_G t ≤ t_{g+1}`.
   - `payment_split(t, a) = payment_orig(t', a)` for every `a`, because the masses are uniform on
     `G`.
   - Costs and expected rewards agree, so `payoff split t = payoff orig t'` (Prelims
     `payoff_congr`, which allows different outcome types).
5. **`OPT(split) ≥ OPT_ge`.** Lift `Theorem6.optContract = (0, 0, c_mid/δ, 0)` to `split` (pay on the
   mid outcome only). Payments agree, so `payoff_congr` gives the same payoff, which is the `OPT_ge`
   value (see the proof of `Theorem6.OPT_ge`).
6. **The ratio.** With `1 − 1/q = (2n−3)/(4n−7)`:

   `OPT − (n/2)·MON ≥ 1 + (n−2)(2n−3)/(4n−7) − (n/2)(1 + 2nδ) = (n−2)/(2(4n−7)) − n²δ ≥ 1/9 − 1/9 ≥ 0`,

   because `(n−2)/(2(4n−7)) ≥ 1/9` for `n ≥ 4`. So `(n/2)·CUR ≤ (n/2)·MON(split) ≤ OPT(split)`, by
   `CUR_le_MON`, since `StrictMono reward` gives `Monotone`.
7. **`0 < CUR`**: `CUR ≥ ALG ≥ payoff(linear 0) = R_0 = 1`, or `0 < MON`, hence `OPT > 0`, hence
   `ALG > 0` via `theorem2`.
8. **Reward range.** `q^{n−2} = 2^{n−2}(1 + 1/(4(n−2)))^{n−2} ≤ 2^{n−2}·e^{1/4} ≤ (4/3)·2^{n−2}`:
   - `Real.add_one_le_exp` gives `(1 + x)^k ≤ e^{kx}`;
   - `e^{1/4} ≤ 4/3` holds since `e < 2.72 < (4/3)^4`, from `Real.exp_one_lt_d9`.

   So `R ≤ q^{n−2} + 1 ≤ 2^{n−1} < H` for `n ≥ 3`. And `R ≥ rewFn 0 = 1`.

Numerical check (python): for `n = 4…14`, `q^{n−2} + 1 < 2^{n−1}` and
`OPT_ge − (n/2)·MON_le > 0` (margin `≥ 0.0035`).

### `n = 3`: no route known

We need `Model (Fin 3) (Fin 3)`, MLRP, rewards in `[1, H)` with `H` as small as `4⁺`, and
`OPT ≥ (3/2)·CUR`.
- The Thm 6 family with `m = 0` needs 4 outcomes; merging any two of them destroys the monotone gap.
- With a zero-reward outcome and `m = 3`, `rem_small_m_loss` (main.tex Remark 32) gives
  `CUR ≥ MON`. A witness then needs a 3×3 MLRP instance with `OPT/MON ≥ 3/2`, or `x_0 > 0` and a
  direct analysis of `CUR`.
- Auditor C's local search (C_round2 §5) found `OPT/CUR ≈ 1.70` at `n = m = 3` with `MON = OPT`, but
  with unknown reward ratios. A witness also needs `max R/min R < 4`, and a proof that bounds `CUR`
  over all `λ`.

**Say plainly: no route is known for `n = 3`.** Mark the claim **deferred (open)**. Provable partial
results, for a companion claim if the user wants one:
- `∀ H > 1, ⌈log₂ H⌉ ≠ 3 → …`.

### Dependencies

- **Stage B:**
  - `corollary6` (`n ≤ 2`);
  - `Theorem6.model`, `Theorem6.Params`, `isMLRPSetting`, `MON_le`, `OPT_ge`, `optContract`,
    `optContract_limitedLiability`, `bestResponse_optContract`, `expReward_eq`, `rewFn_*`,
    `costFn_*`, `law_weights`;
  - Prelims `payoff_congr`, `implements_congr`, `isLUB_MON`, `isLUB_OPT`.
- **DefinitionTests:** `ALG_le_CUR`, `CUR_le_OPT`, `CUR_le_MON`.
- **Stage C claims:** for `n = 3`, possibly `rem_small_m_loss` (`RemSmallMLoss.lean`).

### Missing preliminaries

- `splitOutcome` construction: a general "split one outcome uniformly into `g` outcomes with
  rewards averaging to the original" lemma package:
  - `expReward_split`;
  - `MLRP_split`;
  - `payoff_split_merge`;
  - `MON_split_le`.

  This is reusable and about 150 lines.
- `pow_le_of_add_one_le_exp`-style bound `(1 + x)^k ≤ exp (k * x)`: Mathlib
  `Real.add_one_le_exp` + `pow_le_pow_left₀`.

### Difficulty

**Deferred (open at `n = 3`).**
- The `n ≥ 4` part is hard but mechanical: about 400 lines, mostly the split model.
- The `n ≤ 2` part is easy.
- Risk: the split construction's MLRP proof for Fin-indexed groups (index arithmetic).

## `port_corollary6_b`

### Statement

For every curvature `λ` and every `H > 1`, with `n = ⌈log₂ H⌉`: some MLRP setting with rewards in
`[1, H)` has `0 < CURat λ` and `(n/2)·CURat λ ≤ OPT`.

```lean
def port_corollary6_b : Prop :=
  ∀ lam : ℝ, ∀ H : ℝ, 1 < H → ∀ n : ℕ, n = ⌈Real.logb 2 H⌉₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < CURat M lam ∧
        (n / 2) * CURat M lam ≤ OPT M
```

### Expected verdict: **unclear** (docstring; PORTING #32(b): "scaling is unavailable because `R` must stay in `[1, H)`")

**What is known:**

1. **Any witness of (a) for the same `(H, n)` is a witness of (b) for every `λ`.**
   - `CURat λ ≤ CUR` (`CURat_le_CUR`).
   - `CURat λ ≥ payoff(cw 0 λ) = R_z ≥ 1 > 0`: the zero contract implements the zero-cost action,
     whose `R ≥ 1`.

   So (b) holds for `n ≤ 2` (Stage B `corollary6` instance) and for `n ≥ 4` (the split construction
   above).
2. **`n = 3`, `λ ≤ 0`: true via the DRT ladder.** Stage B `corollary6`'s instance is
   `ladderModel 3 0 (δ = 1/2)`, a point-mass model with `x = (1, 2, 4)`, `ALG = 1`, `OPT ≥ 3/2`.
   For `λ ≤ 0`, `φ_λ` is concave with `φ_λ(0) = 0`, so `φ_λ(y)/y` is nonincreasing on `y > 0`. Then
   for `i ≥ 1`:
   - `ρ_λ := φ_λ(x_{i−1})/φ_λ(x_i) ≥ x_{i−1}/x_i`;
   - IC against `i − 1` gives
     `payoff ≤ x_i − (c_i − c_{i−1})/(1 − ρ_λ) ≤ x_i − (c_i − c_{i−1})/(1 − x_{i−1}/x_i) = 1`
     (`ladder_step`).

   For `i = 0`, `payoff ≤ x_0 = 1`. So `CURat ≤ 1 = ALG ≤ (2/3)·OPT`, and `CURat ≥ x_0 = 1 > 0`.
   *Lemma needed:* `φ_λ(y)/y` is antitone on `(0, ∞)` for `λ ≤ 0`. Equivalently, for `0 < y < y'`:
   `y'·φ_λ(y) ≥ y·φ_λ(y')`. This follows from concavity of `φ_λ` (`ConcaveOn` of `−exp` scaled)
   with `φ_λ(0) = 0`.
3. **`n = 3`, `λ > 0`: open.** For small `λ`, continuity at `0` makes the same ladder work (as in
   `PortTheorem3.md`). For large `λ`, the ladder's curved contracts approach the top-only contract and
   `CURat → OPT`. No 3-outcome instance is known.

**Verdict: unclear (open only at `n = 3`, `λ > 0`).** Mark **deferred** with (a).

### Dependencies

As for (a), plus:
- Stage B `Theorem3.ladderModel` facts (`ALG_ladderModel_eq_one`, `ladder_step`,
  `implements_top_ladderModel`);
- DefinitionTests `CURat_le_CUR`, `isLUB_CURat`.

### Difficulty

**Deferred (open at `n = 3`, `λ > 0`).** The other cases are medium once (a)'s `n ≥ 4` construction
exists.
