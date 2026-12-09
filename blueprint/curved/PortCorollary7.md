# Blueprint: `PortCorollary7` (port of DRT Corollary 7)

> **Status (final): proved.** This blueprint predates the proof; see the Lean file and `CURVED_FINDINGS.md` §4.

Lean file: `CurvedContracts/Results/PortCorollary7.lean`. Source: DRT Cor 7; PORTING #34 (G1).
Stage B original: `corollary7` in `LinearContractTheory/Results/Corollary7.lean`: Thm 3's ladder with
`δ = 1/2` and every cost shifted by `+1` (no A3).

| Claim | Verdict | What is known | Difficulty |
|---|---|---|---|
| `port_corollary7_a` | **open** | `n = 3`: true (Stage B instance); `n ≥ 4`: no route; the obvious Thm 6 adaptation falls short by a factor of about 2 | deferred |
| `port_corollary7_b` | **unclear** | `n = 3`: true for every `λ` (new `λ`-dependent point-mass instance, below); `n ≥ 4`: open | deferred |

Here `n = ⌊log₂(2C)⌋ ≥ 3`, so `C ∈ [2^{n−1}, 2^n)`. The factor `(n − 1)/2` is real (`(↑n − 1)/2`,
checked with `#print`).

## `port_corollary7_a`

### Statement

For every `C > 1` with `log₂(2C) ≥ 3` and `n = ⌊log₂(2C)⌋`, some setting with `n` actions and `n`
outcomes has: all costs in `[1, C)` (`IsCostRangeSetting`: A1, A2, no A3); strictly increasing
rewards; every outcome reachable; MLRP; `0 < CUR`; and `((n − 1)/2)·CUR ≤ OPT`.

```lean
def port_corollary7_a : Prop :=
  ∀ C : ℝ, 1 < C → 3 ≤ Real.logb 2 (2 * C) → ∀ n : ℕ, n = ⌊Real.logb 2 (2 * C)⌋₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CUR M ∧ ((n - 1) / 2) * CUR M ≤ OPT M
```

### Expected verdict: **OPEN** (the `-- OPEN` comment; PORTING #34(a), §5.3, an instance of main.tex Q1)

All sources agree: trivial for `n = 3`, open for `n ≥ 4`.

### Route for `n = 3` (true, easy)

Take Stage B `corollary7 C hC₁ hC n hn`. It gives `M` with the structural conjuncts and
`0 < ALG M`. Then:
- `0 < ALG ≤ CUR` (`ALG_le_CUR`, no hypothesis);
- `((3 − 1)/2)·CUR = CUR ≤ OPT` (`CUR_le_OPT hr`; it needs only nonnegative rewards, not A3).

The proof splits `n = 3` from `n ≥ 4`, and only `n = 3` is closed.

### `n ≥ 4`: no route known

The natural candidate is DRT's Thm 6 family (`MON`-gap, about `n − 1`), adapted to `[1, C)` by a cost
shift `+1`, as DRT do for Cor 7. Analysis:
- **Shifted costs.** Agent utilities drop by `1` uniformly. So `MON_shift ≤ MON` (implementation is
  unchanged where IR still holds, otherwise refusal gives `0`), and `OPT_shift ≥ OPT − 1` (pay
  `t + 1`).
- **Requirement.** We need `((n−1)/2)·MON ≤ OPT − 1`. With `OPT ≥ 1 + (n−2)(1 − 1/q)` and
  `MON ≈ 1`, this needs `(n−2)(1 − 1/q) ≥ (n−1)/2`, i.e. `q ≳ 2(1 + 1/(n−3))`. Then the top cost
  `q^{n−2} ≈ e·2^{n−2}` exceeds `C ≥ 2^{n−1}`.
- **Scaling rewards and costs by `s` before the shift.** This helps only if `s ≥ 2`, which pushes the
  top cost to about `2^{n−1}` or above. It fails for `C` near `2^{n−1}`.

So the obvious adaptation misses by a constant factor. Together with the split construction of
`PortCorollary6.md`, this suggests the problem is genuinely about `n ≥ 4` cost ladders. **No route is
known.** Mark **deferred (open)**.

### Dependencies

- Stage B: `corollary7` (`n = 3`), `Theorem6` (for the analysis only).
- DefinitionTests: `ALG_le_CUR`, `CUR_le_OPT`.

### Difficulty

**Deferred (open for `n ≥ 4`).** The `n = 3` part is easy (about 15 lines).

## `port_corollary7_b`

### Statement

As (a), at a fixed curvature `λ` (`CURat M λ` in place of `CUR M`).

```lean
def port_corollary7_b : Prop :=
  ∀ lam : ℝ, ∀ C : ℝ, 1 < C → 3 ≤ Real.logb 2 (2 * C) → ∀ n : ℕ,
    n = ⌊Real.logb 2 (2 * C)⌋₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CURat M lam ∧ ((n - 1) / 2) * CURat M lam ≤ OPT M
```

### Expected verdict: **unclear** (docstring; PORTING #34(b))

**`n = 3` (true for every `λ`; new).** The factor is `(3 − 1)/2 = 1`, and `CURat ≤ CUR ≤ OPT`
always (nonnegative rewards). Only `0 < CURat M λ` is needed. Stage B's instance (the shifted ladder)
can have `CURat = 0` for `λ ≪ 0`, since its payments saturate. So use a **`λ`-dependent point-mass
instance**:
- `M := Theorem3.pointMassModel x c` with `x = (2, 2 + τ, 2 + 2τ)` and `c = (1, 2, 3)`. Here
  `C ≥ 4`, so the costs lie in `[1, C)`.
- `τ ∈ (0, 1/2)` is chosen so that `e^{2λ}·φ_λ(2τ) ≤ φ_λ(2)`.
  - Such `τ` exists because `φ_λ(τ) → 0` as `τ → 0`: `curvedTransform λ` is continuous, with
    `φ_λ(0) = 0`.
  - Use `Filter.Eventually.exists` on `𝓝[>] 0`.

Checks:
- `IsCostRangeSetting M C`:
  - rewards `≥ 0`;
  - A1 by `noDominatedActions_of_strictMono`;
  - A2: welfare `(1, τ, 2τ − 1)` has the unique maximizer `0` for `τ < 1`;
  - costs in `[1, C)`.
- `StrictMono reward`, reachability and MLRP (`mlrp_pointMassModel`, costs strictly increasing):
  Stage B `Theorem3` point-mass lemmas.
- `0 < CURat M λ`, with `α := 1/φ_λ(2) > 0`:
  - **Utilities.** `U_0 = 0`, and for `b ≥ 1`,
    `U_b = φ_λ(2 + bτ)/φ_λ(2) − c_b = 1 + e^{2λ}φ_λ(bτ)/φ_λ(2) − c_b`, by `curvedTransform_add` ✓.
    Hence `U_1 ≤ 1 + 1 − 2 = 0` and `U_2 ≤ 1 + 1 − 3 < 0` (`φ_λ(2τ) ≥ φ_λ(τ)`).
  - So action 0 is a best response with `U_0 = 0`.
  - The principal's selection among the best responses (`exists_selected`) has utility `0`, so it
    participates and is implemented.
  - Its profit is at least `profit_0 = R_0 − 1 = 1` (Selected).
  - Hence `payoff ≥ 1 > 0`, and `CURat ≥ 1`.
- No A3, so do not use `exists_implements`. Use atlas `exists_selected` plus IR from the tie.

**`n ≥ 4`: open**, as for (a). Any witness of (a) for `n ≥ 4` would also give (b) whenever its
`CURat λ > 0`.

**Verdict: unclear (true at `n = 3`; open for `n ≥ 4`).** Mark **deferred**.

### Dependencies

- Stage B: `Theorem3.pointMassModel`, `noDominatedActions_of_strictMono`,
  `uniqueWelfareMaximizer_of_strictMono` (not applicable directly, since welfare is not monotone here;
  prove A2 by hand), `mlrp_pointMassModel`, `everyOutcomeReachable_pointMassModel`,
  `payment_pointMassModel`.
- atlas: `Model.exists_selected`.
- DefinitionTests: `CURat_le_CUR`, `CUR_le_OPT`, `isLUB_CURat`.

### Missing preliminaries

- `curvedTransform_add` ✓ (`MlrpGap.md` appendix).
- `continuous_curvedTransform (lam) : Continuous (curvedTransform lam)`: an `if` on `lam`, then
  `continuous_id` or `(Real.continuous_exp.comp …).sub … |>.div_const`.
- Without A3:
  ```lean
  theorem profit_le_payoff_of_bestResponse_participates [Finite A] [Fintype O] {M : Model A O}
      {t : O → ℝ} {a : A} (hbr : M.BestResponse t a) (hp : M.Participates 0 t a) :
      M.profit t a ≤ payoff M t
  ```
  Proof: `exists_selected` gives `d`; `U_d = U_a ≥ 0`, so `Implements t d`; then
  `Implements.profit_le_payoff`.

### Difficulty

**Deferred (open for `n ≥ 4`).** The `n = 3` part is medium (about 120 lines).
