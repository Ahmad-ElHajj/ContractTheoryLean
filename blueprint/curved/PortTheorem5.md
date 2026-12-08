# Blueprint: `PortTheorem5` (port of DRT Theorem 5)

Lean file: `CurvedContracts/Results/PortTheorem5.lean`. Source: DRT Thm 5; PORTING #33 (G1).
Stage B original: `theorem5` in `LinearContractTheory/Results/Theorem5.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_theorem5_a` | **false** | witness S′ at `λ = ln 2`, `C = 4`, using the claim's own `L ≤ ⌈log₂ C⌉` | easy |
| `port_theorem5_b` | true | `theorem5` + `ALG ≤ CUR` | easy |

## `port_theorem5_a`

### Statement

If every cost lies in `[1, C)` (`IsCostRangeSetting`: nonnegative rewards, A1, A2, no A3), then for
every `λ`:
- `W_a ≤ 4L·CURat λ` for every `a`;
- `OPT ≤ 4L·CURat λ`;
- `L ≤ ⌈log₂ C⌉`,

where `L = costBuckets M`.

```lean
def port_theorem5_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (C : ℝ), IsCostRangeSetting M C →
    ∀ lam : ℝ,
      (∀ a, welfare M a ≤ 4 * costBuckets M * CURat M lam) ∧
        OPT M ≤ 4 * costBuckets M * CURat M lam ∧ costBuckets M ≤ ⌈Real.logb 2 C⌉₊
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment (S′, `C = 4`, `λ = ln 2`: `L = 2`, `CURat = 1`,
`W_1 = 10 > 8`); PORTING #33 (S′). All sources agree.

### Witness S′ (exact)

- Outcomes `x = (0, 12, 16)` (`Fin 3`).
- Action 0: `(7/8)δ₀ + (1/8)δ₁₆`, cost `1`. Action 1: `δ₁₂`, cost `2`.
- `R = (2, 12)`, `W = (1, 10)`.
- At `L₂ := ln 2`: `Φ_0 = (1/8)(2^16 − 1)/L₂ = 65535/(8L₂)` and `Φ_1 = (2^12 − 1)/L₂ = 4095/L₂`.
  So `Φ_0 > Φ_1`.

`IsCostRangeSetting S′ 4`:
- rewards `≥ 0`;
- A1: `R_0 = 2 < 12 = R_1` and `c_0 = 1 < 2 = c_1`;
- A2: action 1 (`W = 10`) is the unique welfare maximizer;
- costs `1, 2 ∈ [1, 4)`.

**`CURat S′ L₂ ≤ 1`.** For `α ≥ 0`:
- Action 1 is never a best response: `U_1 − U_0 = α(Φ_1 − Φ_0) − 1 < 0`.
- So either nothing is implemented (`payoff = sSup ∅ = 0`, `payoff_of_forall_not`), or action 0 is
  implemented.
- In the latter case, IR gives `αΦ_0 ≥ 1`, so `payoff = R_0 − αΦ_0 ≤ 2 − 1 = 1`.
- Hence `payoff ≤ 1`, and `CURat ≤ 1` (`isLUB_CURat`).

**`CURat ≥ 0`.** Every curved payoff is either `0` (refusal) or a profit. Simplest: `α = 1/Φ_0`
implements action 0 with payoff `1`, so `CURat ≥ 1`. Implementation holds because:
- utility of action 0 is `0`;
- utility of action 1 is `Φ_1/Φ_0 − 2 < 0`;
- so action 0 is the unique best response, and IR holds with equality.

Only `CURat ≥ 0` is needed.

### Refutation

The claim at `(S′, C = 4, L₂)`:
- third conjunct: `L ≤ ⌈log₂ 4⌉₊ = 2` (`Real.logb 2 4 = 2`, `Nat.ceil_natCast`);
- first conjunct at `a = 1`: `10 = W_1 ≤ 4L·CURat ≤ 4·2·1 = 8`, which is false.

No bucket computation is needed. (In fact `L = 2`.)

### Lean route

1. Witness model `S′ : Model (Fin 2) (Fin 3)`, built like `PM` in `audit/lean/C_C_RefuteP.lean`, with
   `mix (7/8) … (single 0) (single 2)` and `single 1`. Payment lemma, `expReward`, and
   `IsCostRangeSetting S′ 4`.
2. `expTransfer S′ (log 2)` via `curvedTransform_log_natCast` (DefinitionTests) or a local
   `exp (log 2 * n) = 2^n`.
3. `CURat S′ (log 2) ≤ 1` and `0 ≤ CURat S′ (log 2)`.
4. Specialize the claim and finish with `nlinarith`.

**Note on A3.** `IsCostRangeSetting` has no zero-cost action, so `exists_implements` is not
available, and the agent may refuse. Use `payoff_of_forall_not` for the refusal case and `payoff_eq`
otherwise.

### Dependencies

- Stage B Prelims: `payoff_eq`, `payoff_of_forall_not`.
- DefinitionTests: `isLUB_CURat`, `curvedTransform_log_natCast`, `agentUtility_curvedWage`,
  `profit_curvedWage`.
- No Stage C claims.

### Missing preliminaries

A generic bound for upper-bounding `CURat`, shared by several files:

```lean
theorem payoff_le_of_forall_implements [Fintype O] {M : Model A O} {t : O → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a, Implements M t a → M.profit t a ≤ B) : payoff M t ≤ B
```

Proof: by cases on `∃ a, Implements M t a`, then `payoff_eq` or `payoff_of_forall_not`. Stage B's
`Theorem3.ALG_le_of_forall_implements` is the linear analogue.

### Difficulty

Easy (about 90 lines including the witness).

## `port_theorem5_b`

### Statement

As (a), with `CUR`.

```lean
def port_theorem5_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (C : ℝ), IsCostRangeSetting M C →
    (∀ a, welfare M a ≤ 4 * costBuckets M * CUR M) ∧
      OPT M ≤ 4 * costBuckets M * CUR M ∧ costBuckets M ≤ ⌈Real.logb 2 C⌉₊
```

### Expected verdict: **true**

Sources: PORTING #33(b), "trivial". All agree.

### Proof

Stage B `theorem5 hM` gives `W_a ≤ 4L·ALG`, `OPT ≤ 4L·ALG` and `L ≤ ⌈log₂ C⌉`. Then
`ALG ≤ CUR` (`DefinitionTests.ALG_le_CUR`; no hypothesis needed). Multiply by `4L ≥ 0`.

### Dependencies

- Stage B: `theorem5`.
- DefinitionTests: `ALG_le_CUR`.

### Difficulty

Easy (about 8 lines).
