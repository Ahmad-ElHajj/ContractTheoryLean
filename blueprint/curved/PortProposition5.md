# Blueprint: `PortProposition5` (port of DRT Proposition 5)

Lean file: `CurvedContracts/Results/PortProposition5.lean`. Source: DRT Prop 5; PORTING #43 (G2).
Stage B original: `proposition5` in `LinearContractTheory/Results/Proposition5.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_proposition5_a` | **false** | witness E5 (not MLRP): `CUR ≤ 1 < 5/4 ≤ OPT` | easy-medium |
| `port_proposition5_b` | **false** | witness X2: no curved contract attains `OPT = 5/3` | easy, given `PortExample2` |

## `port_proposition5_a`

### Statement

With two actions (`c_0 = 0`), if an optimal contract implements the costly action `1`, then
`CUR = OPT`.

```lean
def port_proposition5_a : Prop :=
  ∀ {O : Type} [Fintype O] (M : Model (Fin 2) O), IsSetting M → M.cost 0 = 0 →
    (∃ t, IsOptimalContract M t ∧ Implements M t 1) → CUR M = OPT M
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment (witness E5, the PAPER_ERRATA §5 instance, not MLRP: `OPT = 5/4`,
  `CUR ≤ MON = 1`);
- PORTING #43(a);
- C_round2's engine reproduces E5 (`MON = CUR = 1/2` in its normalization).

My re-check (python, `λ ∈ [−30, 30]`): the best curved payoff that implements action 1 is `1.0`.

**Mechanism.** DRT's optimal contract pays at the max-likelihood-ratio outcome (the middle one here).
Curved contracts are monotone and approach top-*reward* payments only.

### Witness E5 (exact)

- Outcomes `x = (0, 1, 2)` (`Fin 3`).
- Action 0: `(1/2, 0, 1/2)`, cost `0`. Action 1: `(0, 1/2, 1/2)`, cost `1/4`.
- `R = (1, 3/2)`, `W = (1, 5/4)`.

Hypotheses:
- `IsSetting`:
  - rewards `≥ 0`;
  - A1: `R_0 < R_1` and `c_0 < c_1`;
  - A2: `W_1 = 5/4 > 1` is the unique maximizer;
  - A3: `c_0 = 0`.
- `M.cost 0 = 0` ✓.
- **`∃ t` optimal implementing 1:**
  - Stage B `optimalContract_exists M hM` gives `a`, `t` with `IsOptimalContract t ∧ Implements t a`.
  - If `a = 0`, then `OPT = payoff t = profit t 0 ≤ R_0 = 1` (payment `≥ 0` by LL). But `OPT ≥ 5/4`
    (below). Contradiction. So `a = 1`.
  - This avoids computing `OPT` exactly.

**`OPT ≥ 5/4`.** Take `t₀ := Pi.single 1 (1/2)` (pay `1/2` at `x = 1`).
- Payments are `(0, 1/4)`, so utilities are `(0, 0)`, a tie.
- Profits are `(1, 5/4)`, so `Implements t₀ 1`, IR holds, and the payoff is `5/4`.
- Use `payoff_le_OPT`.

**`CUR ≤ 1`.** Let `α ≥ 0`, `λ`, and write `φ_k := φ_λ(k)`, with `0 = φ_0 < φ_1 < φ_2`.
`Φ = (φ_2/2, (φ_1 + φ_2)/2)`.
- If action 1 is implemented: BR against 0 gives `α(φ_1 + φ_2)/2 − 1/4 ≥ αφ_2/2`, so `αφ_1 ≥ 1/2`.
  Then the payment is `α(φ_1 + φ_2)/2 ≥ αφ_1 ≥ 1/2`, and the payoff is `≤ 3/2 − 1/2 = 1`.
- If action 0 is implemented: payoff `= 1 − αφ_2/2 ≤ 1`.

Hence `CUR ≤ 1` (`isLUB_CUR`; an implemented action exists by A3).

### Refutation

The claim gives `CUR = OPT`, but `CUR ≤ 1 < 5/4 ≤ OPT`.

### Lean route

1. Model `E5 : Model (Fin 2) (Fin 3)`. Build the laws with `simplexOfFun` (Prelims), as `Theorem7`
   does, or with `mix (1/2) (single 0) (single 2)` and `mix (1/2) (single 1) (single 2)`. Payment
   lemma: `E5.payment t 0 = (t 0 + t 2)/2`, `E5.payment t 1 = (t 1 + t 2)/2`.
2. `IsSetting E5`, by `fin_cases` and `norm_num`.
3. `OPT_E5_ge : 5/4 ≤ OPT E5`, via `implements_of_full_extraction` or a direct `Implements` proof.
4. `CUR_E5_le : CUR E5 ≤ 1`, via `curvedTransform_strictMono` and `curvedTransform_zero_right`.
5. Get the optimal contract from Stage B `optimalContract_exists`, and show the implemented action is
   `1`.

### Dependencies

- Stage B: `optimalContract_exists`; Prelims `simplexOfFun`, `payoff_le_OPT`, `exists_implements`,
  `payoff_eq`, `implements_of_full_extraction`.
- DefinitionTests: `curvedTransform_strictMono`, `curvedTransform_zero_right`, `isLUB_CUR`,
  `profit_curvedWage`, `agentUtility_curvedWage`.
- Stage C claims: none.

### Missing preliminaries

None, beyond the generic `payoff_le_of_forall_implements` (`PortTheorem5.md`).

### Difficulty

Easy-medium (about 100 lines, mostly the witness).

## `port_proposition5_b`

### Statement

With two actions, if an optimal contract implements action 1, some curved contract (`α ≥ 0`) is
optimal and implements 1.

```lean
def port_proposition5_b : Prop :=
  ∀ {O : Type} [Fintype O] (M : Model (Fin 2) O), IsSetting M → M.cost 0 = 0 →
    (∃ t, IsOptimalContract M t ∧ Implements M t 1) →
      ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam) ∧
        Implements M (curvedWage M α lam) 1
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment (X2); PORTING #43(b) and §5.2 item 6. All sources agree.

### Refutation

Witness X2 (`PortExample2.md`): `X2M`, `IsExample2 X2M`.

Hypotheses:
- `IsSetting` (`isSetting_ex2`);
- `X2M.cost 0 = 0`;
- `t := ![0, 4/3]` is optimal and implements 1. Stage B `example2` gives `Implements` and
  `payoff t = 5/3 = OPT`, and `t` is LL by `fin_cases; norm_num`.

The conclusion gives a curved contract with `payoff = OPT = 5/3`. That contradicts
`payoff_curvedWage_lt_ex2` (`< 5/3`).

### Dependencies

- `port_example2` (`PortExample2.lean`), or its exported lemmas.
- Stage B `example2`.

### Difficulty

Easy (about 15 lines).
