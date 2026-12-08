# Blueprint: `PortExample1` (port of DRT Example 1)

Lean file: `CurvedContracts/Results/PortExample1.lean`. Source: DRT Ex 1; PORTING #48 (G2).
Stage B original: `example1` in `LinearContractTheory/Results/Example1.lean`.

## `port_example1`

### Statement

In DRT's Example 1:
- `CUR = 231/80`, the welfare `R_{a₄} − c_{a₄}` of the top action;
- no curved contract (`α ≥ 0`) attains it;
- every curved contract making `a₃` (index `2`) a best response pays more than `112/55` for it.

```lean
def port_example1 : Prop :=
  ∀ M : Model (Fin 4) (Fin 6), IsExample1 M →
    CUR M = 231/80 ∧ (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) < 231/80) ∧
      ∀ α lam : ℝ, 0 ≤ α → M.BestResponse (curvedWage M α lam) 2 →
        112/55 < M.payment (curvedWage M α lam) 2
```

### Expected verdict: **true**

Sources: PORTING #48 (likely true; `CUR → 231/80` as `λ → ∞`, ≈ 2.8874999 at `λ ≈ 61`; never
attained; `a₃` is worth at most `4.9875 − 23/9`).

My re-check (python):
- the least curved payment for `a₃` over `λ ∈ [−30, 30]` is `≈ 2.706`;
- the top-action curved payoff at `λ = 10, 30, 60, 100` is `2.8233`, `2.88725`, `2.8875000`,
  `2.8875000`, approaching `231/80 = 2.8875`.

All sources agree.

### Data (from `IsExample1`)

- Rewards `x = (1, 11/10, 49/10, 5, 51/10, 52/10)`, costs `c = (0, 1, 2, 11/5)`.
- Action `i` puts `(3/8, 3/8, 1/4)` on outcomes `i, i+1, i+2`.
- Expected rewards `R = (161/80, 7/2, 399/80, 407/80)`, welfare `W = (161/80, 5/2, 239/80, 231/80)`.

`IsSetting`:
- rewards `> 0`;
- A1: `R` and `c` are both strictly increasing;
- A2: the unique welfare maximizer is index `2` (`239/80`);
- A3: `c_0 = 0`.

Recompute these from the payment formula. Stage B's `ex1_payment` and `ex1_R` are `private`, so
copy them.

### Proof

**Conjunct 3 (the payment for `a₃`).** Curved contracts with `α ≥ 0` are LL
(`limitedLiability_curvedWage`, rewards `≥ 0`) and **monotone**: `x` is monotone in the `Fin 6`
order, so `monotone_curvedWage` applies. Stage B `example1`'s last conjunct, with `Or.inl` for
monotone, gives `112/55 < payment` directly.

**Key bound: a curved contract making index `2` a best response pays at least `29/12`.** This is a
new and sharper bound. With `φ := φ_λ`, `r := e^{λ/10} > 0`, and `curvedTransform_add` ✓ (applied
three times):
- `t_2 = A`, with `A := αφ(49/10)`;
- `t_3 = A + B`, with `B := αe^{49λ/10}φ(1/10) ≥ 0`;
- `t_4 = A + B(1 + r)`;
- `t_5 = A + B(1 + r + r²)`.

The best-response conditions for index `2`:
- against index 3 (cost `11/5`): `(3/8)t_2 − (1/8)t_4 − (1/4)t_5 ≥ −1/5`, i.e.
  `B(3 + 3r + 2r²) ≤ 8/5`;
- against index 1 (cost `1`): `(1/8)t_3 + (1/4)t_4 − (3/8)t_1 ≥ 1`, i.e.
  `(3/8)A + B(3/8 + r/4) ≥ 1 + (3/8)t_1 ≥ 1`, since `t_1 = αφ(11/10) ≥ 0`.

The payment is `P = (3/8)t_2 + (3/8)t_3 + (1/4)t_4 = A + B(5/8 + r/4)`. From the second condition,
`A ≥ 8/3 − B(1 + 2r/3)`. So `P ≥ 8/3 − B(3/8 + 5r/12)`. From the first,
`B(3/8 + 5r/12) ≤ (9 + 10r)/(15(3 + 3r + 2r²)) ≤ 1/4`, since `4(9 + 10r) ≤ 15(3 + 3r + 2r²)`, i.e.
`0 ≤ 30r² + 5r + 9`. Hence **`P ≥ 8/3 − 1/4 = 29/12`**. The derivation holds for every `λ`,
including `λ = 0` (`r = 1`), with no case split. It is a `nlinarith` certificate once `A`, `B`, `r`
are named. Since `29/12 > 112/55`, this also reproves conjunct 3 without Stage B.

**Conjunct 2 (strict bound).** Let `α ≥ 0`, `λ`, and let `a` be implemented (A3 + LL).
- `a = 0`: `payoff ≤ W_0 = 161/80 < 231/80` (`profit_le_welfare`).
- `a = 1`: `payoff ≤ W_1 = 5/2 = 200/80 < 231/80`.
- `a = 2`: `payoff = R_2 − P ≤ 399/80 − 29/12 = 617/240 < 231/80 = 693/240`.
- `a = 3`: BR against `0` gives `P_3 − c_3 ≥ P_0 = αΦ_0(λ)`. Also `α > 0`, since at `α = 0`
  `U_3 = −11/5 < 0 = U_0`. And `Φ_0 > 0`, since all rewards are positive (`curvedTransform_pos`). So
  `P_3 > c_3`, and `payoff = R_3 − P_3 < W_3 = 231/80`.

**Conjunct 1 (`CUR = 231/80`).**
- `≤`: by conjunct 2 (`isLUB_CUR`).
- `≥`: use the top-limit approximation (`exists_bestResponse_curvedWage_payment_eq` ✓) with
  `a := 3`, `ℓ := 5` (the top outcome, `x_5 = 52/10`).
  - `hℓ`: `x_j < x_5` for `j ≠ 5`; `hℓpos`: `x_5 > 0`.
  - `hapos`: `F_{3,5} = 1/4 > 0`.
  - `hgap`: `F_{b,5} = 0 < 1/4` for `b ≠ 3`.
  - Take `V := c_3 = 11/5`. Then `hV` reads `(c_3 − c_b)/4 ≤ (11/5)(1/4 − 0)`, true since
    `c_b ≥ 0`.
  - For every `η > 0` this gives `α > 0`, `λ` with `3 ∈ BR` and payment `11/5 + η`. So
    `CUR ≥ payoff ≥ profit_3 = W_3 − η` (Prelims `profit_le_payoff`).

  Hence `CUR ≥ 231/80`. MLRP is not needed: the lemma only needs the strict top-mass gap.

### Lean route

1. Copy the private helpers of Stage B `Example1.lean` (`ex1_payment`, `ex1_R`), or reprove:
   `M.payment t a = (3/8) t a + (3/8) t (a+1) + (1/4) t (a+2)`, for `a = 0…3` via `fin_cases`.
2. `IsSetting M` (`fin_cases`, `norm_num`).
3. Lemma `payment_ge_of_bestResponse_two : 29/12 ≤ M.payment (curvedWage M α lam) 2`.
   - Name `A`, `B`, `r`, and rewrite with `curvedTransform_add` at
     `49/10 + k/10` (`k = 1, 2, 3`).
   - The facts `φ(2/10) = φ(1/10)(1 + r)` and `φ(3/10) = φ(1/10)(1 + r + r²)` also follow from
     `curvedTransform_add`.
   - Unfold the two best-response inequalities (`agentUtility_curvedWage`), then `nlinarith`.
4. Conjunct 2 by `fin_cases a`. Conjunct 1 via the top-limit lemma.

### Dependencies

- **Stage B:** `example1` (optional, for conjunct 3); Prelims `exists_implements`, `payoff_eq`,
  `profit_le_welfare`, `profit_le_payoff`.
- **DefinitionTests:** `limitedLiability_curvedWage`, `monotone_curvedWage`, `curvedTransform_pos`,
  `isLUB_CUR`, `payoff_le_CUR`, `payment_curvedWage`, `profit_curvedWage`.
- **Shared lemmas ✓:** `curvedTransform_add`, `exists_bestResponse_curvedWage_payment_eq`
  (`MlrpGap.md` appendix).
- **Stage C claims:** none.

### Missing preliminaries

None beyond the shared lemmas.

### Difficulty

Medium-hard (about 200 lines). Risks:
- the six-outcome numerics (`fin_cases` and `norm_num` on rationals);
- the `nlinarith` certificate for the `29/12` bound. It is linear in `A` once `B` and `r` are
  fixed, and the only nonlinear products are `B·r` and `B·r²`.
