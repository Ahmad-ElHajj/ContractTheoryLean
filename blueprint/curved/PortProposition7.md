# Blueprint: `PortProposition7` (port of DRT Proposition 7, `m = 2` outcomes)

Lean file: `CurvedContracts/Results/PortProposition7.lean`. Source: DRT Prop 7; PORTING #46 (G2).
Stage B original: `proposition7` in `LinearContractTheory/Results/Proposition7.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_proposition7_a` | true | Stage B's optimal top-only contract equals a curved contract minus a constant; the constant vanishes as `λ → ∞` | easy-medium |
| `port_proposition7_b` | **false** | witness X2 (`m = 2`) | easy, given `PortExample2` |

## `port_proposition7_a`

### Statement

With exactly two outcomes, curved contracts are optimal in the limit: `CUR = OPT`.

```lean
def port_proposition7_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → Fintype.card O = 2 → CUR M = OPT M
```

### Expected verdict: **true**

Sources: PORTING #46(a): likely true. There is no MLRP hypothesis, and none is needed: with two
outcomes, curved contracts at a fixed `λ` are "constant + top-only". All sources agree.

### Proof

`CUR ≤ OPT` holds by `CUR_le_OPT hr`. For `≥`:
1. **The two outcomes.** `card O = 2` gives `l < h` with `univ = {l, h}` and `IsTop h`. Copy the
   opening of Stage B `proposition7`'s proof ("The two outcomes l < h"). `Monotone reward` gives
   `x_l ≤ x_h`.
2. **Degenerate case `x_l = x_h`.** Then every action has `R = x_l`, so by A1 (injective `R`) there is
   one action. It is `z`, with `c_z = 0`. So:
   - `OPT ≤ R_z`, since every payoff is at most the welfare `≤ R_z` (`OPT_le_max_of_welfare_le`);
   - `payoff(cw 0 λ) = R_z ≤ CUR`.
3. **Main case `x_l < x_h`.** Stage B `proposition7 hM hm` gives an optimal `t` with `PaysOnlyTop t`.
   So `t l = 0` (`l` is not top), hence `t = Pi.single h β` with `β := t h ≥ 0` (LL). Let `i` be
   implemented by `t` (`exists_implements`). Then `OPT = payoff t = profit t i`.

   Fix `λ > 0` and put `d := φ_λ(x_h) − φ_λ(x_l) > 0` (`curvedTransform_strictMono`) and
   `α := β/d ≥ 0`. Then:
   - `cw α λ = κ + t` pointwise, with `κ := αφ_λ(x_l) ≥ 0`. Check at `h`: `αφ(x_h) = κ + β`; at `l`:
     `αφ(x_l) = κ + 0`.
   - So `payment(cw α λ, b) = payment(t, b) + κ` for every `b` (`payment_const_add`, Prelims).
   - `Selected (cw α λ) i ↔ Selected t i` (Prelims `selected_iff_of_payment_eq_add`).
   - IR: `U_{cw}(i) = U_t(i) + κ ≥ 0`.
   - Hence `Implements (cw α λ) i`, and `payoff(cw α λ) = profit t i − κ = OPT − κ`.
4. **`κ → 0` as `λ → ∞`.**
   `κ = β·φ_λ(x_l)/(φ_λ(x_h) − φ_λ(x_l)) = β(e^{λx_l} − 1)/(e^{λx_h} − e^{λx_l}) ≤ β/(e^{λ(x_h − x_l)} − 1) ≤ β/(λ(x_h − x_l))`.
   The second inequality is `Real.add_one_le_exp`. So `CUR ≥ OPT − β/(λ(x_h − x_l))` for every
   `λ > 0`, hence `CUR ≥ OPT`.

   If `x_l = 0`, then `κ = 0`, and the curved contract equals `t` exactly.

This needs neither `tendsto_scaled_expTransfer` nor MLRP. The shift trick is exact for every `λ`.

### Lean route

About 80 lines.
- Two outcomes: follow Stage B `proposition7`'s opening.
- Contract equality: `funext j`, then the cases `j = l` or `j = h` (`Finset.mem_insert` on
  `univ = {l, h}`), then `field_simp`.
- `payment (fun j => κ + t j) b = κ + payment t b`: Prelims `payment_const_add`.
- `selected_iff_of_payment_eq_add` (Prelims), then `payoff_eq`.
- `κ` bound: for `λ > 0`, `curvedTransform_of_ne`. With `u := e^{λx_l} ≥ 1` and
  `w := e^{λx_h} = u·e^{λ(x_h−x_l)}`, we get `(u − 1)/(w − u) ≤ u/(w − u) = 1/(e^{λΔ} − 1)`.
- Finish with `le_of_forall_pos_lt_add`: given `η`, pick `λ := β/(η(x_h − x_l)) + 1`.

### Dependencies

- **Stage B:** `proposition7`; Prelims `payment_const_add`, `selected_iff_of_payment_eq_add`,
  `exists_implements`, `payoff_eq`, `OPT_le_max_of_welfare_le`.
- **DefinitionTests:** `CUR_le_OPT`, `payoff_le_CUR`, `curvedTransform_strictMono`,
  `curvedTransform_nonneg`, `curvedTransform_of_ne`.
- **Mathlib:** `Real.add_one_le_exp`, `Real.exp_add`.
- **Stage C claims:** none.

### Missing preliminaries

None; Prelims already has the constant-shift lemmas.

### Difficulty

Easy-medium (about 80 lines). The exact shift identity avoids all limits except the elementary
`κ ≤ β/(λΔ)`.

## `port_proposition7_b`

### Statement

With two outcomes, some curved contract (`α ≥ 0`) is optimal.

```lean
def port_proposition7_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → Fintype.card O = 2 →
      ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment (X2, `m = 2`); PORTING #46(b). All sources agree.

### Refutation

Witness X2 (`PortExample2.md`): `IsOrderedSetting X2M` and `Fintype.card (Fin 2) = 2`. The
conclusion gives a curved contract with `payoff = OPT = 5/3` (Stage B `example2`). That contradicts
`payoff_curvedWage_lt_ex2`.

### Dependencies

- `PortExample2` (exported lemmas, `X2M`);
- Stage B `example2`.

### Difficulty

Easy (about 10 lines).
