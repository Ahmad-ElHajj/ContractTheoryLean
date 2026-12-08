# Blueprint: `PortProposition8` (port of DRT Proposition 8)

Lean file: `CurvedContracts/Results/PortProposition8.lean`. Source: DRT Prop 8; PORTING #47 (G2). Also
contains the variant `port_proposition8_a_strict` (fix pass 2). Stage B original: `proposition8` in
`LinearContractTheory/Results/Proposition8.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_proposition8_a` | **false** | witness T: `CUR ≤ 3/5 < 13/20 ≤ OPT` | easy, given the T module |
| `port_proposition8_a_strict` | **true** | Stage B's top-only optimal contract; the implemented action is the costliest in its tie set; strict perturbation `β + η` | medium-hard |
| `port_proposition8_b` | **false** | witness X2 | easy, given `PortExample2` |

## `port_proposition8_a`

### Statement

Under MLRP, if welfare strictly increases with cost, then `CUR = OPT`.

```lean
def port_proposition8_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') → CUR M = OPT M
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment (witness T: welfare `1/2 < 7/10`, `CUR = 3/5 < 13/20 = OPT`);
- PORTING #47(a).

All sources agree.

### Refutation

Witness T (`PortLemma7.md`): `IsOrderedSetting` and `MLRP`. Welfare increases with cost: the only
pair with `c_a < c_{a'}` is `(0, 1)`, and `1/2 < 7/10`. Then `CUR ≤ 3/5` (`CUR_T_le`) and
`13/20 ≤ OPT` (`OPT_T_ge`), which contradicts `CUR = OPT`.

### Dependencies, difficulty

The T module. Easy (about 15 lines).

## `port_proposition8_a_strict`

### Statement

As `port_proposition8_a`, plus `StrictMono M.reward`.

```lean
def port_proposition8_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') → CUR M = OPT M
```

### Expected verdict: **true**

Sources:
- the docstring: "true (likely)";
- C_round2 §4: a sketch, and 5,614 instances with worst gap `5e-13`;
- D_round2: a sketch;
- E_round2: true; 524 settings, worst relative gap `1.4e-3` at the largest curvature tried.

All sources agree.

### Proof

`CUR ≤ OPT` (`CUR_le_OPT`). For `≥`, fix `η > 0` and show `CUR ≥ OPT − 2η` (this suffices).
1. **Top-only optimal contract.** Stage B `proposition8 hM hmlrp hW` gives an optimal `t*` with
   `PaysOnlyTop t*`. Let `ℓ` be the top outcome. Since `IsTop` is unique in a linear order,
   `t* = Pi.single ℓ β` with `β := t* ℓ ≥ 0`. Let `i` be implemented by `t*` (A3, LL). Then
   `OPT = R_i − βF_{i,ℓ}`.
2. **`β = 0`.** Then `t* = 0 = cw 0 λ`, so `CUR ≥ payoff(cw 0 λ) = OPT`.
3. **Degenerate rewards.** If `x_ℓ = 0`, all rewards are `0` (`0 ≤ x_j ≤ x_ℓ`), so every welfare is
   `≤ 0`. Then `OPT ≤ 0 ≤ CUR` (`OPT_le_max_of_welfare_le`, `CUR ≥ ALG ≥ 0`). Otherwise `x_ℓ > 0`,
   and `StrictMono` gives `x_j < x_ℓ` for `j ≠ ℓ`.
4. **Tie structure at `t*`** (`β > 0`). Let `T := BR(t*)`. For `b ∈ T`, utilities are equal:
   `βF_{b,ℓ} − c_b = βF_{i,ℓ} − c_i`. `Selected` gives `profit_b ≤ profit_i`, and subtracting the
   common utility gives `W_b ≤ W_i`. By `hW`, `¬(c_i < c_b)`, so `c_b ≤ c_i`, with strict inequality
   if `b ≠ i` (injective costs). From the tie, `β(F_{i,ℓ} − F_{b,ℓ}) = c_i − c_b > 0`, so
   `F_{b,ℓ} < F_{i,ℓ}`.
5. **Strict margins at `β + η'`.** For `b ∉ T`, the gap `g_b := (βF_{i,ℓ} − c_i) − (βF_{b,ℓ} − c_b)`
   is `> 0`. Pick `0 < η' ≤ η` with `η' < g_b` for every `b ∉ T`. Then for every `b ≠ i`:
   `Δ_b := (β + η')(F_{i,ℓ} − F_{b,ℓ}) − (c_i − c_b) = g_b + η'(F_{i,ℓ} − F_{b,ℓ}) > 0`.
   - `b ∈ T`: `g_b = 0` and `F_{i,ℓ} > F_{b,ℓ}`.
   - `b ∉ T`: `g_b > η' ≥ η'·|F_{i,ℓ} − F_{b,ℓ}|`.
6. **Large `λ`.** With `α(λ) := (β + η')·λe^{−λx_ℓ}`, `α(λ)Φ_b(λ) = (β + η')ψ_b(λ)`, and this tends
   to `(β + η')F_{b,ℓ}` (`tendsto_scaled_expTransfer` ✓). So the utility differences tend to `Δ_b > 0`.
   Eventually (`eventually_all`), `i` is the **unique** best response. Then `Selected` holds by atlas
   `selected_of_strict`, and IR by `participates_of_zero_cost`. So `Implements (cw α λ) i`, with
   `payoff = R_i − (β + η')ψ_i(λ)`. Since `ψ_i → F_{i,ℓ}`, eventually also
   `payoff ≥ R_i − (β + η')F_{i,ℓ} − η = OPT − η'F_{i,ℓ} − η ≥ OPT − 2η`.

MLRP is used only through Stage B `proposition8`. Unlike `port_proposition6_a_strict`, no Abel step
is needed: `hW` puts the implemented action at the top of its tie set.

### Lean route

About 170 lines.
- `t* = Pi.single ℓ β`: `funext o`, then by cases `o = ℓ`. Otherwise `t* o = 0`, since `PaysOnlyTop`
  says a nonzero value forces `IsTop o`, hence `o = ℓ` (`IsTop` is unique in a `LinearOrder`). This is
  as in Stage B's handling of `PaysOnlyTop`.
- `T` as a `Finset`: `Finset.univ.filter (M.BestResponse t*)` with `Classical.decPred`.
- The minimum of the `g_b` over `b ∉ T`: `Finset.exists_min_image` (if the set is nonempty), or
  `η' := min η (min_b g_b / 2)` via `Finset.inf'`. Simpler: let `η'` be any positive number
  `≤ η` and `< g_b` for each of the finitely many `b ∉ T`. Get it from `∀ᶠ η' in 𝓝[>] 0` plus
  `eventually_all` plus `.exists`.
- Strict best response ⇒ `Implements`: see `implements_of_strict_of_zero_cost` in `PortLemma4.md`.
- Limits: `tendsto_scaled_expTransfer` ✓; then
  `(tendsto_const_nhds.mul (h i)).sub …` and `.eventually (lt_mem_nhds _)`, as in the verified
  `exists_bestResponse_curvedWage_payment_eq`.

### Dependencies

- **Stage B:** `proposition8`; Prelims `exists_implements`, `payoff_eq`,
  `OPT_le_max_of_welfare_le`, `ALG_nonneg`; `NoDominatedActions.cost_injective`.
- **atlas:** `Model.selected_of_strict`, `Model.participates_of_zero_cost`.
- **DefinitionTests:** `CUR_le_OPT`, `payoff_le_CUR`, `ALG_le_CUR`, `agentUtility_curvedWage`,
  `profit_curvedWage`, `limitedLiability_curvedWage`.
- **Shared lemmas ✓:** `tendsto_scaled_expTransfer` (`MlrpGap.md` appendix).
- **Stage C claims:** none.

### Missing preliminaries

`implements_of_strict_of_zero_cost` (`PortLemma4.md`). Optionally a lemma
`payOnlyTop_eq_single : PaysOnlyTop t → IsTop ℓ → t = Pi.single ℓ (t ℓ)`.

### Difficulty

Medium-hard (about 170 lines). Risk: margin and filter bookkeeping. There is no mathematical risk.

## `port_proposition8_b`

### Statement

Under MLRP, with welfare strictly increasing in cost, some curved contract (`α ≥ 0`) is optimal.

```lean
def port_proposition8_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') →
        ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment (X2, welfare `1 < 5/3`); PORTING #47(b). All sources agree.

### Refutation

Witness X2 (`PortExample2.md`): `IsOrderedSetting`, `MLRP`. `hW`: the only pair is `(0, 1)` with
`W = 1 < 5/3`. An optimal curved contract would have `payoff = OPT = 5/3`, which contradicts
`payoff_curvedWage_lt_ex2`.

### Dependencies, difficulty

`PortExample2` and Stage B `example2`. Easy (about 15 lines).
