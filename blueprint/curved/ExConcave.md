# Blueprint: `CurvedContracts/Results/ExConcave.lean` (main.tex Example 36, §8)

Writer: bpC.

## Common setup

**Reduce to `concaveModel`.** ✓ `eq_concaveModel : IsConcaveExample M → M = concaveModel` (`bp/bpC/Instances.lean`, compiles). Then reuse `DefinitionTests` §"Example 36":
- `payment_concaveModel` (`T_G = 3/4 t_0 + 1/4 t_2`, `T_A = t_1`);
- `expReward_concaveModel` (`R = (1, 2)`);
- `isSetting_concaveModel`;
- `expTransfer_concaveModel` (`Φ_G = φ_λ(4)/4`, `Φ_A = φ_λ(2)`);
- `zero_mem_curvatureSet_concaveModel`.

Actions are `G = 0` (cost `0`) and `A = 1` (cost `1/2`). Rewards `x = (0, 2, 4)`.

**Key identity** (✓ P-EXP, `curvedTransform_two_mul` at `y = 2`): `φ_λ(4) = φ_λ(2)(1 + e^{2λ})`. Write `v := e^{2λ}`, `g := φ_λ(2) > 0`. Then:
- `Φ_G = g(1 + v)/4`, `Φ_A = g`;
- `ρ_{GA} = (1 + v)/4`;
- `Φ_A − Φ_G = g(3 − v)/4`.

**`Λ_A = {λ | e^{2λ} < 3}`.**
- `A` is a best response at `α` iff `α(Φ_A − Φ_G) ≥ 1/2`.
- If `v ≥ 3` the left side is `≤ 0`.
- If `v < 3`, `UniqueBindingConstraint M λ 1 0` holds (`Fin 2`: no third action). So `minCurvedShare = (1/2)/(Φ_A − Φ_G) = 2/(g(3 − v))` (`UniqueBindingConstraint.minCurvedShare_eq`).

**`A` is implemented at its least share.** The agent ties. Profits: `2 − α Φ_A` for `A` against `1 − α Φ_G` for `G`; the difference is `1 − α(Φ_A − Φ_G) = 1/2 > 0`. Use `implements_curvedWage_iff_onUpperEnvelopeWelfare`. So `payoff(α_min, λ) = U_A(λ)` (P-EQ1 / P-EQ2).

---

## 1. `ex_concave_linear`

```lean
def ex_concave_linear : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    IsSetting M ∧ expReward M 0 = 1 ∧ expReward M 1 = 2 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 1} (1/2) ∧
    Implements M (linearWage M (1/2)) 1 ∧ payoff M (linearWage M (1/2)) = 1 ∧
    Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧ ALG M = 1
```

### Expected verdict: **true**

Not flagged.

### Proof

Linear lines: `(α, 2α − 1/2)`.
- `IsLeast … (1/2)`: `A` is a best response iff `α ≥ 1/2`.
- `Implements (linear 1/2) A`: the agent ties; welfare tie-break `1 ≤ 3/2`; IR `1/2 ≥ 0`. `payoff = (1 − 1/2)·2 = 1`.
- `Implements (linear 0) G`: `G` is the unique best response (`0 > −1/2`). `payoff = 1`.
- `ALG = 1`.
  - `≥`: `payoff_le_ALG`.
  - `≤`: `Theorem3.ALG_le_of_forall_implements` with `b = 1`:
    - `G` implemented needs `α ≤ 1/2`, so `(1 − α) ≤ 1`;
    - `A` implemented needs `α ≥ 1/2`, so `2(1 − α) ≤ 1`.

Use `implements_linearWage_iff_onUpperEnvelopeWelfare` and `payoff_linearWage_of_implements`.

### Difficulty

Easy.

---

## 2. `ex_concave_curved`

```lean
def ex_concave_curved : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    (∀ lam : ℝ, transferRatio M lam 0 1 = (1 + Real.exp (2 * lam)) / 4) ∧
    (∀ lam ∈ curvatureSet M 1, curvedUtility M lam 1 = 2 - 2 / (3 - Real.exp (2 * lam))) ∧
    StrictAntiOn (fun lam => curvedUtility M lam 1) (curvatureSet M 1) ∧
    Tendsto (fun lam => curvedUtility M lam 1) atBot (𝓝 (4/3)) ∧
    (∀ j, Tendsto (fun lam => curvedWage M (minCurvedShare M lam 1) lam j) atBot
      (𝓝 (if 0 < M.reward j then 2/3 else 0))) ∧
    minCurvedShare M (-1/2) 1 = 1 / ((3 - Real.exp (-1)) * (1 - Real.exp (-1))) ∧
    minCurvedShare M (-3) 1 = 6 / ((3 - Real.exp (-6)) * (1 - Real.exp (-6))) ∧
    minCurvedShare M (-10) 1 = 20 / ((3 - Real.exp (-20)) * (1 - Real.exp (-20))) ∧
    |minCurvedShare M (-1/2) 1 - 60/100| < 5/1000 ∧
    |minCurvedShare M (-3) 1 - 2| < 5/100 ∧
    |minCurvedShare M (-10) 1 - 67/10| < 5/100 ∧
    Tendsto (fun lam => minCurvedShare M lam 1) atBot atTop
```

### Expected verdict: **true**

Not flagged. B: exact (`ρ`, `U_A`, `Λ_A = (−∞, ½ log 3)`). The closed-form `α` values `0.6010`, `2.0066`, `6.6667` were checked by A, D and E. Strict re-encoding: B, D, E round 2. `bp/bpC/check.py` reproduces the three values.

### Proof

1. **`ρ_{GA}(λ) = (1 + v)/4`.** `transferRatio`, `expTransfer_concaveModel`, P-EXP, `field_simp` (`g ≠ 0`).
2. **On `Λ_A`, `U_A = 2 − 2/(3 − v)`.** `P_A = α_min Φ_A = 2/(3 − v)` (`minCurvedPayment_eq`).
3. **`StrictAntiOn`.** On `{v < 3}`, `λ ↦ 3 − e^{2λ}` is positive and strictly decreasing, so `2/(3 − v)` is strictly increasing.
4. **`U_A → 4/3` at `−∞`.** Eventually `λ < 0`, so `v < 1 < 3` and the formula applies (`Tendsto.congr'`). Then `v → 0` (`Real.tendsto_exp_atBot` ∘ `tendsto_id.const_mul_atBot`), so `2 − 2/(3 − v) → 4/3`.
5. **Wages at `α_min`.** For `λ < 0`, `curvedWage(α_min) j = 2 φ_λ(x_j)/(g(3 − v))`:
   - `j = 0`: `φ(0) = 0`, so the wage is `0` for every `λ` (also off `Λ_A`). The target is `0` (`¬ 0 < 0`).
   - `j = 1`: `2/(3 − v) → 2/3`.
   - `j = 2`: `2(1 + v)/(3 − v) → 2/3`.

   Use `fin_cases j` and `Tendsto.congr'`.
6. **Closed form of `α_min`.** For `λ < 0`, `g = (v − 1)/λ = (1 − v)/|λ|` (`curvedTransform_of_ne`, `mul_comm`, `Real.exp`), so `α_min = 2|λ|/((3 − v)(1 − v))`.
   - At `λ = −1/2`: `v = e^{−1}`, so `α = 1/((3 − e^{−1})(1 − e^{−1}))`.
   - At `λ = −3`: `6/(…e^{−6}…)`.
   - At `λ = −10`: `20/(…e^{−20}…)`.

   `norm_num` normalizes `2 * (-1/2) = -1`, etc.
7. **Numerics.** Let `f(w) = 1/((3 − w)(1 − w))`, which is increasing on `[0, 1)`.
   - **`λ = −1/2`.** Needs `e^{−1} ∈ (0.36787, 0.36788)`, from `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9` and `Real.exp_neg`. This gives `α ∈ (0.6010, 0.6011)`, so `|α − 0.60| < 0.005`.

     Crude bounds `e ∈ (2.7, 2.8)` are **not** enough: they give `α ≥ 0.588`.
   - **`λ = −3`.** `0 < e^{−6} < 1/100`, since `e^6 > 2.7^6 > 100`. Then `(3 − w)(1 − w) ∈ (2.9601, 3)`, so `α ∈ (2, 2.027)`.
   - **`λ = −10`.** `0 < e^{−20} < 1/1000`. Then `α ∈ (20/3, 6.676)` and `|α − 6.7| < 0.034`.

   Lean: `Real.exp_neg`, `← Real.exp_one_pow` (`Real.exp_one_pow : exp 1 ^ n = exp n`), `pow_lt_pow_left₀`; close with `rw [abs_lt]; constructor <;> (rw [div_lt_iff₀ …]; nlinarith)`.
8. **`α_min → ∞` at `−∞`.** For `λ < 0`, `α_min = 2|λ|/((3 − v)(1 − v)) ≥ 2|λ|/3`, and `|λ| → ∞` (`tendsto_abs_atBot_atTop`). Use `tendsto_atTop_mono'`.

### Difficulty

Medium (exponential numerics need the d9 bounds of `e`).

---

## 3. `ex_concave_values`

```lean
def ex_concave_values : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    ALG M = 1 ∧ CUR M = 4/3 ∧ MON M = 4/3 ∧ OPT M = 3/2 ∧
    (∀ t, IsOptimalContract M t ↔ t = ![0, 1/2, 0]) ∧ ¬ Monotone (![0, 1/2, 0] : Fin 3 → ℝ) ∧
    moment M 2 1 / expReward M 1 = 2 ∧ moment M 2 0 / expReward M 0 = 4
```

### Expected verdict: **true**

Not flagged. B, E: `OPT = 3/2` via `(0, 1/2, 0)`; `CUR = 4/3`, not attained.

### Proof

- `ALG = 1`: from `ex_concave_linear`.
- **`CUR = 4/3`.**
  - `≤` (`isLUB_CUR`): every curved payoff is `< 4/3`. Let `a` be implemented.
    - `G`: `payoff ≤ R_G = 1`.
    - `A`: the best response gives `α g(3 − v)/4 ≥ 1/2`. Since `v > 0`, `3 − v < 3`, so `α g > 2/3` and `payoff = 2 − α g < 4/3`.
  - `≥`: for `λ < 0`, `payoff(α_min, λ) = 2 − 2/(3 − v) ≤ CUR` (setup). Let `λ → −∞` (`ge_of_tendsto` with step 4 of §2, along `atBot`).
- **`MON = 4/3`.** Outcome order = index order; `Monotone M.reward`.
  - `≥`: `CUR_le_MON`.
  - `≤` (`isLUB_MON`): let `t` be limited-liability and monotone, implementing `a`.
    - `G`: `≤ 1`.
    - `A`: best response against `G` gives `t_1 − 1/2 ≥ 3/4 t_0 + 1/4 t_2 ≥ 1/4 t_1` (`t_0 ≥ 0`, `t_2 ≥ t_1`). So `t_1 ≥ 2/3` and `payoff = 2 − t_1 ≤ 4/3`.
- **`OPT = 3/2`.**
  - `≤` (`isLUB_OPT`): `G`: `≤ 1`. `A`: `t_1 ≥ 1/2 + 3/4 t_0 + 1/4 t_2 ≥ 1/2`, so `payoff ≤ 3/2`.
  - `≥`: `t* = ![0, 1/2, 0]`. Utilities `(0, 0)`, a tie. Profits `G: 1`, `A: 3/2`, so `A` is implemented and `payoff = 3/2` (`payoff_le_OPT`).
- **`IsOptimalContract t ↔ t = t*`.**
  - (⇐) As above.
  - (⇒) `t` is limited-liability and `payoff t = 3/2`.
    - The implemented action is `A` (`G` gives `≤ 1`).
    - `2 − t_1 = 3/2` gives `t_1 = 1/2`.
    - The best response gives `0 ≥ 3/4 t_0 + 1/4 t_2 ≥ 0`, so `t_0 = t_2 = 0`.
    - `funext j; fin_cases j`.
- **`¬ Monotone ![0, 1/2, 0]`.** Indices `1 ≤ 2`, but `1/2 > 0`.
- **Moments.** `moment M 2 1 = 4` (`δ_2`; `payment_concaveModel`), so `4/2 = 2`. `moment M 2 0 = 1/4 · 16 = 4`, so `4/1 = 4`.

### Difficulty

Medium (three exact suprema, each by a two-case bound).

---

## Dependencies (file)

- `DefinitionTests` Example 36 block;
- `UniqueBindingConstraint.minCurvedShare_eq`, `minCurvedPayment_eq`, `implements_curvedWage_iff_onUpperEnvelopeWelfare`, `implements_linearWage_iff_onUpperEnvelopeWelfare`;
- `isLUB_CUR`, `CUR_le_MON`, `payoff_le_CUR`;
- Prelims: `isLUB_OPT`, `isLUB_MON`, `payoff_le_OPT`, `payoff_le_ALG`, `exists_implements`, `payoff_eq`;
- `Theorem3.ALG_le_of_forall_implements`;
- P-EQ1, P-EQ2 (`EqPayment`).

## Missing preliminaries

- ✓ **P-INST** `eq_concaveModel`.
- ✓ **P-EXP** `curvedTransform_two_mul`.
- **P-E-BOUNDS** `exp_neg_one_bounds : 0.36787 < Real.exp (-1) ∧ Real.exp (-1) < 0.36788`; `exp_neg_six_lt : Real.exp (-6) < 1/100`; `exp_neg_twenty_lt : Real.exp (-20) < 1/1000`. All from `Real.exp_one_gt_d9` / `Real.exp_one_lt_d9`.
