# Blueprint: `CurvedContracts/Results/ExConvex.lean` (main.tex Example 35, §8)

Writer: bpC.

## Common setup

**Reduce to `convexModel`.** ✓ `eq_convexModel : IsConvexExample M → M = convexModel` (`bp/bpC/Instances.lean`, compiles). Start every proof with `obtain rfl := eq_convexModel h` and reuse `DefinitionTests` §"Example 35":
- `isSetting_convexModel`;
- `expReward_convexModel` (`R = (1, 2, 3)`);
- `expTransfer_convexModel` (`Φ_i(λ) = φ_λ(y_i)`);
- `zero_mem_curvatureSet_convexModel`;
- `expTransfer_convexModel_log4` (`Φ(log 4) = (3, 15, 63)/log 4`);
- `curvedWage_convexModel_log4`;
- `agentUtility_convexModel_log4`;
- `log4_mem_curvatureSet_convexModel`;
- `minCurvedShare_convexModel_log4`;
- `minCurvedPayment_convexModel_log4` (`3/8`);
- `curvedUtility_convexModel_log4` (`13/8`);
- `implements_convexModel_log4` (payoff `13/8`);
- `log8_notMem_curvatureSet_convexModel`.

**Exponential-sum facts** (✓ `curvedTransform_two_mul`, `curvedTransform_three_mul`, at `y = 1`). With `u := e^λ > 0` and `f := φ_λ(1) > 0`:

  `φ_λ(2) = f(1 + u)`, `φ_λ(3) = f(1 + u + u²)`.

Hence `Φ_1 − Φ_0 = f u`, `Φ_2 − Φ_1 = f u²` and `Φ_2 − Φ_0 = f(u + u²)`. All examples below reduce to rational inequalities in `u` and `αf`.

Costs `c = (0, 3/10, 3/2)`, rewards `y = R = (1, 2, 3)`. Actions are `0, 1, 2` (main.tex's 1, 2, 3).

---

## 1. `ex_convex_values`

```lean
def ex_convex_values : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    IsSetting M ∧ (∀ i, welfare M i = ![1, 17/10, 3/2] i) ∧ OPT M = 17/10 ∧
    maxWelfare M = 17/10 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 1} (3/10) ∧
    Implements M (linearWage M (3/10)) 1 ∧ payoff M (linearWage M (3/10)) = 7/5 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 2} (6/5) ∧ ALG M = 7/5
```

### Expected verdict: **true**

Not flagged; A and B re-checked the data.

### Proof

- `IsSetting`: `isSetting_convexModel`.
- Welfare: `fin_cases i <;> norm_num [welfare, expReward_convexModel, cost_convexModel]`.
- `OPT = 17/10`.
  - `≤`: `OPT_le_of_welfare_le`.
  - `≥`: `t = Pi.single 1 (3/10)`, `implements_of_full_extraction` (Prelims). At `t` the agent's utilities are `(0, 0, −3/2)`, so `1` is a best response with utility `0`, and `1` is the welfare maximizer.

    Alternatively `Theorem3.implements_single_pointMassModel`, since `convexModel = pointMassModel ![1,2,3] ![0,3/10,3/2] _` by `rfl` up to unfolding.
- `maxWelfare = 17/10`: `le_antisymm (ciSup_le …) (le_ciSup_of_le (Finite.bddAbove_range _) 1 …)`.
- Linear lines are `(α, 2α − 3/10, 3α − 3/2)`.
  - `IsLeast … (3/10)`:
    - membership: `fin_cases` + `norm_num`;
    - lower bound: the best-response inequality against `0` gives `α ≥ 3/10`.
  - `Implements (linearWage 3/10) 1`: `implements_linearWage_iff_onUpperEnvelopeWelfare`. Lines `(3/10, 3/10, −3/5)`; welfare tie-break `1 ≤ 17/10`; IR `3/10 ≥ 0`. `payoff = (1 − 3/10)·2 = 7/5` (`payoff_linearWage_of_implements`).
  - `IsLeast … (6/5)` for action `2`: best response against `1` gives `α ≥ 6/5`; against `0` gives `α ≥ 3/4`. At `6/5` the lines are `(6/5, 21/10, 21/10)`.
- `ALG = 7/5`.
  - `≥`: `payoff_le_ALG`.
  - `≤`: `Theorem3.ALG_le_of_forall_implements` with `b = 7/5`. For an implemented `a`:
    - `0`: a best response needs `α ≤ 3/10`, so `(1 − α)·1 ≤ 1`;
    - `1`: `α ≥ 3/10`, so `(1 − α)·2 ≤ 7/5`;
    - `2`: `α ≥ 6/5`, so `(1 − α)·3 < 0`.

### Difficulty

Easy.

---

## 2. `ex_convex_curved`

```lean
def ex_convex_curved : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    curvatureThreshold M 1 = ((Real.log 4 : ℝ) : EReal) ∧
    (∀ lam ∈ curvatureSet M 1, minCurvedPayment M lam 1 = 3/10 * (1 + Real.exp (-lam))) ∧
    (∀ lam ∈ curvatureSet M 1, curvedUtility M lam 1 = 17/10 - 3/10 * Real.exp (-lam)) ∧
    StrictMonoOn (fun lam => curvedUtility M lam 1) (curvatureSet M 1) ∧
    curvedUtility M 0 1 = 7/5 ∧ curvedUtility M (Real.log 4) 1 = 13/8 ∧
    (∀ lam : ℝ, Real.log 4 < lam → lam ∉ curvatureSet M 1) ∧
    Tendsto (bestCurvedValue M) (𝓝[>] (Real.log 4)) (𝓝 (57/40)) ∧
    StrictMonoOn (bestCurvedValue M) (Set.Ioi (Real.log 4)) ∧
    Tendsto (bestCurvedValue M) atTop (𝓝 (3/2))
```

### Expected verdict: **true**

Not flagged. B: exact (`λ̄₂ = log 4`, `P₂`, `U₂(log 4) = 13/8`, right limit `57/40`). B, D, E round 2: the strict re-encoding is true. Numeric check (`bp/bpC/check.py`): the brute-force `U₂(log 5) = 1.45` matches the formula.

### Proof

**Action 1 (middle).** Best response at `α`:
- against `0`: `α f u ≥ 3/10`;
- against `2`: `α f u² ≤ 6/5`.

1. **`Λ_1 = Iic (log 4)`.**
   - (⊇) `u ≤ 4`: take `α₀ = 3/(10 f u)`. Then `α₀ f u² = 3u/10 ≤ 6/5`.
   - (⊆) Both constraints give `(3/10) u ≤ α f u · u ≤ 6/5`, so `u ≤ 4` and `λ ≤ log 4` (`Real.exp_le_exp`, `Real.exp_log`).

   This also gives conjunct 7 (`λ > log 4 ⇒ λ ∉ Λ_1`).
2. **`λ̄_1 = log 4`.** `curvatureThreshold_coe` (`Λ_1` nonempty, bounded above), then `csSup_Iic`.
3. **On `Λ_1`, `α_min = 3/(10 f u)`.** `IsLeast`: membership by (1); lower bound from the constraint against `0`. P-EQ4 (`EqPayment`) gives `P_1 = α_min f(1 + u) = (3/10)(1 + 1/u) = (3/10)(1 + e^{−λ})` (`Real.exp_neg`). So `U_1 = 2 − P_1 = 17/10 − (3/10) e^{−λ}`.
4. **`StrictMonoOn`.** `e^{−λ}` is strictly antitone (`Real.exp_lt_exp`, `neg_lt_neg`).
5. **Values.**
   - `U_1(0) = 17/10 − 3/10 = 7/5`.
   - `U_1(log 4) = 13/8`: `curvedUtility_convexModel_log4`, or the formula with `e^{−log 4} = 1/4`.
6. **`U*` on `(log 4, ∞)`.** Here `u > 4`.
   - `λ ∈ Λ_0`, with `α = 0` least (costs `0 < ⋯`), so `U_0 = R_0 = 1`.
   - `λ ∈ Λ_2`. `α₂ := (3/2)/(f(u + u²))` is the least best-response share:
     - against `0` (equality): this is the binding constraint;
     - against `1`: `α₂ f u² = (3/2) u/(1 + u) ≥ 6/5 ⇔ u ≥ 4`.

     Every best response satisfies the constraint against `0`, so `α ≥ α₂`.
   - Hence `P_2 = α₂ f(1 + u + u²) = (3/2)(1 + 1/(u(1 + u)))` and `U_2 = 3/2 − 3/(2u(u + 1))`.
   - `λ ∉ Λ_1` (step 1).
   - So the set in `bestCurvedValue` is `{1, U_2(λ)}` (ext over `a : Fin 3`, `fin_cases`), and `U* = max 1 U_2 = U_2`, since `U_2 ≥ 3/2 − 3/40 > 1` (`csSup_pair`).

   The same formula `U_2 = 3/2 − 3/(2u(u + 1))` holds at `u = 4`, but there `U* = 13/8` because `1` is also in the set.
7. **Limits and monotonicity of `U*`.**
   - `Tendsto U* (𝓝[>] log 4) (𝓝 (57/40))`:
     - `U*` agrees on `Ioi (log 4)` with the continuous `g(λ) = 3/2 − 3/(2e^λ(e^λ + 1))`, and `g(log 4) = 3/2 − 3/40 = 57/40`;
     - Lean: `(g_cont.tendsto _).mono_left nhdsWithin_le_nhds`, then `Tendsto.congr'` with `eventuallyEq_nhdsWithin_of_eqOn` (`Set.EqOn` on `Ioi`).
   - `StrictMonoOn U* (Ioi (log 4))`: `u(u + 1)` is strictly increasing in `λ`.
   - `Tendsto U* atTop (𝓝 (3/2))`: `e^λ → ∞` (`Real.tendsto_exp_atTop`), so `3/(2u(u + 1)) → 0`; then `Tendsto.congr'` with `eventually_gt_atTop (log 4)`.

### Lean route

- Prove a local lemma `bestResponse_convexModel_iff (α λ) (a) : convexModel.BestResponse (curvedWage _ α λ) a ↔ …` that reduces to the three line inequalities in `u` and `αf`.
- Work with `set u := Real.exp λ`, `set f := curvedTransform λ 1`, `hf : 0 < f` (`curvedTransform_pos`), and rewrite `φ_λ(2)`, `φ_λ(3)` by P-EXP.
- Close by `field_simp; nlinarith`.

### Difficulty

Medium (lengthy but elementary).

---

## 3. `ex_convex_optimum`

```lean
def ex_convex_optimum : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    ALG M = 7/5 ∧ CUR M = 13/8 ∧ OPT M = 17/10 ∧ ALG M < CUR M ∧ CUR M < OPT M ∧
    payoff M (curvedWage M (Real.log 4 / 40) (Real.log 4)) = CUR M ∧
    (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) = CUR M →
      α = Real.log 4 / 40 ∧ lam = Real.log 4) ∧
    curvedWage M (Real.log 4 / 40) (Real.log 4) = ![3/40, 3/8, 63/40] ∧
    ∀ i, M.agentUtility (curvedWage M (Real.log 4 / 40) (Real.log 4)) i = 3/40
```

### Expected verdict: **true**

Not flagged. A (round 2): three-way tie at `3/40`, exact. D: uniqueness checked numerically.

### Proof

- `ALG = 7/5`, `OPT = 17/10`: from `ex_convex_values`.
- **`CUR = 13/8`.**
  - `≥`: `implements_convexModel_log4.2 ▸ payoff_le_CUR`.
  - `≤` (`isLUB_CUR`): every curved payoff is `≤ 13/8`. Let `a` be implemented by `(α, λ)` (`exists_implements`).
    - `a = 0`: `payoff ≤ R_0 = 1`.
    - `a = 2`: best response against `0` gives `α f(u + u²) ≥ 3/2`, so `α Φ_2 = α f(1 + u + u²) > 3/2` (`α f > 0`). Hence `payoff < 3/2`.
    - `a = 1`: the two constraints give `u ≤ 4` and `α f ≥ 3/(10u) ≥ 3/40`. So `α Φ_1 = α f + α f u ≥ 3/40 + 3/10 = 3/8` and `payoff ≤ 13/8`.
- `ALG < CUR < OPT`: `norm_num`.
- `payoff(log 4/40, log 4) = CUR`: `implements_convexModel_log4.2`.
- **Uniqueness.** If `payoff(α, λ) = 13/8`:
  - the implemented action is `1` (the others give `< 13/8`);
  - equality in the chain forces `3/(10u) = 3/40` and `α f u = 3/10`, i.e. `u = 4` and `α f = 3/40`;
  - so `λ = log 4` (`Real.exp_injective` / `Real.log_exp`) and `α = (3/40)/φ_{log 4}(1) = (3/40)·(log 4)/3 = log 4/40` (`phi_log`).

  Write the chain as `13/8 = payoff = 2 − α f (1 + u) ≤ 2 − (3/(10u))(1 + u) ≤ 13/8`, so both inequalities are equalities.
- `curvedWage … = ![3/40, 3/8, 63/40]`: `curvedWage_convexModel_log4`, then `norm_num` (`15/40 = 3/8`).
- `agentUtility … = 3/40`: `agentUtility_convexModel_log4`.

### Difficulty

Medium (the upper bound and uniqueness need the case split on the implemented action).

---

## Dependencies (file)

- `DefinitionTests` Example 35 block (above).
- Prelims: `implements_of_full_extraction`, `OPT_le_of_welfare_le`, `payoff_le_ALG`, `payoff_linearWage_of_implements`, `exists_implements`, `payoff_eq`.
- `Theorem3.ALG_le_of_forall_implements`.
- P-EQ4 (`EqPayment`).
- Optionally `eq_payment` for `P_2`, but the direct `IsLeast` route is simpler.

## Missing preliminaries

- ✓ **P-INST** `eq_convexModel` (`bp/bpC/Instances.lean`).
- ✓ **P-EXP** `curvedTransform_two_mul (λ y) : curvedTransform λ (2 * y) = curvedTransform λ y * (1 + Real.exp (λ * y))` and `curvedTransform_three_mul (λ y) : curvedTransform λ (3 * y) = curvedTransform λ y * (1 + Real.exp (λ * y) + Real.exp (λ * y) ^ 2)` (`bp/bpC/Prelims.lean`).
