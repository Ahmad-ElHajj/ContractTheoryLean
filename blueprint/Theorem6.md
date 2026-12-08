# Blueprint: DRT Theorem 6 (monotone contracts lose a factor n − 1)

Lean target: `theorem6` in `LinearContractTheory/Results/Theorem6.lean`.
Paper: DRT §6 (statement); App. G (construction and proof).

## Statement

```lean
theorem theorem6 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 4),
      IsMLRPSetting M ∧
        0 < MON M ∧ (n - 1 - ε) * MON M ≤ OPT M
```

## Paper proof (DRT, App. G)

The setting is Theorem 7's for `n − 1` actions plus a costly `n`-th action. Parameters
`ε ≫ δ > 0`, `γ → 0`, and `x = (0, ε^{−(n−2)}, ε^{−(n−2)} + γ, ε^{−(n−2)} + 2γ)`.

- Rows `i ≤ n−2`: `(1 − ε^{n−i−1}, ε^{n−i−1}, 0, 0)`, with `c_i = ε^{1−i} − i + ε(i−1)`.
- Row `n−1`: `(0, 1−δ, δ, 0)`, with the same cost formula.
- Row `n`: `(0, 0, 0, 1)`, with `c_n = ε^{−(n−2)}`.

Welfare is `i − ε(i−1)` for `i ≤ n−2`, `n − 1 − ε(n−2) + δγ` for `n−1`, and `2γ` for `n`.

- OPT: pay `c_{n−1}/δ` on outcome 3; this yields `≈ n − 1`.
- Monotone contracts:
  - `a_1` and `a_n` yield at most their welfare.
  - `a_i` for `2 ≤ i ≤ n−2` yields `≤ 1`, by IC against `a_{i−1}`.
  - `a_{n−1}` yields `≈ 1`. IC against `a_n` plus monotonicity (`t_4 ≥ t_3`) bound
    `t_3 − t_2`, and IC against `a_{n−2}` then forces payment `≈ ε^{−(n−2)} − 1`.

DRT only show `n ≥ 3` (for `n = 2` outcome 1 is unreachable).

## Proposed Lean route

**Case split on `n`.** Both small cases rest on `MON_le_OPT` and `0 ≤ MON`.

**`n = 1` and `n = 2`.**
- Witness: `x = (0, 1, 2, 3)`. Action `0` has the uniform law `(1/4, 1/4, 1/4, 1/4)` and cost `0`.
  For `n = 2`, action `1` has law `StdSimplex.single 3` and cost `1`.
- `IsMLRPSetting`:
  - `R = (3/2, 3)`, `c = (0, 1)`, welfare `(3/2, 2)`, so A1–A3 hold.
  - The rewards are strictly increasing, and the uniform law reaches every outcome.
  - MLRP: `F_1(j) = 0` for `j < 3`, so `F_1(j) F_0(j') = 0 ≤ ⋯`.
- `MON > 0`: the zero contract is monotone and limited-liability. It implements action `0`, with
  payoff `3/2`.
- Conclusion: `n − 1 − ε ≤ 1` and `MON ≥ 0`, so `(n−1−ε)·MON ≤ MON ≤ OPT`.

**`n ≥ 3`.** This is DRT's construction, 0-indexed (`k = i − 1`), with `γ := 1/2`. The parameters
are `ϵ := min (1/2) (ε / (2n))` and `δ := min (1/2) (ε / (4n²))`. Let `X := ϵ⁻¹ ^ (n−2)`, so
`x = (0, X, X + 1/2, X + 1)`.

| action `k` | law | cost | `R_k` | welfare |
|---|---|---|---|---|
| `k ≤ n−3` | `(1 − p_k, p_k, 0, 0)`, `p_k = ϵ^{n−2−k}` | `ladderCost ϵ 0 k` | `ϵ⁻¹^k` | `1 + k(1−ϵ)` |
| `k = n−2` | `(0, 1−δ, δ, 0)` | `ladderCost ϵ 0 (n−2)` | `X + δ/2` | `1 + (n−2)(1−ϵ) + δ/2` |
| `k = n−1` | `single 3` | `X` | `X + 1` | `1` |

1. **Model.** Define the laws by `if (k:ℕ) + 2 < n then … else if (k:ℕ) + 2 = n then … else …`.
   Use the proposed `simplexOfFun` for the explicit 4-vectors. The costs reuse `ladderCost` from
   `Constructions/PointMass.lean`.
2. **`IsMLRPSetting`.**
   - Costs are strictly increasing in `k` (`ladderCost_strictMono`, and
     `X − c_{n−2} = (n−1) − ϵ(n−2) > 0`), so `c_a < c_{a'} ↔ a < a'`.
   - Rewards: `ϵ⁻¹^k ≤ ϵ⁻¹^{n−3} < X < X + δ/2 < X + 1`, which gives A1.
   - A2: the unique welfare maximizer is `n−2`, since `(n−2)(1−ϵ) > 0` and the welfare increases
     on `k ≤ n−3`.
   - A3: `c_0 = 0`.
   - Reachability: outcomes 0 and 1 by action `0` (`0 < p_0 < 1`), outcome 2 by `n−2`, outcome 3
     by `n−1`.
   - MLRP: for `a < a'`, `fin_cases` on `j < j'` in `Fin 4`. The only nontrivial inequality is
     `(1 − p')p ≤ p'(1 − p)` for two rows of the first type, which follows from `p ≤ p'`
     (`pow_le_pow_of_le_one`).
3. **`OPT ≥ n − 1 − ϵ(n−2)`.** Use the contract `t := Pi.single 2 (c_{n−2}/δ)`.
   - Utilities: `0` for actions `0` and `n−2`, `−c_k < 0` for the others.
   - The tie-break picks `n−2`, since its profit `W_{n−2}` exceeds `1 = R_0`.
   - So `payoff t = W_{n−2}` (`payoff_eq`), and `isLUB_OPT.1` gives the bound.
4. **`MON ≤ 1 + η`**, with `η := δ/2 + ϵδ(n−1)/((1−δ)(1−ϵ)) ≤ 2nδ`. Proof via `csSup_le`.
   Fix a monotone limited-liability `t` and the action `a` it implements (`exists_implements`,
   A3), so `payoff = R_a − T_a`.
   - `a = 0` or `a = n−1`: `profit_le_welfare` gives `≤ 1`.
   - `1 ≤ k ≤ n−3`: IC against `k−1` gives `p_k(1−ϵ)(t_1 − t_0) ≥ c_k − c_{k−1} = (1−ϵ)(ϵ⁻¹^k − 1)`.
     So `T_k = t_0 + p_k(t_1 − t_0) ≥ ϵ⁻¹^k − 1`, and the payoff is `≤ 1`. This uses only
     `t_0 ≥ 0`.
   - `k = n−2`. Let `Δ := c_{n−1} − c_{n−2} = n − 1 − ϵ(n−2) ≤ n − 1`.
     - IC against `n−1` with `t_3 ≥ t_2` gives `(1−δ)(t_2 − t_1) ≤ Δ`.
     - IC against `n−3` (row `(1−ϵ, ϵ, 0, 0)`), with `t_0 ≥ 0`, gives `T ≥ c_{n−2} − c_{n−3} + ϵ t_1`.
     - Since `t_1 ≥ T − δΔ/(1−δ)`, we get
       `(1−ϵ)T ≥ (1−ϵ)(X − 1) − ϵδΔ/(1−δ)`, hence `R − T ≤ 1 + η`.
     - For `n = 3`, action `n−3 = 0` is a first-type row with `p_0 = ϵ`, so the same computation
       applies.
5. **`MON > 0`:** the zero contract implements action `0` (the unique zero-cost action), so
   `MON ≥ R_0 = 1` (`isLUB_MON.1`).
6. **Conclude.**
   - If `n − 1 − ε ≤ 0`: `LHS ≤ 0 ≤ OPT`.
   - Else: `(n−1−ε)·MON ≤ (n−1−ε)(1+η) ≤ n−1−ε + (n−1)·2nδ ≤ n − 1 − ε/2 ≤ n−1−ϵ(n−2) ≤ OPT`.
     This uses `ϵ(n−2) ≤ ε/2` and `4n²δ ≤ ε`.

Departures from DRT:
- `γ = 1/2` is fixed. The proof never needs `γ → 0`; it only needs `2γ ≤ 1` and `γ > 0`.
- Explicit parameters replace the limit `ϵ, δ → 0`.
- `n ≤ 2` gets separate witnesses.
- The `a_{n−1}` bound is derived without DRT's "w.l.o.g. `t_1 = 0`" (only `t_1 ≥ 0` is used).

## Depends on
- Results: none (`MON_le_OPT` and similar are proposed below).
- Helper: `Constructions/PointMass.lean` (`ladderCost`, `ladderCost_nonneg`,
  `ladderCost_strictMono`, `simplexOfFun`).
- Definition.lean preliminaries: `isLUB_MON`, `isLUB_OPT`, `payoff_eq`, `exists_implements`,
  `profit_le_welfare`.
- atlas: `Model.exists_selected`, `Model.payment_nonneg`.
- Mathlib: `Convexity.StdSimplex.single`, `StdSimplex.weights_single`,
  `Finsupp.equivFunOnFinite` (and `_symm_apply_apply`), `Fin.sum_univ_four`, `Finsupp.sum_fintype`,
  `csSup_le`, `pow_le_pow_of_le_one`, `one_add_mul_le_pow`, `fin_cases`.

## Missing preliminaries

- `MON_le_OPT [Fintype A] [Preorder O] : MON M ≤ OPT M`, by `csSup_le` (zero contract) and
  `isLUB_OPT.1` (to `Definition.lean`).
- `MON_nonneg (hr : ∀ j, 0 ≤ M.reward j) (h3 : HasZeroCostAction M.cost) : 0 ≤ MON M`. The zero
  contract's payoff is `R_a ≥ 0`.
- `simplexOfFun {O} [Fintype O] (p : O → ℝ) (h0 : ∀ o, 0 ≤ p o) (h1 : ∑ o, p o = 1) :
  StdSimplex ℝ O` with `weights := Finsupp.equivFunOnFinite.symm p`, as in atlas
  `BinaryContracts.signalModel`. Add `simplexOfFun_weights_apply` and
  `expectedUtility_simplexOfFun : expectedUtility u (simplexOfFun p _ _) = ∑ o, p o * u o`. These go
  in the shared helper `Constructions/PointMass.lean`, and Proposition 1, Examples 1/6 and
  Theorem 7 can use them too.

## Notes and risks

- **Statement:** believed true. The auditors checked that OPT/MON tends to `n − 1` for `n = 3, 4`.
  A brute-force LP check with the explicit parameters above (`n = 3, 4, 5`;
  `ε ∈ {0.5, 0.1}`) confirms `MON ≤ 1 + η` and the inequality. `n = 1, 2` are trivial but need the
  witnesses above, since DRT's construction is degenerate there.
- MLRP case analysis over action types × `Fin 4` pairs is long but mechanical. Lemmas per row type
  (first-type, middle, top) keep it manageable.
- `ℕ` subtraction (`n − 2`, `n − 3`) and `Fin n` casts are the main nuisance. Consider
  reparametrizing `n = m + 3` in the `n ≥ 3` branch.
- Difficulty: hard (largest explicit computation among §5–6). There is no conceptual risk.
