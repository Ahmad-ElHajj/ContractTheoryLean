# Blueprint: DRT Theorem 7 (Theorem 3 with three outcomes)

Lean target: `theorem7` in `LinearContractTheory/Results/Theorem7.lean`.
Paper: DRT App. F.2 (Theorem 7: auxiliary setting `(A′_n, Ω₂)` and setting `(A″_n, Ω₃)`). It
uses the construction of Theorem 3 (§5.1), Corollary 3 and Corollary 4.

## Statement

```lean
theorem theorem7 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M ∧ N M = n
```

This departs from DRT's text: DRT state "at least `n`", and the Lean statement is the `n − ε`
version their proof gives (see the docstring). `N M = n` is DRT's remark that all actions are
linearly implementable.

## Paper proof (DRT)

Start from Theorem 3's `(R_i, c_i)`, with `q` = DRT's `ε`.

1. **Auxiliary setting `(A′_n, Ω₂)`.**
   - Outcomes are `0` and `R_n`.
   - Action `i` reaches `R_n` with probability `R_i/R_n`.
   - Corollary 4 gives the same linear payoffs, so `ALG′ = 1`.
2. **Setting `(A″_n, Ω₃)`.**
   - Add the outcome `R_n + 1`.
   - The top action moves mass `δ` onto it, so `R″_n = R_n + δ`.
   - MLRP still holds.
   - `OPT″ = OPT + δ`: pay `c_n/δ` on the new outcome.
   - By Corollary 3, `ALG″ = (1 − α″_n) R″_n ≤ 1 + δ + q^{n−1} δ (1 + δ)`.
3. Let `δ → 0` and `q → 0`.

## Proposed Lean route

Corollary 4 is not needed. Every linear-contract quantity depends only on `(R, c)`, through
`agentUtility_linearWage` and `profit_linearWage`, so we analyse `(A″_n, Ω₃)` directly. Reuse
the `DRTFamily` helper (F1–F6) from `Theorem3.md`.

### Parameters

Write `n = k + 1`.
- `q := min (1/2) (ε/(2n))`;
- `δ := min (1/8) (ε/(4n))`.

These were checked in exact arithmetic for `n = 2..6` and `ε ∈ {3, 1, 1/2, 1/10}`. They give
`N = n`, `ALG ≤ 1 + 2δ`, and the ratio bound. The script is at
`/tmp/claude-1000/s/632937414102/scratchpad/bp/t7.py`. Note that `δ` does **not** need to be
small relative to `q`: `q ≤ 1/2` and `δ < 1/4` suffice for `N = n`.

### Case `k = 0` (n = 1)

The family's outcome `0` is unreachable here, so use the auditors' witness:
- one action, cost `0`;
- law with weights `![1/3, 1/3, 1/3]`, obtained from Mathlib `StdSimplex.range_toFun_comp_weights`
  (or a new `StdSimplex.ofFun`);
- rewards `![0, 1, 2]`.

Then:
- `R = 1`;
- MLRP is vacuous because costs are equal;
- A1 and A2 are trivial on `Fin 1`;
- `StrictMono ![0,1,2]` by `Fin.strictMono_iff_lt_succ` and `decide`/`norm_num`;
- `ALG = OPT = 1`: the lower bound comes from `α = 0` or `t = 0`, the upper bound from
  `OPT_le_of_welfare_le` and `profit_le_welfare`;
- `linImpl = univ` because `α = 0` implements the only action.

### Case `k ≥ 1`

1. **Model.**
   - Rewards: `![0, R_k, R_k + 1]`, with `R_k := drtR q k`.
   - `cost i := drtC q i`.
   - `law i := if i = Fin.last k then duple 1 2 (1−δ) δ else duple 0 1 (1 − q^(k−i)) (q^(k−i))`.
2. **Expected rewards.** Using `expectedUtility_duple`:
   - for `i ≠ last`: `expReward i = q^(k−i)·R_k = drtR q i`. The identity
     `q^(k−i) * q⁻¹^k = q⁻¹^i` follows from `pow_add`, `mul_pow`, `mul_inv_cancel₀`;
   - for the last action: `expReward last = R_k + δ`.
3. **`IsMLRPSetting`.**
   - A1, A2, A3 as in Theorem 3. `R″` is still strictly increasing, and welfare
     `1 + i(1−q) (+δ at last)` is strictly increasing.
   - Strictly increasing rewards: `0 < R_k < R_k + 1`.
   - Reachability: action `0` puts `1 − q^k > 0` on outcome `0` and `q^k > 0` on outcome `1`
     (`pow_lt_one₀`); the last action puts `δ` on outcome `2`.
   - MLRP: `c_a < c_{a'} ↔ a < a'` by F3. Check `F_{a'}(j) F_a(j') ≤ F_{a'}(j') F_a(j)` for the
     three pairs `j < j'`:
     - `a'` not last: `(0,1)` reduces to `q^(k−a) ≤ q^(k−a')` (`pow_le_pow_of_le_one`), and the
       pairs involving outcome `2` give `0 ≤ 0`;
     - `a'` last: every left side is `0`.
4. **`ALG ≤ 1 + 2δ`.** Take an implemented `i` (`exists_implements`).
   - If `i` is not last: F6 against `i − 1` (or `i = 0`) gives `payoff ≤ 1`.
   - If `i` is last: the best response against `k − 1` gives
     `(1−α)(D+δ) ≤ 1 − q + δ`, where `D = (1−q)R_k` (F1, F2).
     - If `1 − α ≤ 0` the payoff is `≤ 0`.
     - Otherwise `(1−q)(1−α)(R_k+δ) ≤ (1−α)(D+δ) ≤ 1−q+δ ≤ (1−q)(1+2δ)`, using `q ≤ 1/2`.
     - Divide by `1 − q`. This is `nlinarith` with the product hints.
5. **`1 ≤ ALG`.** `α = 0` strictly implements action `0`, as in Theorem 3. Note `R″_0 = 1`
   because `0 ≠ last`.
6. **`N = n`.** For each `i`, set `α_i := 1 − q^i (1+q)/2 ∈ [0, 1]`, and let
   `f m := α_i R″_m − c_m` for `m : ℕ`, where `R″_m := drtR q m + if m = k then δ else 0`.
   - By F5, `f (m+1) − f m = (1−q)(1 − (1−α_i) R_{m+1}) + α_i δ ([m+1=k] − [m=k])`.
   - For `m + 1 ≤ i`: `(1−α_i)R_{m+1} = q^{i−m−1}(1+q)/2 ≤ (1+q)/2`, so the increment is
     `≥ (1−q)²/2 > 0`. The δ-term is `≥ 0`.
   - For `m ≥ i`: `(1−α_i)R_{m+1} ≥ q⁻¹(1+q)/2`, so the base increment is
     `≤ −(1−q)²/(2q) ≤ −1/4`. The δ-term is `≤ δ < 1/4`, so the increment is `< 0`.
   - Conclude with Mathlib `strictMonoOn_Iic_of_lt_succ` and `strictAntiOn_Ici_of_lt_pred` (ℕ)
     that `f m < f i` for `m ≠ i`. This is `StrictlyImplements`, hence `Selected` by atlas
     `selected_of_strict`.
   - IR: `f i ≥ f 0 = α_i ≥ 0`.
   - So `linImpl M = Set.univ`, and `N M = n` by `Set.ncard_univ`, `Nat.card_eq_fintype_card`,
     `Fintype.card_fin`.
7. **`OPT ≥ n − q(n−1) + δ`.**
   - Use `t := ![0, 0, c_k/δ]`. Its payment is `0` off the last action and `c_k` at the last.
   - `implements_of_full_extraction` (from `Theorem3.md`) gives
     `payoff t = welfare″ last = 1 + k(1−q) + δ`.
   - Then `isLUB_OPT.1`.
8. **Ratio.**
   - If `n ≤ ε`: trivial, since `ALG > 0` and `OPT ≥ payoff t > 0`.
   - Otherwise `(n−ε)ALG ≤ (n−ε)(1+2δ) ≤ n − ε + 2δn ≤ n − ε/2 ≤ n − q(n−1) ≤ OPT`.

## Depends on

- Results:
  - the `DRTFamily` helper (see `Theorem3.md`);
  - possibly `Theorem3.lean`, if the helper lives there.

  Corollaries 3 and 4 are *not* needed on this route.
- Definition.lean:
  - `exists_implements`, `payoff_eq`, `profit_le_welfare`;
  - `profit_linearWage`, `agentUtility_linearWage`;
  - `isLUB_ALG`, `isLUB_OPT`;
  - `linImpl`, `N`.
- atlas: `selected_of_strict`, `limitedLiability_linearWage`.
- Mathlib:
  - simplex: `StdSimplex.duple`, `StdSimplex.weights_duple`, `StdSimplex.range_toFun_comp_weights`;
  - powers: `pow_lt_one₀`, `pow_le_pow_of_le_one`, `pow_add`, `mul_pow`;
  - monotonicity: `strictMonoOn_Iic_of_lt_succ`, `strictAntiOn_Ici_of_lt_pred`;
  - cardinality: `Set.ncard_univ`, `Fintype.card_fin`;
  - `Nat.exists_eq_succ_of_ne_zero`.

## Missing preliminaries

- `expectedUtility_duple (u : X → ℝ) (x y : X) {s t} (hs ht h) :
  expectedUtility u (StdSimplex.duple x y hs ht h) = s * u x + t * u y` (for `[Fintype X]`,
  `x ≠ y` not needed).
  - Proof: unfold, then `simp [StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_apply,
    add_mul, Finset.sum_add_distrib]`.
- Optional: `StdSimplex.ofFun (w : X → ℝ) (h0 : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) :
  StdSimplex ℝ X` with `weights_ofFun`. Built from `Finsupp.equivFunOnFinite.symm`, as in
  Mathlib's `range_toFun_comp_weights`. Example 6 and Proposition 1 need 3-point laws too.
- From `Theorem3.md`: `implements_of_full_extraction`, `OPT_le_of_welfare_le`, and the
  `DRTFamily` facts.
- Two power facts for `DRTFamily`, for `0 < q < 1`:
  - `q^i * q⁻¹^j ≤ 1` if `j ≤ i`;
  - `q⁻¹ ≤ q^i * q⁻¹^j` if `i < j`.

## Notes and risks

- **Medium-hard**, mostly bookkeeping. The hard step is 6 (`N = n`): the general-`n` envelope
  argument with the δ-perturbed last action. The increment signs above make it a clean
  unimodality argument.
- **`n = 1`** needs its own witness, because of outcome reachability.
- **DRT's ALG″ algebra.** The step "`≤ (q^{n−1} + δq^{n−1})(…)`" is not needed; the bound
  `1 + δ/(1−q)` is simpler.
- **Statement.** The statement looks correct, and the parameter choice was checked exactly for
  small `n`.
