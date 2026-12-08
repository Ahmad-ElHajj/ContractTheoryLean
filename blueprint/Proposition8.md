# Blueprint: DRT Proposition 8 (MLRP and increasing welfare give a top-only optimal contract)

Lean target: `proposition8` in `LinearContractTheory/Results/Proposition8.lean`.
Paper: DRT App. C, Proposition 8.

## Statement

```lean
theorem proposition8 (hM : IsOrderedSetting M) (hmlrp : MLRP M)
    (hW : ∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t
```

## Paper proof (DRT)

Let `t` be optimal and implement `a_i`. Take the lowest `j < m` with `t_j > 0`, and move weight
from `t_j` to `t_m` at the ratio that keeps `U(a_i)` fixed. By MLRP, this weakly lowers the utility
of lower actions and weakly raises that of higher ones. If some higher `a_k` ever ties with `a_i`,
then `a_k` is incentivized at the same agent utility, and its higher welfare gives the principal
more than `OPT`, a contradiction. So the move can run until `t_j = 0`; repeat.

## Proposed Lean route

Move along one straight path to the top-only contract, rather than one outcome at a time. Take
`a, t` from `optimalContract_exists` (`Results/OptimalContract.lean`), a top outcome `k`, and
`u* := U_t(a)`. A1 (**P3**) splits every `b ≠ a` into lower (`c_b < c_a`) or upper.

1. **No upper tie (`hW`).** Let `s` be LL and let `b` be upper and a best response to `s`. Then
   `u* < U_s(b)`. Proof:
   ```
   OPT ≥ payoff s ≥ profit s b = welfare b − U_s(b)    (isLUB_OPT, P9)
   OPT = profit t a = welfare a − u*                   (payoff_eq)
   ```
   and `welfare a < welfare b`.
2. **Path lemma.** Let `d : O → ℝ` satisfy:
   - `t + θ • d` is LL for `θ ∈ [0,1]`;
   - `P_a(d) = 0`;
   - `P_b(d) ≤ 0` for lower `b`.

   Then every upper `b` has `U_{t+d}(b) < u*`. Proof:
   - Let `Up` be the finset of upper actions, assumed nonempty (otherwise there is nothing to
     prove). Let `g θ = Up.sup' _ (fun b => U_{t+θ•d}(b))`.
   - `g` is continuous: **P2** makes each utility affine in `θ`, then apply
     `Continuous.finset_sup'_apply`.
   - `g 0 ≤ u*`, since `a` is a best response to `t`.
   - If `g 1 ≥ u*`, then `intermediate_value_Icc` gives `θ` with `g θ = u*`. Take `b` with
     `Finset.exists_mem_eq_sup'`. Along the path `U(a) ≡ u*`, and lower utilities stay `≤ u*`
     (affine, and `≤ u*` at both ends). So `b` is a best response to `t + θ•d` with
     `U = u*`, which contradicts step 1.
3. **`F_a k > 0`.** Suppose `F_a k = 0`.
   - Every lower `b` has `F_b k = 0` (**P6**, contrapositive, from `hmlrp b a`).
   - Reachability gives `a'` with `F_{a'} k > 0`; `a'` is upper.
   - Take `d = Pi.single k μ` with `μ = (u* − U_t(a') + 1)/F_{a'} k ≥ 0`. Then `P_a(d) = 0` and
     `P_b(d) = 0` for lower `b` (**P1**), and `U_{t+d}(a') ≥ u*`. This contradicts step 2.
4. **The top-only contract.** Let `v = P_a(t)/F_a k ≥ 0`, `t' = Pi.single k v`, and
   `d = t' − t`. Then `t + θ•d = (1−θ) t + θ t'` is LL, and `P_a(d) = 0` (**P1**). For lower `b`,
   **P5** with `hk` from **P4** and `hmlrp b a` gives `F_b k · P_a(t) ≤ F_a k · P_b(t)`, that is
   `P_b(t') ≤ P_b(t)`. Step 2 then gives `U_{t'}(b) < u*` for upper `b`. Lower `b` satisfy
   `U_{t'}(b) ≤ U_t(b) ≤ u* = U_{t'}(a)`. So `a` is a best response to `t'`.
5. **Optimality.** `payoff t' ≥ profit t' a = profit t a = OPT` (**P9**, and the payments agree at
   `a`). Together with `isLUB_OPT.1`, `t'` is optimal. `PaysOnlyTop` follows from
   `Pi.single_apply`.

## Depends on

- Results: `Results/OptimalContract.lean` (`optimalContract_exists`). `Results/Proposition1.lean`
  is not needed.
- Definition.lean: `payoff_eq`, `isLUB_OPT`, `exists_implements`, `welfare`, `PaysOnlyTop`.
- atlas: `Model.bestResponse_iff`, `Model.payment_nonneg`, `Model.profit_add_agentUtility`.
- Mathlib: `intermediate_value_Icc`, `Continuous.finset_sup'_apply`, `Finset.exists_mem_eq_sup'`,
  `Finset.le_sup'`, `Finset.sup'_le`, `Pi.single_nonneg`, `Finite.exists_max`, `fun_prop`.

## Missing preliminaries

- **P1**, **P3**, **P5** (`Proposition5.md`); **P4**, **P6** (`Lemma7.md`); **P9**
  (`Proposition6.md`).
- **P2** (linearity of the expected payment):
  ```lean
  theorem Model.payment_add_smul [Fintype O] (M : Model A O) (t d : O → ℝ) (θ : ℝ) (a : A) :
      M.payment (t + θ • d) a = M.payment t a + θ * M.payment d a
  ```
  The proof is `simp [Model.payment, expectedUtility, mul_add, Finset.sum_add_distrib,
  Finset.mul_sum]` and `ring`. Atlas has no linearity lemma for `payment` in the wage.
- A private path lemma in this file (step 2):
  ```lean
  private lemma upper_lt_of_path (hM : IsSetting M)
      (hW : ∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a')
      {t : O → ℝ} {a : A} (ht : IsOptimalContract M t) (hta : Implements M t a) {d : O → ℝ}
      (hLL : ∀ θ ∈ Set.Icc (0 : ℝ) 1, Model.LimitedLiability (t + θ • d))
      (hda : M.payment d a = 0) (hdb : ∀ b, M.cost b < M.cost a → M.payment d b ≤ 0)
      (b : A) (hb : M.cost a < M.cost b) :
      M.agentUtility (t + d) b < M.agentUtility t a
  ```

## Notes and risks

- **Reachability** enters only in step 3. Without it the claim fails: `F_a k = 0` would make every
  top-only contract useless.
- DRT's "lowest `j` with `t_j > 0`" iteration is replaced by a single path. The IVT handles
  DRT's "if at any point the utilities become the same". Lean needs no induction on the support.
- Ties are subtle. Step 1 shows that an upper action can never tie with `u*`, so in step 4 `a` is
  a best response and the principal's tie-break is irrelevant.
- The IVT step is the main Lean cost: continuity of `sup'`, and extracting the maximizer.
  Alternative without topology: pick the upper `b` with the smallest crossing parameter
  `λ_b = (u* − U_t(b))/(U_{t'}(b) − U_t(b))` (`Finset.exists_min_image`). This is more case work.
- Difficulty: medium–hard (about 120 lines).
