# Blueprint: DRT Proposition 6 (MLRP and CDFP give a top-only optimal contract)

Lean target: `proposition6` in `LinearContractTheory/Results/Proposition6.lean`.
Paper: DRT App. C, Proposition 6 (after [11, Prop. 12]); uses Lemma 7 on a sub-model.

## Statement

```lean
theorem proposition6 (hM : IsOrderedSetting M) (hmlrp : MLRP M)
    (hcdfp : ∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t
```

## Paper proof (DRT)

Let `t` be optimal and implement the CDFP action `a_i`.

1. Restrict to `{a_k : k ≤ i}`. There `a_i` is the costliest action and is implementable. Lemma 7
   gives a top-only min-pay contract `t'` with `T' ≤ T`, and some lower `a_{i'}` has a tight IC.
2. Add back the higher actions. Suppose `t'` implemented some `a_{i''}` with `i'' > i`. Write
   `c_i = λ c_{i'} + (1−λ) c_{i''}`. CDFP and the top-only shape of `t'` give
   `U(a_i) ≥ λ U(a_{i'}) + (1−λ) U(a_{i''})`. With the tight IC for `a_{i'}`, this forces a tie
   with `a_{i''}`. The tie-break then gives the principal more than `OPT'`, a contradiction.

## Proposed Lean route

Take `a, t` from `hcdfp`, a top outcome `k` (`Finite.exists_max id`), and the zero-cost `z` from
A3. Costs are injective (**P3**). Write `U_s(b) = M.agentUtility s b`.

1. **Case `c_a = 0`.** Take `t' = 0`.
   - `a` is a best response to `0`, since `U(a) = 0 ≥ −c_b`.
   - `P_a(0) = 0 ≤ P_a(t)`.
   - Finish with step 5.
2. **`F_a k > 0` when `c_a > 0`.** Reachability gives `a'` with `F_{a'} k > 0`.
   - `a' = a`: done.
   - `c_{a'} < c_a`: **P6** applied to `hmlrp a' a`.
   - `c_{a'} > c_a`: apply CDFP with `a' := z`, `a'' := a'`, `θ = 1 − c_a/c_{a'} ∈ [0,1)`. **P8**
     at `k` gives `θ F_z k + (1−θ) F_{a'} k ≤ F_a k = 0` with `(1−θ) F_{a'} k > 0`, a
     contradiction.

   This is where reachability is used.
3. **Top-only contract.** Apply **P10** (`Lemma7.md`):
   - `hlr b := hmlrp b a`;
   - `hpos` from step 2;
   - `himpl` from `hta.1.1` (best response, hence IC against lower rivals).

   This gives `v ≥ 0`, `t' = Pi.single k v`, `P_a(t') = F_a k v ≤ P_a(t)` (minimality and
   **P1**), IC against every lower `b`, and a lower `b*` with `U_{t'}(b*) = U_{t'}(a)`
   (`z` is lower, so `L ≠ ∅`).
4. **Higher actions (CDFP).** For `c_b > c_a`, set `θ = (c_b − c_a)/(c_b − c_{b*}) ∈ (0,1)`, so
   `c_a = θ c_{b*} + (1−θ) c_b`. `CDFP M a b* b θ` and **P8** give
   `θ F_{b*} k + (1−θ) F_b k ≤ F_a k`. Multiply by `v ≥ 0` and subtract the costs (**P1**):
   `U_{t'}(a) ≥ θ U_{t'}(b*) + (1−θ) U_{t'}(b) = θ U_{t'}(a) + (1−θ) U_{t'}(b)`.
   Since `1 − θ > 0`, this gives `U_{t'}(b) ≤ U_{t'}(a)`. So `a` is a best response to `t'`.
   This replaces DRT's argument by contradiction with a direct one.
5. **Optimality.** By **P9**, `profit t' a ≤ payoff t'`. Also
   `profit t' a = R_a − P_a(t') ≥ R_a − P_a(t) = profit t a = payoff t = OPT` (`payoff_eq`).
   The upper bound `payoff t' ≤ OPT` is `isLUB_OPT.1`. LL is `Pi.single_nonneg`, and
   `PaysOnlyTop` follows from `Pi.single_apply`.

## Depends on

- Results: none required. `Results/Lemma7.lean` is needed only if **P10** is placed there as a
  public auxiliary. Lemma 7 itself does not apply: `a` is not the costliest action of `M`.
  `Results/Proposition1.lean` (MLR ⟹ FOSD) is not needed, because **P5**, **P6** and **P7** cover
  it.
- Definition.lean: `payoff_eq`, `isLUB_OPT`, `exists_implements`, `CDFP`, `FirstOrderDominates`,
  `PaysOnlyTop`.
- atlas: `Model.bestResponse_iff`, `Model.payment_nonneg`.
- Mathlib: `Finite.exists_max`, `Pi.single_apply`, `Pi.single_nonneg`, `div_le_iff₀`.

## Missing preliminaries

- **P1**, **P3**, **P5** (`Proposition5.md`); **P4**, **P6**, **P7**, **P10** (`Lemma7.md`).
- **P8** `FirstOrderDominates.apply_top {f g : O → ℝ} (h : FirstOrderDominates f g) {k : O}
  (hk : IsTop k) : g k ≤ f k`. Prove it from `h k`, using
  `Finset.univ.filter (k ≤ ·) = {k}` (by `le_antisymm (hk j)`) and `Finset.sum_singleton`.
- **P9** (a best response bounds the payoff):
  ```lean
  theorem profit_le_payoff [Finite A] (hz : HasZeroCostAction M.cost) {t : O → ℝ}
      (ht : Model.LimitedLiability t) {b : A} (hb : M.BestResponse t b) :
      M.profit t b ≤ payoff M t
  ```
  Proof: `exists_implements` gives `d` with `Implements M t d`. `payoff_eq` and the
  `Selected` clause `hd.1.2 b hb` finish.

## Notes and risks

- The notes from the statement audit point to the sub-model `{a_k : c_k ≤ c_i}`, which can
  violate A2 and reachability. **P10** avoids the sub-model: its hypotheses (MLRP against lower
  rivals, `F_a k > 0`, IC against lower rivals) are exactly what the sub-model gives.
- DRT's claim "some lower IC is binding, or `T'` could be lowered" is **P10**'s tie clause.
- With CDFP for `θ ∈ {0,1}` or `a' = a''`, everything is trivial. The proof applies CDFP only
  with `θ` strictly inside `(0,1)` and distinct actions.
- `Monotone M.reward` and A2 are not used.
- Difficulty: medium. The proof is about 80 lines given **P10**.
