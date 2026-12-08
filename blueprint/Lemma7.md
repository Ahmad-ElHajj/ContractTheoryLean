# Blueprint: DRT Lemma 7 (under MLRP the top action pays only for the top outcome)

Lean target: `lemma7` in `LinearContractTheory/Results/Lemma7.lean`.
Paper: DRT App. C, Lemma 7 (proof via the dual LP (12)).

## Statement

```lean
theorem lemma7 (hM : IsOrderedSetting M) (hmlrp : MLRP M) {a : A}
    (htop : ∀ b, M.cost b ≤ M.cost a) (ha : M.WeaklyImplementable a) :
    ∃ t, M.IsMinPay 0 t a ∧ PaysOnlyTop t
```

## Paper proof (DRT)

DRT reduce the dual LP (12) to the single constraint of the top outcome `m`:
`max ∑_{i<n} λ_i (c_n − c_i)` subject to `∑ λ_i (F_{n,m} − F_{i,m}) ≤ F_{n,m}` and `λ ≥ 0`.

- All coefficients are `≥ 0`, because `a_n` is the costliest action and MLRP gives FOSD.
- The reduced dual is solved by putting `λ_i = F_{n,m}/(F_{n,m} − F_{i,m})` on the action with
  the best ratio `(c_n − c_i)/(F_{n,m} − F_{i,m})`.
- This `λ` is feasible for the full dual: each constraint `j < m` reduces to MLRP.

So the reduced primal, which has only the variable `t_m`, has the same optimal value.

## Proposed Lean route

Avoid LP duality. The certificate `λ_i` becomes the pointwise inequality **P5** (see
`Proposition5.md`). Do the work in a general helper **P10** ("weak Lemma 7"), which only looks at
lower-cost rivals and is reused by Proposition 6. Fix a top outcome `k` (`Finite.exists_max id`;
`O` is nonempty because `M.law` is a simplex and `A` is nonempty by A3).

**Proof of P10.** Let `L = {b | c_b < c_a}`. If `L = ∅`, take `v = 0`. Otherwise:

1. For `b ∈ L`, **P4** turns `hlr b` into the `hk` of **P5** at `k`. **P5** with `t = 1`
   (`Model.payment_const`) gives `F_b k ≤ F_a k`.
2. The inequality is strict. If `F_b k = F_a k`, **P7** (which uses `hpos`) gives `F_a = F_b`,
   so `P_a(t) = P_b(t)` for the `t` in `himpl`. Then
   `U_t(b) = U_t(a) + c_a − c_b > U_t(a)`, which contradicts `himpl`.
3. Let `r b = (c_a − c_b) / (F_a k − F_b k) > 0`. Pick `b* ∈ L` maximizing `r`
   (`Finset.exists_max_image`), and set `v = r b*`.
4. Rivals: for `b ∈ L`, `(F_a k − F_b k) v ≥ c_a − c_b`, which is the IC inequality for `b` by
   **P1**. Equality holds at `b*` (the tie clause).
5. Minimality: for `t` that is LL and IC against `L`, **P5** at `b*` gives
   `F_{b*} k · P_a(t) ≤ F_a k · P_{b*}(t) ≤ F_a k (P_a(t) − (c_a − c_{b*}))`. Hence
   `F_a k (c_a − c_{b*}) ≤ (F_a k − F_{b*} k) P_a(t)`, that is `F_a k · v ≤ P_a(t)`.

**Lemma 7 from P10.**

1. A1 (**P3**) and `htop` give `c_b < c_a` for every `b ≠ a`.
2. `hlr b` is `hmlrp b a`.
3. `hpos`: reachability (`hM.2.2`) gives `a'` with `F_{a'} k > 0`. Either `a' = a`, or `a'` is a
   lower rival and **P6** applies.
4. `himpl` comes from `ha`: a best response is IC against every rival.
5. Take `t = Pi.single k v`. Then:
   - **LL:** `Pi.single_nonneg`.
   - **Best response:** the rivals clause of P10.
   - **Participates:** `Model.participates_of_zero_cost` with A3.
   - **Minimum:** P10's minimality clause and **P1**. A best response is IC against `L`.
   - **`PaysOnlyTop`:** `Pi.single_apply`; a nonzero value forces `o = k`.

## Depends on

- Results: none. DRT's "MLRP ⇒ FOSD" step (`Results/Proposition1.lean`, `proposition1`) is
  replaced by **P5** with `t = 1`, which also gives the strictness that FOSD alone does not.
- Definition.lean: `IsOrderedSetting`, `EveryOutcomeReachable`, `PaysOnlyTop`.
- atlas: `Model.IsMinPay`, `Model.participates_of_zero_cost`, `Model.payment_const`,
  `Model.bestResponse_iff`.
- Mathlib: `Finite.exists_max`, `Finset.exists_max_image`, `Pi.single_apply`,
  `Pi.single_nonneg`, `Finset.sum_eq_zero_iff_of_nonneg`, `div_le_iff₀`, `le_div_iff₀`.

## Missing preliminaries

- **P1** `payment_single` and **P3** `NoDominatedActions.cost_lt_iff` / `cost_injective`; see
  `Proposition5.md`.
- **P5** `weights_mul_payment_le`; see `Proposition5.md`.
- **P4** `LikelihoodRatioMonotone.mul_le_of_isTop {f g : O → ℝ}
  (h : LikelihoodRatioMonotone f g) {k : O} (hk : IsTop k) (j : O) : f j * g k ≤ f k * g j`.
  Case `j < k` is `h`; case `j = k` is `le_refl`.
- **P6** `LikelihoodRatioMonotone.weights_top_pos {F G : StdSimplex ℝ O}
  (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
  (hG : 0 < G.weights k) : 0 < F.weights k`. If `F k = 0`, then `F j · G k ≤ 0` forces
  `F j = 0` for all `j`, which contradicts `total_of_fintype`.
- **P7** `LikelihoodRatioMonotone.eq_of_weights_top_eq {F G : StdSimplex ℝ O}
  (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
  (hpos : 0 < F.weights k) (heq : G.weights k = F.weights k) : ∀ j, F.weights j = G.weights j`.
  The sum `∑_j (F k · G j − F j · G k) = F k − G k = 0` has nonnegative terms (**P4**), so each
  term is zero (`Finset.sum_eq_zero_iff_of_nonneg`); then cancel `F k`.
- **P10** (weak Lemma 7: only lower-cost rivals, no A1–A3 and no reachability):
  ```lean
  theorem exists_topOnly_lowerIC [Fintype A] [Fintype O] [LinearOrder O]
      {M : Model A O} {a : A} {k : O} (hk : IsTop k)
      (hlr : ∀ b, M.cost b < M.cost a →
        LikelihoodRatioMonotone (M.law a).weights (M.law b).weights)
      (hpos : (∃ b, M.cost b < M.cost a) → 0 < (M.law a).weights k)
      (himpl : ∃ t, Model.LimitedLiability t ∧
        ∀ b, M.cost b < M.cost a → M.agentUtility t b ≤ M.agentUtility t a) :
      ∃ v, 0 ≤ v ∧
        (∀ b, M.cost b < M.cost a →
          M.agentUtility (Pi.single k v) b ≤ M.agentUtility (Pi.single k v) a) ∧
        (∀ t, Model.LimitedLiability t →
          (∀ b, M.cost b < M.cost a → M.agentUtility t b ≤ M.agentUtility t a) →
          (M.law a).weights k * v ≤ M.payment t a) ∧
        (∀ b, M.cost b < M.cost a → ∃ b', M.cost b' < M.cost a ∧
          M.agentUtility (Pi.single k v) b' = M.agentUtility (Pi.single k v) a)
  ```
  This is DRT's Lemma 7 for the sub-model `{b | c_b ≤ c_a}`, stated without building the
  sub-model. Put it in `Definition.lean`, or make it a public auxiliary in `Lemma7.lean` that
  `Proposition6.lean` imports. Either way, no `Model.restrict` is needed. Atlas has no
  action-restriction helper; it has only `StdSimplex.restrict`, which restricts outcomes. If one is
  wanted anyway:
  `def Model.restrict (M : Model A O) (S : Set A) : Model S O :=
  ⟨fun b => M.law b, fun b => M.cost b, fun b => M.cost_nonneg b, M.reward⟩`.
  Using it would cost transport lemmas for `payment`, `BestResponse` and `IsMinPay`, plus a
  restatement of `MLRP` and `IsOrderedSetting` on the sub-model, where A2 and reachability can
  fail.

## Notes and risks

- **Reachability is essential.** Without it, `F_a k` can be `0`, the top-only contract
  incentivizes nothing, and the lemma is false. Reachability enters only in `hpos`.
  `Monotone M.reward` is not used.
- **`n = 1`:** `L = ∅`, `v = 0`, and `t = 0` is min-pay because `payment_nonneg`. The case also
  covers `c_a = 0`.
- Ties `c_b = c_a` with `b ≠ a` are excluded by A1 (**P3**). MLRP alone says nothing about them.
- Difficulty: medium. **P10** carries the work (about 60 lines); Lemma 7 is about 25 lines on
  top of it.
