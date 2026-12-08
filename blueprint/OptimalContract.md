# Blueprint: DRT §2 optimal contracts (existence via min-pay LPs; a sparse optimum)

Lean target: `optimalContract_exists`, `optimalContract_exists_sparse` in
`LinearContractTheory/Results/OptimalContract.lean`.
Paper: DRT §2, "Optimal contracts and LPs" (LP (11)); App. A.3 (Lemma 6, `≤ n − 1` positive
payments).

## Statement

```lean
theorem optimalContract_exists (hM : IsSetting M) :
    ∃ a t, M.IsMinPay 0 t a ∧ Implements M t a ∧ IsOptimalContract M t

theorem optimalContract_exists_sparse (hM : IsSetting M) :
    ∃ t, IsOptimalContract M t ∧ Set.ncard {o | 0 < t o} ≤ Fintype.card A - 1
```

## Paper proof (DRT)

Solve the min-payment LP (11) for each implementable action and take the action with the best
`R_a − T_a`. The sparse version: a basic optimal solution of LP (11) has at most `n − 1` nonzero
payments (Lemma 6, App. A.3).

## Proposed Lean route

Write `p := M.profit t a`.

**Part 1.**
1. `h3 := hM.2.2.2`, `obtain ⟨z, hz⟩ := h3`.
2. atlas `M.exists_optimal_contract_of_zero_cost hz` gives `a, t` with `hmin : M.IsMinPay 0 t a`,
   `hsel : M.Selected t a` and `hmax : ∀ j v, LimitedLiability v → M.BestResponse v j →
   M.profit v j ≤ M.profit t a`.
3. `Implements M t a := ⟨hsel, hmin.1.2.2⟩`.
4. `IsOptimalContract M t := ⟨hmin.1.1, _⟩`. Show `IsGreatest {payoff M v | (v) (_ : LL v)} p`:
   - membership: `⟨t, hmin.1.1, payoff_eq himpl⟩`;
   - upper bound: for `LL v`, `exists_implements ⟨z, hz⟩ hv` gives `j` with `Implements M v j`;
     `payoff_eq` rewrites `payoff M v = M.profit v j ≤ p` by `hmax j v hv hj.1.1`.
   Then `OPT M = p` by `IsGreatest.csSup_eq`, and `payoff M t = p` by `payoff_eq`.

**Part 2.** Take `a, t` from Part 1.
1. `M.WeaklyImplementable a := ⟨t, hmin.1.1, hmin.1.2.1⟩`.
2. `lemma6 hM a hwi` (Results/Lemma6) gives `t'` with `hmin' : M.IsMinPay 0 t' a` and the
   cardinality bound — which is exactly the second conjunct.
3. Equal payments: `M.payment t a = M.payment t' a` by `le_antisymm (hmin.2 t' …) (hmin'.2 t …)`
   (both are feasible for the other's LP).
4. `t'` need not *implement* `a` (ties may be broken toward another best response), so argue
   via the payoff:
   - `exists_implements` gives `b` with `Implements M t' b`; `payoff M t' = M.profit t' b`;
   - `a` is a best response to `t'` (`hmin'.1.2.1`), so `hb.1.2 a _ : M.profit t' a ≤ M.profit t' b`;
   - `M.profit t' a = M.profit t a` by step 3 (unfold `Model.profit`), `= OPT` by Part 1;
   - `payoff M t' ≤ OPT` by `isLUB_OPT.1 ⟨t', hmin'.1.1, rfl⟩`.
   So `payoff M t' = OPT`, and `IsOptimalContract M t' := ⟨hmin'.1.1, _⟩`.

## Depends on
- Results: `Lemma6` (`lemma6`), Part 2 only. Optionally `NoRejection` (instead of
  `exists_implements`).
- Definition.lean preliminaries: `exists_implements`, `payoff_eq`, `isLUB_OPT`
- atlas: `Model.exists_optimal_contract_of_zero_cost`, `Model.IsMinPay`,
  `Model.WeaklyImplementable`
- Mathlib: `IsGreatest.csSup_eq`, `le_antisymm`

## Missing preliminaries

None (inline `IsGreatest.csSup_eq`).

## Notes and risks

- Uses A3 (participation and `exists_implements`), and through `lemma6` whatever it needs. Does
  not use A1/A2 except through `lemma6`'s hypothesis `hM`.
- Step 4 of Part 2 is the one subtlety: `IsMinPay` is "up to tie-breaking" (see Showcase table),
  so the sparse `t'` is shown optimal through its payoff, not through implementing `a`.
- `Fintype.card A - 1` is natural subtraction; A3 gives `Nonempty A`, so it is `n − 1`.
- Difficulty: easy (given `lemma6`).
