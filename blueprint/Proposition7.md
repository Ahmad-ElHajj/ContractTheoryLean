# Blueprint: DRT Proposition 7 (two outcomes give a top-only optimal contract)

Lean target: `proposition7` in `LinearContractTheory/Results/Proposition7.lean`.
Paper: DRT App. C, Proposition 7 (uses Lemma 7, Proposition 6 and Proposition 2).

## Statement

```lean
theorem proposition7 (hM : IsOrderedSetting M) (hm : Fintype.card O = 2) :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t
```

## Paper proof (DRT)

With outcomes `ℓ < h`, `F_{i,h}` strictly increases in `R_i`, so MLRP holds (Example 3). Let `a_i`
be optimally implementable.

- If `i = 1`, the zero contract is optimal.
- If `i = n`, apply Lemma 7.
- Otherwise `a_i` satisfies CDFP and Proposition 6 applies. If CDFP failed, there would be
  `i' < i < i''` and `λ` with `c_i = λ c_{i'} + (1−λ) c_{i''}` and
  `F_{i,h} < λ F_{i',h} + (1−λ) F_{i'',h}`. Some `λ' > λ` matches `F_{i,h}` exactly at a cost below
  `c_i`. By Proposition 2, `a_i` is then not implementable, a contradiction.

## Proposed Lean route

Reduce everything to Proposition 6: show MLRP and show that the optimal action is CDFP. With that,
the cases `i = 1` and `i = n` need no separate treatment (CDFP holds trivially there).

1. **Two outcomes.** Let `e := Fintype.orderIsoFinOfCardEq O hm : Fin 2 ≃o O`, with
   `ℓ = e 0 < h = e 1`. `IsTop h` holds, every `o` is `ℓ` or `h`, and
   `∑ o, f o = f ℓ + f h` (`Fintype.sum_equiv e.toEquiv` and `Fin.sum_univ_two`). Local lemma:
   `M.payment t b = t ℓ + p_b (t h − t ℓ)` with `p_b = (M.law b).weights h`. This is the general-`O`
   analogue of atlas `payment_fin_two`; use `total_of_fintype` for `F_b ℓ = 1 − p_b`.
2. **`p` strictly increases with cost.**
   - `R_b = x_ℓ + p_b (x_h − x_ℓ)`, with `x_ℓ ≤ x_h` (`Monotone M.reward`).
   - If `c_b < c_{b'}`, then `R_b < R_{b'}` (**P3**). This forces `x_ℓ < x_h` and then
     `p_b < p_{b'}`.
3. **MLRP.** The pair `ℓ < h` is the only one, and the goal `(1−q) p ≤ q (1−p)` follows from
   `p ≤ q` as in `Example3.md`. `example3` itself is stated for `Fin 2`. Transporting the whole
   `Model` along `e` costs more than repeating these three lines, so prove MLRP inline (or as a
   private `mlrp_of_card_two`).
4. **An optimal contract.** `optimalContract_exists` (`Results/OptimalContract.lean`) gives
   `a, t` with `Implements M t a` and `IsOptimalContract M t`.
5. **`CDFP M a`.** Intro `a' a'' θ hθ hcost`. By step 1, `FirstOrderDominates` reduces to two
   facts. At `ℓ`, both totals are `1`. At `h`, we need `θ p' + (1−θ) p'' ≤ p_a`.
   - Degenerate cases. If `a' = a''`, or `θ ∈ {0,1}`, or `a ∈ {a', a''}`, then injective costs
     (**P3**) force the mixture to be `F_a` or the claim to be trivial. Otherwise assume
     `c' < c_a < c''` (swap `a'` and `a''` with `θ ↔ 1−θ` if needed), so `p' < p_a < p''`.
   - Main case. Suppose `p_a < θ p' + (1−θ) p''`. Put `λ' = (p'' − p_a)/(p'' − p') ∈ (θ, 1)`.
     Then `λ' p' + (1−λ') p'' = p_a`, and `C := λ' c' + (1−λ') c'' < c_a`.
   - Direct contradiction, without Proposition 2. `a` is a best response to `t` (`hta.1.1`).
     By step 1 the payment is affine in `p`, so
     `λ' U_t(a') + (1−λ') U_t(a'') = P_a(t) − C > P_a(t) − c_a = U_t(a)`. But both
     `U_t(a') ≤ U_t(a)` and `U_t(a'') ≤ U_t(a)`, a contradiction.
   - DRT's route (Proposition 2) instead builds a `StdSimplex` on `{j // j ≠ a}` with
     `StdSimplex.duple ⟨a', _⟩ ⟨a'', _⟩ …` and applies `proposition2`
     (`Results/Proposition2.lean`), or atlas `Model.weaklyImplementable_iff_no_cheaperRivalMixture`.
     That needs `expectedUtility` over `duple` and equality of the whole law, which is more API
     work for the same content. Prefer the direct argument.
6. Conclude with `proposition6 M hM hmlrp ⟨a, t, hcdfp, ht, hta⟩` (`Results/Proposition6.lean`).

## Depends on

- Results: `Results/Proposition6.lean` (`proposition6`), `Results/OptimalContract.lean`
  (`optimalContract_exists`). Optional: `Results/Proposition2.lean` (`proposition2`), DRT's
  route for step 5.
- Definition.lean: `CDFP`, `FirstOrderDominates`, `MLRP`, `IsOrderedSetting`.
- atlas: `Model.bestResponse_iff`, `payment_fin_two` (as a model for the local lemma).
- Mathlib: `Fintype.orderIsoFinOfCardEq`, `Fintype.sum_equiv`, `Fin.sum_univ_two`,
  `StdSimplex.total_of_fintype`, `div_le_iff₀`, `le_div_iff₀`.

## Missing preliminaries

- **P3** `NoDominatedActions.cost_lt_iff` and `cost_injective` (`Proposition5.md`).
- Local to this file (not for `Definition.lean`):
  `payment_of_card_two : IsTop h → ℓ ≠ h → (∀ o, o = ℓ ∨ o = h) →
  M.payment t b = t ℓ + (M.law b).weights h * (t h − t ℓ)`.

## Notes and risks

- The `IsOrderedSetting` hypotheses are needed as follows:
  - A1 links cost to `p`;
  - A3 is used inside Proposition 6;
  - reachability is used inside Proposition 6;
  - `Monotone M.reward` is used in step 2. With `x_ℓ > x_h`, `p` would decrease in cost.
- If `x_ℓ = x_h`, `R` is constant, so A1 forces `|A| = 1`. MLRP is vacuous and CDFP is trivial;
  steps 2–5 handle this automatically, because the main case never arises.
- `FirstOrderDominates` at `k = ℓ` needs the mixture total
  `θ·1 + (1−θ)·1 = 1`, by `total_of_fintype`.
- Difficulty: medium (mostly two-outcome bookkeeping on an abstract `O`).
