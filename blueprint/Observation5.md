# Blueprint: DRT Observation 5 (affine contracts are dominated by linear ones)

Lean target: `observation5` in `LinearContractTheory/Results/Observation5.lean`.
Paper: DRT §4.2, Observation 5; proof in Appendix E.

## Statement

```lean
theorem observation5 (M : Model A O) (hM : IsSetting M) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁) : payoff M (affineWage M α₀ α₁) ≤ payoff M (linearWage M α₁)
```

## Paper proof (DRT)

The upper envelope of the lines `α₀ + α₁ R_a − c_a` is that of `α₁ R_a − c_a` shifted up by
`α₀`. So the affine contract `(α₀, α₁)` and the linear contract `α₁` implement the same action
(Lemma 2, for any `α₁ ≥ 0`), and the linear contract pays `α₀ ≥ 0` less for it.

## Proposed Lean route

A direct computation; it does not go through Lemma 2 (and so has no `α₁ ≤ 1` restriction).

1. **Payments** (new preliminary `payment_affineWage`):
   `M.payment (affineWage M α₀ α₁) a = α₀ + α₁ * expReward M a`. Unfold `Model.payment`,
   `expectedUtility`, `affineWage`; `mul_add`, `Finset.sum_add_distrib`, `← Finset.sum_mul`
   with `(M.law a).total_of_fintype`, and `Finset.mul_sum` for the second term. Together with
   `payment_linearWage`:
   - `agentUtility (affine) j = agentUtility (linear α₁) j + α₀`;
   - `profit (affine) j = profit (linear α₁) j − α₀`.
2. **Same selected action.** Constant shifts of agent utility and of profit preserve
   `BestResponse` and `Selected` (unfold both; `linarith`). Prove only the direction needed:
   `M.Selected (affineWage M α₀ α₁) b → M.Selected (linearWage M α₁) b`.
3. **Some action is implemented by the affine contract.** It has limited liability
   (`add_nonneg h₀ (mul_nonneg h₁ (hM.1 j))`), so `exists_implements hM.2.2.2` gives `b` with
   `Implements M (affineWage M α₀ α₁) b`.
4. **`b` is implemented by the linear contract.** Use step 2 for `Selected`. For IR, use
   `M.participates_of_zero_cost (limitedLiability_linearWage M h₁ hM.1) hz hsel.1`, where `hz`
   comes from `hM.2.2.2`.
5. `payoff_eq` on both sides: `payoff (affine) = profit (linear) b − α₀ ≤ profit (linear) b =
   payoff (linear)`.

## Depends on
- Results: none.
- Definition.lean preliminaries: `exists_implements`, `payoff_eq`, `affineWage`.
- atlas: `payment_linearWage`, `limitedLiability_linearWage`, `Model.participates_of_zero_cost`,
  `Model.payment`, `Model.agentUtility`, `Model.profit`, `Model.Selected`,
  `Model.BestResponse`.  ·  Mathlib: `Finset.sum_add_distrib`, `Finset.sum_mul`,
  `Finset.mul_sum`, `StdSimplex.total_of_fintype`.

## Missing preliminaries

```lean
/-- The affine contract `(α₀, α₁)` pays `α₀ + α₁ R_a` in expectation. -/
theorem payment_affineWage (M : Model A O) (α₀ α₁ : ℝ) (a : A) :
    M.payment (affineWage M α₀ α₁) a = α₀ + α₁ * expReward M a
```

Optionally the general shift fact, if other files need it:

```lean
theorem selected_of_payment_eq_add {M : Model A O} {s t : O → ℝ} (k : ℝ)
    (h : ∀ a, M.payment t a = M.payment s a + k) {a : A} (ha : M.Selected s a) :
    M.Selected t a
```

## Notes and risks

- Only `hM.1` (nonnegative rewards) and A3 are used; A1 and A2 play no role.
- No `α₁ ≤ 1` restriction is needed (DRT's footnote 13 covers the same point).
- Difficulty: easy.
