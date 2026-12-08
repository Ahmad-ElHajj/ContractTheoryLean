# Blueprint: DRT Corollary 4 (linear contracts depend only on (R, c))

Lean target: `corollary4` in `LinearContractTheory/Results/Corollary4.lean`.
Paper: DRT §3, Corollary 4; proof in App. D.3.

## Statement

```lean
theorem corollary4 {A' O' : Type*} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O') (hM : IsSetting M) (hM' : IsSetting M') (b : A ≃ A')
    (hR : ∀ a, expReward M' (b a) = expReward M a) (hc : ∀ a, M'.cost (b a) = M.cost a)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ a, Implements M (linearWage M α) a ↔ Implements M' (linearWage M' α) (b a)) ∧
      payoff M (linearWage M α) = payoff M' (linearWage M' α)
```

## Paper proof (DRT)

By Lemma 2, `a(α) = u(α)`, and the upper envelope depends only on the lines `α R_a − c_a`; the
payoffs are `(1 − α) R_{a(α)} = (1 − α) R_{b(a(α))}`.

## Proposed Lean route (direct; Lemma 2 not needed)

1. **Implementation.** Rewrite both sides with the proposed `implements_linearWage_iff`, which
   expresses `Implements M (linearWage M α) a` purely through `α`, `expReward M`, `M.cost`.
   On the `M'` side, every quantifier `∀ x : A'` is turned into `∀ y : A` with
   `b.forall_congr_right` (`Equiv.forall_congr_right : (∀ a, q (e a)) ↔ ∀ b, q b`), then
   `simp only [hR, hc]`. Both sides become syntactically equal.
2. **Payoff.** By cases on `∃ a, Implements M (lw α) a`:
   - yes: `b a` implements in `M'` (step 1); `payoff_eq` on both sides, `profit_linearWage`, `hR a`.
   - no: then no `a'` implements in `M'` either (`a' = b (b.symm a')`, `Equiv.apply_symm_apply`,
     and step 1), so both payoffs are `0` by `payoff_of_forall_not`.

## Depends on
- Results: none
- Definition.lean preliminaries: `payoff_eq`, `payoff_of_forall_not`, `profit_linearWage`,
  `agentUtility_linearWage`
- atlas: none
- Mathlib: `Equiv.forall_congr_right`, `Equiv.apply_symm_apply`

## Missing preliminaries

- `implements_linearWage_iff` (signature in `Lemma2.md`).

## Notes and risks

- `hM`, `hM'` and `hα` are unused: the result holds for every real `α` and any two models. This is
  intended robustness, not a defect; the A3-free and ambiguous-setting (§4, `S.toModel F` for
  different `F`) uses need exactly this generality. Consider also proving the hypothesis-free
  version `corollary4'` (no `IsSetting`, no `hα`) for reuse in Theorem 1/§4.
- Universe: `A'`, `O'` are in their own universes; `Equiv` across universes is fine.
- Difficulty: easy.
