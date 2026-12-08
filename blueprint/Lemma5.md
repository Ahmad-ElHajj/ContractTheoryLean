# Blueprint: DRT Lemma 5 (OPT is at most the top linearly implementable welfare)

Lean target: `lemma5` in `LinearContractTheory/Results/Lemma5.lean`.
Paper: DRT §5.1, Lemma 5 and its proof.

## Statement

```lean
theorem lemma5 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) :
    (∀ a, welfare M a ≤ welfare M (e (N M - 1))) ∧ OPT M ≤ welfare M (e (N M - 1))
```

## Paper proof (DRT)

- Under `α = 1` the agent's utility is the welfare, so the action implemented at `α = 1`
  maximizes welfare.
- By Corollary 1, `a(1) = a_N`.
- IR bounds the principal's payoff by `R_a − c_a` at the implemented action, so
  `OPT ≤ max_a (R_a − c_a) = R_N − c_N`.

## Proposed Lean route

This route was checked with `lake env lean` (scratch file
`/tmp/claude-1000/s/632937414102/scratchpad/bp/S51Test.lean`), with Corollary 1 stubbed by
`sorry`.

1. **`hN : 0 < N M`** (proposed preliminary `N_pos`):
   - `exists_implements hM.2.2.2 (limitedLiability_linearWage M zero_le_one hM.1)` gives an
     action implemented at `α = 1`;
   - so `linImpl M` is nonempty, and `Set.ncard_pos (Set.toFinite _)` concludes.
2. **`e (N−1) ∈ linImpl M`**: `he.2 ▸ ⟨N M − 1, by omega, rfl⟩`.
3. **`minShare M (e (N−1)) ∈ Icc 0 1`** (preliminary `minShare_mem_Icc`):
   - lower bound: `le_csInf` with a nonempty set;
   - upper bound: `csInf_le` with bounded-below witness `0`, followed by the witness `α ≤ 1`.
4. **`Implements M (linearWage M 1) (e (N−1))`**: take
   `((corollary1 M hM he (i := N−1) _ ⟨zero_le_one, le_rfl⟩).2 (by omega)).2`
   and apply it to the bound `minShare ≤ 1` from step 3.
5. **First conjunct.** Apply its `BestResponse` part `h1.1.1 a` and rewrite twice with
   `agentUtility_linearWage`. This gives `1·R_a − c_a ≤ 1·R_N − c_N`. Then
   `simp only [welfare]; linarith`.
6. **Second conjunct.** The proposed preliminary
   `OPT_le_of_welfare_le hM.2.2.2 (first conjunct)`. Its proof (checked):
   - `isLUB_OPT.2`;
   - for each limited-liability `t`, `exists_implements` gives an implemented action;
   - then `payoff_eq` and `profit_le_welfare`.

**Fallback without Corollary 1.** Suppose `a*` is implemented at `α = 1`. Then:
- `a* = e j` for some `j < N`, by `he.2`;
- `a*` maximizes welfare, by step 5 applied to `a*`;
- `welfare (e j) ≤ welfare (e (N−1))` by iterating Corollary 2 (induction on `N − 1 − j`).

## Depends on

- Results: `Corollary1.lean` (`corollary1`); for the fallback, `Corollary2.lean` instead.
- Definition.lean:
  - `exists_implements`, `payoff_eq`, `profit_le_welfare`, `isLUB_OPT`;
  - `agentUtility_linearWage`, `minShare`, `linImpl`, `N`, `IsLinImplEnum`.
- atlas: `limitedLiability_linearWage`.
- Mathlib: `Set.ncard_pos`, `Set.toFinite`, `csInf_le`, `le_csInf`.

## Missing preliminaries

(All are Definition-level; none needs a Results file.)
- `OPT_le_of_welfare_le (hz : HasZeroCostAction M.cost) {v : ℝ} (h : ∀ a, welfare M a ≤ v) :
  OPT M ≤ v`. This is also used by Theorems 3 and 7.
- `N_pos (hM : IsSetting M) : 0 < N M`.
- `IsLinImplEnum.mem_linImpl (he : IsLinImplEnum M e) {i} (hi : i < N M) : e i ∈ linImpl M`,
  by `he.2 ▸ ⟨i, hi, rfl⟩`.
- `minShare_mem_Icc {a} (ha : a ∈ linImpl M) : minShare M a ∈ Set.Icc 0 1` and
  `minShare_le {a α} (hα : α ∈ Set.Icc 0 1) (h : Implements M (linearWage M α) a) :
  minShare M a ≤ α`.

  These are the order-theoretic half of `minShare_mem` in `Corollary1.md`.

## Notes and risks

- **Easy.** The proof is checked modulo Corollary 1.
- **`N M − 1`** is natural-number subtraction. `N_pos` makes it safe; every `omega` call needs
  `hN` in context.
