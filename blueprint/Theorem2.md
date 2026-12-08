# Blueprint: DRT Theorem 2 (linear contracts lose at most a factor N)

Lean target: `theorem2`, `theorem2_welfare` in `LinearContractTheory/Results/Theorem2.lean`.
Paper: DRT §5.1 (Theorem 2, chain (5)). It uses §3 (Corollaries 1–3) and §5.1 (Observation 6,
Lemmas 4–5).

## Statement

```lean
theorem theorem2 (hM : IsSetting M) : OPT M ≤ N M * ALG M ∧ N M ≤ Fintype.card A
theorem theorem2_welfare (hM : IsSetting M) (a : A) : welfare M a ≤ N M * ALG M
```

## Paper proof (DRT)

Chain (5):

```
OPT ≤ R_N − c_N                  (Lemma 5)
    ≤ ∑_{i≤N} (1 − α_{i−1,i}) R_i (Lemma 4)
    = ∑_{i≤N} (1 − α_i) R_i       (Corollary 3)
    ≤ N · max_i (1 − α_i) R_i
    = N · ALG
```

`N ≤ n` holds because `I_N ⊆ A_n`. The welfare version replaces the first step with
`R_a − c_a ≤ R_N − c_N` (first half of Lemma 5).

## Proposed Lean route (DRT's chain)

This route was checked with `lake env lean` (scratch file
`/tmp/claude-1000/s/632937414102/scratchpad/bp/S51Test.lean`). Corollaries 1–3 and
`exists_linImplEnum` were stubbed by `sorry`; everything else compiles.

1. Fix an enumeration: `obtain ⟨e, he⟩ := exists_linImplEnum M hM`.
2. **Key lemma `top_le`:** `welfare M (e (N M − 1)) ≤ N M * ALG M`.
   - `hN := N_pos M hM` (see `Lemma5.md`).
   - Use `lemma4 M hM he (k := N M − 1)`, then rewrite `N M − 1 + 1 = N M`.
   - Bound each term by `Finset.sum_le_sum`. For `i < N`:
     - rewrite `← corollary3 M hM he hi` (so `chainShare` becomes `minShare`);
     - rewrite `← profit_linearWage`;
     - rewrite `← payoff_eq (implements_minShare …)`;
     - then `isLUB_ALG.1 ⟨_, (minShare_mem_Icc …).1, rfl⟩`.
   - Close with `Finset.sum_const`, `Finset.card_range`, `nsmul_eq_mul`; plain `simp` does it.
3. **`implements_minShare`**: `Implements M (linearWage M (minShare M (e i))) (e i)` for `i < N`.
   This is DRT's "`α_i` implements `a_i`", which comes from Corollary 1 at `α := minShare (e i)`.
   - If `i + 1 < N`: Corollary 1 at the witness `α₀` gives `minShare (e i) ≤ α₀ < minShare (e (i+1))`,
     so its first clause applies at `minShare (e i)`.
   - If `i + 1 = N`: use its second clause.

   This is exactly `minShare_mem` in `Corollary1.md`; use whichever lands first.
4. **`theorem2`**:
   - `(lemma5 M hM he).2.trans (top_le …)`;
   - `N M ≤ Fintype.card A` by `rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _`.
5. **`theorem2_welfare`**: `((lemma5 M hM he).1 a).trans (top_le …)`.

### Fallback: self-contained route (old blueprint)

If the §3 files lag, the old envelope route avoids `IsLinImplEnum` entirely. Let
`g(α) := max_a (α R_a − c_a)` on `[0, 1]`, and construct greedy breakpoints
`0 = β₀ < ⋯ < β_K = 1` with distinct actions `b_k` implemented at `β_{k−1}`. Then telescope:
`g(1) − g(0) ≤ ∑ (1 − β_{k−1}) R_{b_k} ≤ K · ALG`, with `K ≤ N`.

It needs closedness of best-response sets (pattern: atlas `exists_optimal_bounded_share`) and a
well-founded recursion. It is not recommended now that the §3 files exist.

## Depends on

- Results:
  - `Lemma4.lean`, `Lemma5.lean`;
  - `Corollary1.lean` (for `implements_minShare` / `minShare_mem`), `Corollary3.lean`;
  - `LinImplEnum.lean` (`exists_linImplEnum`).
- Definition.lean: `payoff_eq`, `profit_linearWage`, `isLUB_ALG`, `N`, `minShare`.
- Mathlib:
  - `Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_range`, `nsmul_eq_mul`;
  - `Set.ncard_le_card`, `Nat.card_eq_fintype_card`.

## Missing preliminaries

- `N_pos`, `IsLinImplEnum.mem_linImpl`, `minShare_mem_Icc`, `minShare_le` (Definition-level;
  see `Lemma5.md`).
- `implements_minShare (hM) (he : IsLinImplEnum M e) {i} (hi : i < N M) :
  Implements M (linearWage M (minShare M (e i))) (e i)`. It needs Corollary 1, so it lives in
  `Corollary1.lean` (as `minShare_mem`) or here.

## Notes and risks

- **Easy** given §3. All difficulty sits in Corollaries 1–3 and `exists_linImplEnum`.
- **`ALG` may be attained elsewhere.** Only `payoff ≤ ALG` is used, so no attainment lemma is
  needed.
- **`N ≤ card A`** is pure cardinality; it does not need `hM`.
