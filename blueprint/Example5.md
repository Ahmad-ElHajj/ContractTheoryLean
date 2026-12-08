# Blueprint: DRT Example 5 (binomial distributions satisfy MLRP)

Lean target: `example5` in `LinearContractTheory/Results/Example5.lean`.
Paper: DRT App. B.1, Example 5.

## Statement

```lean
theorem example5 {m : ℕ} (M : Model A (Fin m)) (p : A → ℝ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hlaw : ∀ a (j : Fin m), (M.law a).weights j =
      (m - 1).choose j * p a ^ (j : ℕ) * (1 - p a) ^ (m - 1 - j))
    (hc : ∀ a a', M.cost a < M.cost a' → p a < p a') : MLRP M
```

## Paper proof (DRT)

"One can verify" that the ratio `C(m−1,j−1) p^{j−1}(1−p)^{m−j} / (C(m−1,j−1) q^{j−1}(1−q)^{m−j})`
increases in `j` when `p > q`. The ratio is `(p/q)^{j−1} ((1−p)/(1−q))^{m−j}`.

## Proposed Lean route

Fix `a a'` with `M.cost a < M.cost a'`. Write `p = p a`, `q = p a'`, so `p < q` by `hc`. Fix
`j < j'` in `Fin m`, and write `C_i = ((m-1).choose i : ℝ)`.

1. Write `j' = j + d + 1` with `Nat.exists_eq_add_of_lt` (on the values `j.val < j'.val`). Set
   `e = m − 1 − j'`. Then `m − 1 − j = e + (d + 1)`, by `omega` from `j' < m`.
2. After `hlaw` and `pow_add`, both sides have the common factor
   `K = C_j C_{j'} q^j p^j (1−q)^e (1−p)^e`:
   ```
   LHS = F_{a'} j · F_a j' = K · ((1−q) p)^(d+1)
   RHS = F_{a'} j' · F_a j = K · (q (1−p))^(d+1)
   ```
   Prove each equality with `rw [pow_add, mul_pow]` and `ring`.
3. `0 ≤ (1−q) p ≤ q (1−p)`: the inequality is `p ≤ q`, because `p q` cancels. Then
   `pow_le_pow_left₀` gives `((1−q)p)^(d+1) ≤ (q(1−p))^(d+1)`.
4. `0 ≤ K`: use `Nat.cast_nonneg`, `pow_nonneg`, and `hp` for `0 ≤ p, q ≤ 1`. Conclude with
   `mul_le_mul_of_nonneg_left`.

## Depends on

- Results: none.
- Definition.lean: `MLRP`, `LikelihoodRatioMonotone`.
- atlas: none.
- Mathlib: `Nat.exists_eq_add_of_lt`, `pow_add`, `mul_pow`, `pow_le_pow_left₀`,
  `mul_le_mul_of_nonneg_left`, `Nat.cast_nonneg`, `omega`.

## Missing preliminaries

None.

## Notes and risks

- The only friction is the exponents, which use ℕ subtraction (`m − 1 − ↑j`), and the casts
  `Fin m → ℕ → ℝ`. Rewrite the exponents to `e + (d+1)` before calling `ring`, because `ring`
  does not see through truncated subtraction.
- `m = 0` cannot occur, since `Fin 0` is empty and carries no simplex. The proof never needs to
  exclude it: `j < j'` already gives `m ≥ 2`.
- `hlaw` together with the simplex total implicitly asserts the binomial theorem. The proof does
  not need it.
- Difficulty: easy to medium (bookkeeping only).
