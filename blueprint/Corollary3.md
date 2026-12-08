# Blueprint: DRT Corollary 3 (α_i = α_{i−1,i})

Lean target: `corollary3` in `LinearContractTheory/Results/Corollary3.lean`.
Paper: DRT §3, Corollary 3; proof in App. D.3.

## Statement

```lean
theorem corollary3 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) : minShare M (e i) = chainShare M e i
```

`chainShare M e i := if i = 0 then M.cost (e 0) / expReward M (e 0)
else indiffShare M (e (i - 1)) (e i)`.

## Paper proof (DRT)

By Lemma 2 and Corollary 1, `α_i` is the intersection of `ℓ_{i−1}` and `ℓ_i`, which is at
`α_{i−1,i}`; for `i = 1` it is where `ℓ_1` crosses zero, `c_1 / R_1` (= 0 under A3).

## Proposed Lean route

Write `m i := minShare M (e i)`, `R`, `c` as usual; `hM = ⟨hr, ⟨hinj, hmono⟩, h2, ⟨z, hz⟩⟩`.

**Case `i = 0`.** Show `e 0 = z` and `m 0 = 0`; then `chainShare M e 0 = 0 / R z = 0` by
`zero_div` (no need for `R z ≠ 0`).
1. `z` is the only zero-cost action and has the least `R`: for any `b`, `R b < R z` would give
   `c b < c z = 0` (`hmono`), contradicting `M.cost_nonneg`; so `R z ≤ R b`. Two zero-cost
   actions have equal `R` both ways, hence are equal (`hinj`).
2. At `α = 0` the implemented action (exists by `exists_implements_of_limitedLiability`) is a best
   response of `−c`, so has cost `≤ c z = 0`, i.e. is `z`. So `z ∈ linImpl M` and `0 ∈ S z`; with
   `0 ≤ m` (`Real.sInf_nonneg` / `le_csInf`), `minShare M z = 0` (`csInf_le`).
3. `z = e k` for some `k < N` (`he.2`); `R (e k) ≤ R (e 0)` by step 1, so `k = 0` by `he.1`.

**Case `i ≥ 1`** (`i = j + 1`, `chainShare` unfolds by `if_neg`). Let `s := indiffShare M (e j)
(e i) = (c_i − c_j)/(R_i − R_j)` with `R_i − R_j > 0` (`he.1`).
1. `s ≤ m i`: by `minShare_mem`, `e i` is a best response at `m i`, so
   `m i · R_i − c_i ≥ m i · R_j − c_j`, i.e. `c_i − c_j ≤ m i (R_i − R_j)`; `div_le_iff₀`.
2. `m i ≤ s`: by `le_of_forall_lt_imp_le_of_dense`, show `∀ α < m i, α ≤ s`.
   - `m j ≤ s`: `e j` is a best response at `m j` (`minShare_mem`), so
     `m j (R_i − R_j) ≤ c_i − c_j`; `le_div_iff₀`.
   - If `α < m j`: `α < m j ≤ s`.
   - If `m j ≤ α < m i`: `α ∈ [0,1]` (`0 ≤ m j`, `m i ≤ 1`), and `corollary1` (part 1 at index
     `j`, `j + 1 = i < N`) gives `Implements M (lw α) (e j)`; as in the bullet above, `α ≤ s`.

## Depends on
- Results: `Corollary1` (`corollary1`, `minShare_mem`), `NoRejection`
- Definition.lean preliminaries: `agentUtility_linearWage` / proposed `bestResponse_linearWage_iff`
- atlas: `Model.cost_nonneg` (structure field), `limitedLiability_linearWage`
- Mathlib: `le_of_forall_lt_imp_le_of_dense`, `div_le_iff₀`, `le_div_iff₀`, `csInf_le`,
  `Real.sInf_nonneg`, `zero_div`, `StrictMonoOn.lt_iff_lt`

## Missing preliminaries

- `expReward_le_of_cost_eq_zero (h1 : NoDominatedActions (expReward M) M.cost) {z : A}
  (hz : M.cost z = 0) (b : A) : expReward M z ≤ expReward M b` and
  `eq_of_cost_eq_zero (h1 : NoDominatedActions (expReward M) M.cost) {z z' : A}
  (hz : M.cost z = 0) (hz' : M.cost z' = 0) : z = z'` (Definition.lean; pure A1 facts).
- `minShare_mem` (see `Corollary1.md`).

## Notes and risks

- **`chainShare` at `i = 0`.** The value is `c(e 0)/R(e 0)`. Under A3, `e 0` is the unique
  zero-cost action, so it is `0 / R = 0` even if `R (e 0) = 0` (Lean's `0/0 = 0`), matching
  `minShare = 0`. Only the `i = 0` case uses A3.
- **A3-free (Theorem 5).** Case `i ≥ 1` uses A3 only through Corollary 1 (see its A3-free note).
  Case `i = 0` becomes: `m 0 = c(e 0)/R(e 0)` = the first `α` at which some line is `≥ 0`; with
  all costs `≥ 1` (§5.3), `R (e 0) > 0` (it is IR at some `α ≤ 1`), and the same lower-bound trick
  as in `minShare_mem` gives `m 0 ≥ c/R`; `≤` needs that `e 0` is implemented at `c(e 0)/R(e 0)`,
  i.e. no other line is above there — the A3-free proof needs this extra argument (`e 0` is the
  implemented action at the first IR point, by index monotonicity).
- Difficulty: medium.
