# Blueprint: DRT Corollary 2 (welfare increases along I_N)

Lean target: `corollary2` in `LinearContractTheory/Results/Corollary2.lean`.
Paper: DRT §3, Corollary 2; proof in App. D.3 ("follows from Corollary 1 and Lemma 1").

## Statement

```lean
theorem corollary2 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i + 1 < N M) : welfare M (e i) ≤ welfare M (e (i + 1))
```

## Paper proof (DRT)

By Corollary 1, `a_i` is on the envelope at some `α < α'` where `a_{i+1}` is; Lemma 1 then gives
`R_i − c_i ≤ R_{i+1} − c_{i+1}`.

## Proposed Lean route

1. `e i, e (i+1) ∈ linImpl M` (`he.2`, `i < i + 1 < N`): pick `α ∈ [0,1]` implementing `e i` and
   `α' ∈ [0,1]` implementing `e (i+1)` (the witnesses in `linImpl`, or `minShare_mem`).
2. `α < α'`: otherwise `α' ≤ α` and `expReward_le_of_implements_linearWage` (see `Corollary1.md`)
   gives `R (e (i+1)) ≤ R (e i)`, contradicting `he.1` (`StrictMonoOn` on `Iio N`).
3. `lemma2` (→) at `α` and at `α'`: `e i` resp. `e (i+1)` are on the envelope.
4. `(lemma1 hM hα.1 hαα' hα'.2 h_env).2 (e (i+1)) h_env'`:
   - `e (i+1) = e i`: rewrite, `le_refl` (this case is in fact impossible, but needs no argument);
   - else the third component is the claim.

## Depends on
- Results: `Lemma1`, `Lemma2`, and `Corollary1` for the helper
  `expReward_le_of_implements_linearWage` (or `Observation2` + `Lemma1` + `Lemma2` directly)
- Definition.lean preliminaries: definitions only
- atlas: none  ·  Mathlib: `StrictMonoOn.lt_iff_lt`, `not_le`

## Missing preliminaries

None beyond `expReward_le_of_implements_linearWage` (proposed in `Corollary1.md`).

## Notes and risks

- Does not need Corollary 1 itself, only the monotonicity helper (B), which uses `lemma1`,
  `lemma2`, `observation2`.
- **A3 not used** (witnesses come from `linImpl` membership); A1 via Lemma 1/Observation 2, A2 via
  Lemma 2/Observation 2. Fine for Theorem 5 with primed variants of those lemmas.
- Difficulty: easy.
