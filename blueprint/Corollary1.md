# Blueprint: DRT Corollary 1 (the intervals [α_i, α_{i+1}) on which a_i is implemented)

Lean target: `corollary1` in `LinearContractTheory/Results/Corollary1.lean`.
Paper: DRT §3, Corollary 1 (eq. (1)); proof in App. D.3.

## Statement

```lean
theorem corollary1 (hM : IsSetting M) {e : ℕ → A} (he : IsLinImplEnum M e) {i : ℕ}
    (hi : i < N M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (i + 1 < N M → (Implements M (linearWage M α) (e i) ↔
      minShare M (e i) ≤ α ∧ α < minShare M (e (i + 1)))) ∧
    (i + 1 = N M → (Implements M (linearWage M α) (e i) ↔ minShare M (e i) ≤ α))
```

## Paper proof (DRT)

`a(·)` is onto `I_N` and equals `u(·)` (Lemma 2); each segment appears once on the envelope and
segments appear in order of `R` (Lemma 1); so `a_i` is implemented on a consecutive range starting
at `α_i`, immediately followed by the range of `a_{i+1}`; the last range ends at `1`.

## Proposed Lean route

Write `lw := linearWage M`, `S a := {α ∈ [0,1] | Implements M (lw α) a}` (so `minShare M a =
sInf (S a)`), `m i := minShare M (e i)`. Three auxiliary lemmas (state them in this file, public,
since Corollaries 2–3, Lemma 4–5 and Theorem 2 reuse them):

- **(U) unique implemented action.** For `α ∈ [0,1]` exactly one `a` with `Implements M (lw α) a`:
  existence `exists_implements_of_limitedLiability` (`NoRejection`) with
  `limitedLiability_linearWage`; uniqueness `observation2`. It lies in `linImpl M`, hence equals
  `e k` for some `k < N M` (`he.2`).
- **(B) monotonicity.** `expReward_le_of_implements_linearWage`: `0 ≤ α ≤ α' ≤ 1`, `a` implemented
  at `α`, `a'` at `α'` ⟹ `R a ≤ R a'`. Proof: if `α = α'`, `observation2`; else `lemma2` (→) at
  `α`, then `lemma1` second conjunct with `lemma2` (→) at `α'`. Corollary: index monotonicity —
  `e j` at `α`, `e k` at `α'`, `α ≤ α'`, `j k < N` ⟹ `j ≤ k` (via `he.1` and
  `StrictMonoOn.lt_iff_lt`).
- **(C) attainment.** `minShare_mem`: `a ∈ linImpl M` ⟹ `minShare M a ∈ [0,1] ∧
  Implements M (lw (minShare M a)) a`. Proof: `S a` nonempty, bounded below by `0`; `m := sInf`,
  `0 ≤ m` (`le_csInf`), `m ≤ 1` (`csInf_le` at a witness). By (U) some `b` is implemented at
  `m`; suppose `b ≠ a`. Every `α ∈ S a` has `α > m` (if `α = m`, `observation2` gives `b = a`), so
  (B) gives `R b ≤ R a`, hence `R b < R a` (A1). Each such `α` makes `a` a best response:
  `α (R a − R b) ≥ c a − c b`, i.e. `α ≥ s := (c a − c b)/(R a − R b)` (`div_le_iff₀`). So `s` is a
  lower bound of `S a`, `s ≤ m` (`le_csInf`), and therefore `U m a ≥ U m b`; with `b` best at `m`,
  `U m a = U m b`. Now `lemma2` (→) at `m` for `b`: the tie clause gives `R a ≤ R b`, contradiction.

**Main proof.** Fix `α ∈ [0,1]`; let `e k` be implemented at `α` (U).
1. (→), both parts: `e i` implemented at `α` ⟹ `α ∈ S (e i)` ⟹ `m i ≤ α` (`csInf_le`, bounded
   below by `0`).
2. (→), `α < m (i+1)`: if `m (i+1) ≤ α`, (C) makes `e (i+1)` implemented at `m (i+1) ≤ α`; index
   monotonicity gives `i + 1 ≤ i`. Contradiction.
3. (←): `m i ≤ α` (and `α < m (i+1)` in part 1). Compare `k` with `i`:
   - `k < i`: every `β ∈ S (e i)` satisfies `β > α` (else index monotonicity gives `i ≤ k`), so
     `α` is a lower bound and `m i ≥ α`, hence `m i = α`; by (C) `e i` is implemented at `α`,
     so `e k = e i` by (U), `k = i` (injectivity of `e` on `Iio N` from `he.1`). Contradiction.
   - `k > i`: in part 2 impossible (`k < N = i + 1`). In part 1: if `k = i + 1`, then
     `m (i+1) ≤ α` (step 1 for `i+1`), contradiction; if `k > i + 1`, every `β ∈ S (e (i+1))`
     satisfies `β < α` (index monotonicity), and `S (e (i+1))` is nonempty, so `m (i+1) < α`.
     Contradiction.
   - `k = i`: done.

## Depends on
- Results: `NoRejection`, `Observation2`, `Lemma1`, `Lemma2`
- Definition.lean preliminaries: definitions `linImpl`, `minShare`, `IsLinImplEnum`
- atlas: `limitedLiability_linearWage`
- Mathlib: `csInf_le`, `le_csInf`, `exists_lt_of_csInf_lt`, `StrictMonoOn.lt_iff_lt`,
  `div_le_iff₀`, `le_div_iff₀`

## Missing preliminaries

(Proof infrastructure, depending on Results, so in this file or a small helper file imported by
Corollaries 1–3 and §5.)
- `existsUnique_implements_linearWage (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α) :
  ∃! a, Implements M (linearWage M α) a` (could live in `Observation2.lean`).
- `expReward_le_of_implements_linearWage (hM : IsSetting M) {α α' : ℝ} (hα : 0 ≤ α)
  (hαα' : α ≤ α') (hα' : α' ≤ 1) {a a' : A} (ha : Implements M (linearWage M α) a)
  (ha' : Implements M (linearWage M α') a') : expReward M a ≤ expReward M a'`
- `minShare_mem (hM : IsSetting M) {a : A} (ha : a ∈ linImpl M) :
  minShare M a ∈ Set.Icc (0 : ℝ) 1 ∧ Implements M (linearWage M (minShare M a)) a`
- `IsLinImplEnum.injOn (he : IsLinImplEnum M e) : Set.InjOn e (Set.Iio (N M))` and
  `IsLinImplEnum.exists_eq (he) (ha : a ∈ linImpl M) : ∃ k < N M, e k = a` (one-liners from the
  definition).

## Notes and risks

- (C) is the real content: the set `S a` is *not* closed in general (at a crossing the tie goes to
  the higher-`R` action, so `S a` is `[α_a, α_{next})`), but its *left* end is attained. The
  proof above avoids topology by using the explicit lower bound `s`.
- A3 enters only through (U) existence. **A3-free variant (Theorem 5):** the IR region of linear
  contracts is an up-set (first conjunct of `lemma1` + `lemma2`), so existence holds for
  `α ≥ m 0`, which covers every point used in the main proof (`α ≥ m i ≥ m 0`). In (C), existence
  at `m` follows because `a` itself is IR at `m`: every `α ∈ S a` has `α R a ≥ c a`, so the same
  lower-bound trick gives `m R a ≥ c a` (if `R a = 0` then `c a = 0`); then
  `exists_onUpperEnvelope` + `lemma2`. Lemma 1/2 and Observation 2 are A3-free already.
- Mind `ℕ` arithmetic: `i + 1 = N M` vs `i < N M`; `e (i+1)` membership needs `i + 1 < N M`.
- Difficulty: medium (mostly order bookkeeping; (C) is ~30 lines).
