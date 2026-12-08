# Blueprint: DRT Theorem 4 (the O(log H) bound in the range of expected rewards)

Lean target: `theorem4` in `LinearContractTheory/Results/Theorem4.lean`.
Paper: DRT §5.2 (Theorem 4, its proof, Claim 5). The proof reuses §3 (Lemmas 4–5, Observation 6,
Corollaries 2–3) and the chain (5) of Theorem 2.

## Statement

```lean
theorem theorem4 [Fintype A] (hM : IsSetting M) {H : ℝ}
    (hR : ∀ a, expReward M a ∈ Set.Ico 1 H) :
    (∀ a, welfare M a ≤ 2 * rewardBuckets M * ALG M) ∧ OPT M ≤ 2 * rewardBuckets M * ALG M ∧
      rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊
```

`rewardBuckets M = ncard {k | ∃ a, R_a ∈ [2^k, 2^{k+1})}` counts the buckets of **all** actions;
the proof only needs the buckets of `I_N`, and there are no more of those (monotonicity of `ncard`).

## Paper proof (DRT)

Bucket `I_N` by `R`. In bucket `k`, `l(k)` and `h(k)` are the actions with the lowest and highest
`R`, so `R_{h(k)} < 2 R_{l(k)}` and `h(k−1) + 1 = l(k)`. A version of Lemma 4 over the bucket tops
`h(1) < ⋯ < h(K)`, with Lemma 5, gives (9): `OPT ≤ R_{h(K)} − c_{h(K)} ≤ ∑_k (1 − α_{h(k−1),h(k)}) R_{h(k)}`.
**Claim 5:** `α_{h(k−1),h(k)} ≥ α_{l(k)}`. Proof by contradiction: at `α_{l(k)}` the agent is
indifferent between `l(k) − 1` and `l(k)` (Corollary 3), so if the share were smaller, `h(k)`
would beat `l(k)` at `α_{l(k)}`, which implements `l(k)`. Hence
`OPT ≤ ∑_k (1 − α_{l(k)}) R_{h(k)} < 2 ∑_k (1 − α_{l(k)}) R_{l(k)} ≤ 2K · ALG`.

For `k = 1` DRT implicitly use `α_{h(0),h(1)} = 0`; under A3 this is harmless, since `α_{l(1)} = 0`.

## Proposed Lean route

Write `R i := expReward M (e i)`, `c i := M.cost (e i)`, `α i := chainShare M e i`,
`P i := (1 − α i) R i`. The shared lemmas (B1)–(B7) are listed under *Missing preliminaries*.
They are stated without A3, so that `Theorem5.md` reuses them verbatim.

1. **Bucket count (third conjunct).** `rewardBuckets M = (bucketSet (expReward M)).ncard` (`rfl`).
   Apply (B2) with `hf a := (hR a).2`.
2. **Enumeration.** `obtain ⟨e, he⟩ := exists_linImplEnum M hM` (`Results/LinImplEnum.lean`).
   `0 < N M`. By A3, `linearWage M 0` (limited liability: `limitedLiability_linearWage`) implements
   some action (`exists_implements`), and that action lies in `linImpl M`. So `linImpl M` is
   nonempty and finite, and `Set.ncard_pos` applies.
3. **Per-bucket bound.** Let `b i := bucketIdx (R i)` (B1; `R i ≥ 1` by `hR`). Fix `l ≤ j < N` with
   `b l = b j`. By (B4),
   `welfare (e j) − (if l = 0 then 0 else welfare (e (l−1))) ≤ (1 − α l) · R j`.
   Same bucket: `R j < 2^{b j + 1} = 2 · 2^{b l} ≤ 2 R l` (B1). With `0 ≤ 1 − α l` (B3), the right
   side is `≤ 2 (1 − α l) R l = 2 P l ≤ 2 ALG` (B5).
   - (B4) contains Claim 5 in DRT's form: the share from `e (l − 1)` to `e j` is at least `α l`.
     For `l = 0` it uses the "origin" `(R, c) = (0, 0)` and the share `c_j / R_j ≥ α 0`. This is the
     repair `Theorem5.md` needs. Under A3, `α 0 = 0`, which is DRT's argument.
4. **Telescoping over buckets.** Apply (B6) with `w i := welfare M (e i)`, `B := 2 · ALG M`
   (`B ≥ 0` by `ALG_nonneg`). This gives
   `welfare (e (N−1)) ≤ 2 ALG · #((range N).image b)`.
5. **From `I_N`'s buckets to all buckets.** `(range N).image b ⊆ bucketSet (expReward M)`, by (B1)
   applied to `e i`. This set is finite by (B2), so `Set.ncard_le_ncard` and
   `Set.ncard_coe_finset` give `#image ≤ rewardBuckets M`. Multiply by `2 · ALG ≥ 0`.
6. **Conclude.** `lemma5 M hM he` (`Results/Lemma5.lean`):
   `∀ a, welfare a ≤ welfare (e (N−1))` gives conjunct 1, and `OPT ≤ welfare (e (N−1))` gives
   conjunct 2. Casts: `(2 : ℝ) * ↑(rewardBuckets M) * ALG M`, by `push_cast` and
   `mul_le_mul_of_nonneg_right`.

Departure from DRT: none in the statement. The proof generalizes Claim 5 to "first action of a
bucket vs. any later action of the bucket". It avoids `h(k)`/`l(k)` indexing by strong induction
(B6), with `l` the first index of `j`'s bucket.

## Depends on
- Results: `LinImplEnum` (`exists_linImplEnum`), `Lemma5` (`lemma5`), `Corollary2` (`corollary2`,
  welfare increasing along `e`), `Corollary3` (`corollary3`), `Corollary1` (proposed
  `minShare_mem`, the attainment of `minShare`; see `Corollary1.md`).
- Definition.lean preliminaries: `payoff_eq`, `profit_linearWage`, `agentUtility_linearWage`,
  `isLUB_ALG`, `exists_implements`, `chainShare`, `indiffShare`.
- atlas: `limitedLiability_linearWage`, `Model.payment_nonneg`.
- Mathlib: `Nat.lt_ceil`, `Real.lt_logb_iff_rpow_lt`, `Real.rpow_natCast`, `Real.rpow_logb`,
  `Real.rpow_le_rpow_left_iff`, `Real.logb_nonneg`, `Nat.floor_le`, `Nat.lt_floor_add_one`,
  `Set.ncard_le_ncard`, `Set.ncard_coe_finset`, `Set.ncard_Iio_nat`, `Finset.range_add_one`,
  `Finset.card_insert_of_notMem`, `Nat.find`, `Nat.strong_induction_on`.

## Missing preliminaries

Pure bucket arithmetic goes into `Definition.lean`: (B1), (B2), (B6), `ALG_nonneg` and
`payoff_le_ALG`. The chain lemmas (B3)–(B5) use `Results` (attainment, Corollary 3), so they go in
a helper module **`LinearContractTheory/BucketChain.lean`**, imported by `Theorem4.lean` and
`Theorem5.lean`. All are stated without A3. `hr : ∀ j, 0 ≤ M.reward j`,
`h1 : NoDominatedActions (expReward M) M.cost`, `he : IsLinImplEnum M e`.

- (B1) `noncomputable def bucketIdx (x : ℝ) : ℕ := ⌊Real.logb 2 x⌋₊` and
  `mem_Ico_bucketIdx {x : ℝ} (hx : 1 ≤ x) : x ∈ Set.Ico ((2:ℝ) ^ bucketIdx x) (2 ^ (bucketIdx x + 1))`.
- (B2) `def bucketSet {ι} (f : ι → ℝ) : Set ℕ := {k | ∃ i, f i ∈ Set.Ico ((2:ℝ) ^ k) (2 ^ (k + 1))}`.
  This makes `rewardBuckets M = (bucketSet (expReward M)).ncard` and
  `costBuckets M = (bucketSet M.cost).ncard` hold by `rfl`. Also
  `bucketSet_subset_Iio {f : ι → ℝ} {H : ℝ} (hf : ∀ i, f i < H) : bucketSet f ⊆ Set.Iio ⌈Real.logb 2 H⌉₊`
  and `ncard_bucketSet_le (hf : ∀ i, f i < H) : (bucketSet f).ncard ≤ ⌈Real.logb 2 H⌉₊`.
- (B3) `implements_chainShare (hr) (h1) (he) {i} (hi : i < N M) :
  chainShare M e i ∈ Set.Icc (0:ℝ) 1 ∧ Implements M (linearWage M (chainShare M e i)) (e i)`.
  Under A1–A3 it follows from `minShare_mem` and `corollary3`. The A3-free proof is in
  `Theorem5.md` (step 0).
- (B4) `welfare_sub_le_chainShare (hr) (h1) (he) {l j} (hlj : l ≤ j) (hj : j < N M) :
  welfare M (e j) - (if l = 0 then 0 else welfare M (e (l - 1))) ≤
    (1 - chainShare M e l) * expReward M (e j)`.
  Proof: by (B3), `e l` is a best response at `α l`, so `c j − c l ≥ α l (R j − R l)`.
  - Indifference: `α l R l − c l = α l R_prev − c_prev`, where `prev = e (l−1)` (field identity,
    `R (l−1) < R l`), or `prev = origin` for `l = 0`. In the latter case `α 0 R 0 = c 0` if `R 0 ≠ 0`;
    if `R 0 = 0`, then IR forces `c 0 = 0`.
  - Hence `c j − c_prev ≥ α l (R j − R_prev)`, so
    `welfare_j − welfare_prev ≤ (1 − α l)(R j − R_prev) ≤ (1 − α l) R j`, using `α l ≤ 1` and
    `R_prev ≥ 0`.
- (B5) `chainShare_payoff_le_ALG (hr) (h1) (he) (hi : i < N M) :
  (1 - chainShare M e i) * expReward M (e i) ≤ ALG M` (from (B3), `payoff_eq`, `profit_linearWage`,
  `isLUB_ALG`).
- (B6) `le_mul_card_image_of_sub_le {N : ℕ} (w : ℕ → ℝ) (b : ℕ → ℕ) {B : ℝ} (hB : 0 ≤ B)
  (h : ∀ l j, l ≤ j → j < N → b l = b j → w j - (if l = 0 then 0 else w (l - 1)) ≤ B) :
  ∀ j < N, w j ≤ B * ((Finset.range (j + 1)).image b).card`.
  Proof: strong induction on `j`, with `l := Nat.find (∃ i ≤ j, b i = b j)`. Minimality gives
  `b j ∉ (range l).image b`, so the card goes up by one. Apply the IH at `l − 1`. No monotonicity of
  `b` is needed.
- `payoff_le_ALG {α : ℝ} (hα : 0 ≤ α) : payoff M (linearWage M α) ≤ ALG M` (`isLUB_ALG.1`), and
  `ALG_nonneg (hr : ∀ j, 0 ≤ M.reward j) : 0 ≤ ALG M`. Proof: `payoff (lw 0)` is `0` if refused,
  else `R_a ≥ 0`. No A3 is needed.
- `expReward_nonneg` (already proposed in `Lemma1.md`).

## Notes and risks

- **Main risk: (B3)**, the attainment `α_i = minShare (e i)` implemented by `lw (α_i)`. DRT's
  proof needs it too: `(1 − α_{l(k)}) R_{l(k)}` must be a linear payoff. Under A3 it comes from the
  §3 files.
- Edge cases:
  - `N M ≥ 1` under A3.
  - The first bucket uses the origin, not `e (−1)`. Under A3, `α 0 = c(e 0)/R(e 0) = 0`, and the
    junk value of `0/0` is harmless, since `R(e 0) = 0` forces `c(e 0) = 0`.
  - `ALG ≥ 0` is needed to replace `#buckets(I_N)` by `K`.
  - `ℕ` subtraction `l − 1` appears only under `l ≠ 0`.
- `H` needs no hypothesis: `A` is nonempty (A3), so `1 ≤ R_a < H`.
- Difficulty: medium. The combinatorics are isolated in (B6). The rest is inequality chasing.
