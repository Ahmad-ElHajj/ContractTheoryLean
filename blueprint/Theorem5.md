# Blueprint: DRT Theorem 5 (the O(log C) bound in the range of costs)

Lean target: `theorem5` in `LinearContractTheory/Results/Theorem5.lean`.
Paper: DRT §5.3 (statement); App. F.3 (proof, Claim 7). Reuses the proof of Theorem 4 (Claim 5)
and §3.

## Statement

```lean
theorem theorem5 [Fintype A] {C : ℝ} (hM : IsCostRangeSetting M C) :
    (∀ a, welfare M a ≤ 4 * costBuckets M * ALG M) ∧ OPT M ≤ 4 * costBuckets M * ALG M ∧
      costBuckets M ≤ ⌈Real.logb 2 C⌉₊
```

`IsCostRangeSetting M C`: rewards are nonnegative, A1, A2, and **every** cost lies in `[1, C)`.
There is **no A3**. The agent may refuse a contract, and its payoff is then `0` (`payoff`).
`costBuckets` counts the cost buckets of all actions; the proof only needs those of `I_N`.

## Paper proof (DRT)

Bucket `I_N` by cost, `B_k = {a | 2^{k−1} ≤ c_a < 2^k}`, with `l(k)`, `h(k)` as in Theorem 4.
"By the same argument as Theorem 4", (13) reads
`OPT ≤ R_{h(L)} − c_{h(L)} ≤ ∑_k (1 − α_{h(k−1),h(k)}) R_{h(k)}`.

**Claim 7.** Either (C1) `R_{l(k)} ≥ R_{h(k)}/4`, or (C2) some `i ∈ B_k` has
`R_i ≥ R_{h(k)}/2` and `α_i ≤ 1/2`. The proof takes the last `i` with `α_i ≤ 1/2`. For later
`j'`, `R_{j'} − R_{j'−1} ≤ 2(c_{j'} − c_{j'−1})`, so
`R_h − R_i ≤ 2(c_h − c_i) ≤ 2 c_l ≤ 2 R_l < R_h/2`, using `c_h < 2c_l` and `c_l ≤ R_l`.

- Type-1 buckets: `(1 − α_{h(k−1),h(k)}) R_h ≤ (1 − α_l) R_h ≤ 4(1 − α_l) R_l`, by Claim 5.
- Type-2 buckets: `≤ R_h ≤ 4(1 − α_i) R_i`.

So `OPT ≤ 4L · ALG`.

**Gap (repaired here).** Claim 5 needs `α_{h(0),h(1)} ≥ α_{l(1)}` for the first bucket. Without A3,
DRT's convention `α_{h(0),h(1)} = 0` breaks it, because `α_{l(1)} = α_1 = c_1/R_1 > 0`. The repair
uses `c_{h(1)}/R_{h(1)}` for the first term: the share from the origin (refusal: `R = c = 0`) to
`h(1)`. It satisfies `c_{h(1)}/R_{h(1)} ≥ α_1`, because `e 0` is a best response at `α_1` with
utility `0`.

## Proposed Lean route

Notation as in `Theorem4.md`: `R i`, `c i`, `α i := chainShare M e i` (with `α 0 = c 0 / R 0`), and
(B1)–(B6) from there, all A3-free.

0. **A3-free §3 facts** (see *Missing preliminaries*). Write `hM = ⟨hr, h1, h2, hc⟩`.
   - `Nonempty A` comes from `h2` (`∃!`).
   - An enumeration `e` with `he : IsLinImplEnum M e` comes from `exists_linImplEnum'`.
   - Proof sketch of (B3) without A3. Fix `i < N`.
     - For `i ≥ 1`, let `α' ≥ α_i` implement `e i` and `α'' ≤ α_i` implement `e (i−1)`. If some `b`
       beat `e i` at `α_i`, then either `R b > R i` (contradiction at `α'`), or `R b < R (i−1)`
       (contradiction at `α''`), or the action selected at `α_i` lies in `I_N` strictly between
       `e (i−1)` and `e i` (contradiction with `he`). IR comes from
       `U_{α_i}(e i) = U_{α_i}(e (i−1)) ≥ U_{α''}(e (i−1)) ≥ 0`. Ties go to `e i` as in
       `Corollary1.md` (C).
     - For `i = 0`, the same argument works with the origin in place of `e (i−1)`.
     - Alternatively, prove the primed `minShare_mem'` and `corollary3'` along `Corollary1.md`.
1. **Bucket count (third conjunct).** (B2) with `f := M.cost` and `hf a := (hc a).2`.
2. **Case `N M = 0`.** Then every welfare is `< 0`. Otherwise a welfare maximizer `a*` (from
   `Finset.exists_max_image`) has `welfare a* ≥ 0`, so `linearWage M 1` implements it: profits at
   `α = 1` are all `0`, so it is selected, and IR holds since its utility is its welfare. Then
   `a* ∈ linImpl M`, a contradiction.
   - Conjunct 1: `welfare a < 0 ≤ 4L · ALG` (`ALG_nonneg`).
   - Conjunct 2: `OPT ≤ max 0 (welfare a*) = 0` (`opt_le_max_zero_welfare`).
3. **Case `N M ≥ 1`.** Let `b i := bucketIdx (c i)` (`c i ≥ 1`). Fix `l ≤ j < N` with `b l = b j`.
   (B4) gives `D := welfare(e j) − W_prev(l) ≤ (1 − α l) R j`. Show `D ≤ 4 ALG`:
   - Facts:
     - `c` is strictly increasing along `e` (A1 with `he.1`);
     - `c l ≤ α l R l ≤ R l` (IR at `α l ≤ 1`, from (B3));
     - `c j < 2^{b+1} ≤ 2 c l` (B1);
     - `R l ≥ c l ≥ 1 > 0`.
   - **(C1) `R j ≤ 4 R l`:** `D ≤ (1 − α l) R j ≤ 4 (1 − α l) R l ≤ 4 ALG` (B5).
   - **(C2) `4 R l < R j`:** let `i := ((Finset.Icc l j).filter (fun m => α m ≤ 1/2 ∨ m = l)).max'`
     (nonempty: it contains `l`).
     - For `m ∈ (i, j]`: `m ≥ 1` and `α m > 1/2`. Since `α m (R m − R (m−1)) = c m − c (m−1)`
       (`chainShare`, `indiffShare`, `div_mul_cancel₀`), `R m − R (m−1) ≤ 2 (c m − c (m−1))`.
     - Induction on `m` from `i` to `j` gives `R j − R i ≤ 2 (c j − c i) ≤ 2 (c j − c l) < 2 c l ≤ 2 R l < R j / 2`,
       so `R i > R j / 2`.
     - If `α i > 1/2`, then `i = l` and `R l > R j/2 > 2 R l`, a contradiction. Hence `α i ≤ 1/2`.
     - `D ≤ (1 − α l) R j ≤ R j < 2 R i ≤ 4 (1 − α i) R i ≤ 4 ALG` (`α l ≥ 0`, (B5) at `i`).
4. **Telescoping.** (B6) with `w i := welfare (e i)` and `B := 4 ALG`, then the image-of-buckets
   bound as in `Theorem4.md` step 5. This gives `welfare (e (N−1)) ≤ 4 L ALG`.
5. **Conclude.** `top_welfare_max'`: `welfare a ≤ welfare (e (N−1))` for all `a`, so conjunct 1
   holds. For conjunct 2, `OPT ≤ max 0 (welfare (e (N−1))) ≤ 4 L ALG` (`opt_le_max_zero_welfare`;
   `0 ≤ 4 L ALG`).

Departures from DRT:
- A3 is dropped (`IsCostRangeSetting` docstring).
- The first-bucket repair is (B4) at `l = 0`.
- Claim 7 is reorganized: the maximal `i` makes no use of monotonicity of `α`.
- Claim 5 is used in the generalized form (B4).
- DRT's `C = max_{I_N} c` is not needed.

## Depends on
- Results: none of the A1–A3 §3 files directly, since their hypotheses include A3. They are needed
  via the primed variants below. If those variants are added as extra lemmas in `LinImplEnum.lean`,
  `Corollary1.lean`, `Corollary2.lean`, `Corollary3.lean` and `Lemma5.lean`, import those files.
- Helper: `LinearContractTheory/BucketChain.lean` ((B3)–(B5), see `Theorem4.md`).
- Definition.lean preliminaries: `payoff_eq`, `payoff_of_forall_not`, `profit_le_welfare`,
  `profit_linearWage`, `agentUtility_linearWage`, `isLUB_OPT`, `isLUB_ALG`, plus proposed
  (B1), (B2), (B6), `ALG_nonneg`, `payoff_le_ALG`.
- atlas: `Model.exists_selected`, `limitedLiability_linearWage`, `Model.payment_nonneg`.
- Mathlib: `Finset.max'`, `Finset.max'_mem`, `Finset.le_max'`, `Finset.exists_max_image`,
  `div_le_iff₀`, `csSup_le`, `Set.ncard_le_ncard`, `Set.ncard_coe_finset`, `Nat.lt_ceil`,
  `Real.lt_logb_iff_rpow_lt`.

## Missing preliminaries

Everything in `Theorem4.md`. In addition, these **A3-free variants** of §3 are needed, each under
`(hr : ∀ j, 0 ≤ M.reward j) (h1 : NoDominatedActions (expReward M) M.cost)` and, where noted,
`(h2 : UniqueWelfareMaximizer (expReward M) M.cost)`. They could live in a helper
`LinearContractTheory/Section3NoA3.lean`, or as primed lemmas next to the originals, and the A1–A3
versions then follow from them.

- `exists_linImplEnum' [Nonempty A] (hinj : Function.Injective (expReward M)) : ∃ e, IsLinImplEnum M e`.
- `minShare_mem' (hr) (h1) (h2) (ha : a ∈ linImpl M) : minShare M a ∈ Set.Icc 0 1 ∧
  Implements M (linearWage M (minShare M a)) a`.
  - DRT's §3 claims the agent never refuses; without A3 it may. The IR region of linear contracts
    is an up-set (first conjunct of `lemma1`, A3-free), so existence of an implemented action holds
    for `α ≥ α 0`.
- `corollary3' (hr) (h1) (h2) (he) (hi : i < N M) : minShare M (e i) = chainShare M e i`.
  - At `i = 0` this is `α₁ = c₁/R₁`, where the first line crosses zero. `chainShare` already
    encodes it.
  - Together with `minShare_mem'`, it gives (B3).
- `corollary2' (hr) (he) (hi : i + 1 < N M) : welfare M (e i) ≤ welfare M (e (i + 1))`. Proof: `α'`
  implementing `e (i+1)` gives `c_{i+1} − c_i ≤ α' (R_{i+1} − R_i) ≤ R_{i+1} − R_i`. Iterate to
  `i ≤ j`.
- `opt_le_max_zero_welfare [Nonempty A] : ∃ a, (∀ b, welfare M b ≤ welfare M a) ∧
  OPT M ≤ max 0 (welfare M a)`. It needs no assumptions: a refused contract pays `0`, otherwise use
  `profit_le_welfare`. This replaces Lemma 5's `OPT ≤ R_N − c_N`.
- `mem_linImpl_of_welfare_max (hr) (ha : ∀ b, welfare M b ≤ welfare M a) (h0 : 0 ≤ welfare M a) :
  a ∈ linImpl M` (witness `α = 1`).
- `top_welfare_max' (hr) (h1) (he) (hN : 0 < N M) : ∀ a, welfare M a ≤ welfare M (e (N M - 1))`
  (from the two lemmas above and `corollary2'`; `N = 0` is handled separately in step 2).

## Notes and risks

- **The statement is believed true.** Random tests by the auditors found no violation. The only
  gap in DRT is the first bucket, which (B4) repairs.
- Edge cases:
  - `N M = 0` (all welfare `< 0`): then `OPT = 0`, handled in step 2.
  - Refusal at small `α`: `payoff = 0 ≤ ALG`.
  - `R (e 0) ≥ c (e 0) ≥ 1`, so `α 0 = c/R` is a genuine quotient.
  - `C` needs no hypothesis: `A` is nonempty, so `1 ≤ c_a < C`.
- A2 is used only inside `minShare_mem'` (ties at `α = 1`, as in `Lemma2.md`).
- Difficulty: medium–hard. The A3-free attainment (B3) and the Claim 7 induction are the bulk;
  the rest is shared with Theorem 4.
