# Blueprints

**Status (2026-12-08): every result is proved.** These plans were written before the proofs and are kept as documentation; where a proof took another route, the agent's route is in the Lean file.

There is one proof plan per file in `LinearContractTheory/Results/`. Each plan names the facts it uses:

- the proved preliminaries in `Definition.lean`;
- other result files;
- atlas-lean lemmas;
- Mathlib lemmas.

Each plan also lists the preliminaries that are still missing. The plans are not frozen proofs, and every cited Mathlib or atlas name was checked to exist.

The writers also tested some routes in scratch Lean against the built `Definition`:

- **Fully proved, without `sorry`:** Example 1, Example 2 and Observation 6. The code is embedded in `Example1.md` and `Example2.md`.
- **Compiled with their §3 inputs stubbed:** Lemma 4, Lemma 5 and Theorem 2.
- **Compiled in isolation:** the Proposition 1 argument and `implements_linearWage_iff`.

## Index

| Paper | Blueprint | Difficulty | Main dependencies |
|---|---|---|---|
| §2 Prop. 1 | [Proposition1](Proposition1.md) | easy | — |
| §2 | [NoRejection](NoRejection.md) | easy | `exists_implements` |
| §2, App. A.3 | [OptimalContract](OptimalContract.md) | easy / medium | atlas `exists_optimal_contract_of_zero_cost`, Lemma 6 |
| §3 Obs. 1 | [Observation1](Observation1.md) | done | `agentUtility_linearWage`, `profit_linearWage` |
| §3 | [LinearShareWlog](LinearShareWlog.md) | easy | atlas `exists_optimal_bounded_share` |
| §3 Obs. 2 | [Observation2](Observation2.md) | easy | A1, A2 |
| §3 Obs. 3 + App. D.1 | [Observation3](Observation3.md) | easy | — |
| §3 | [LinImplEnum](LinImplEnum.md) | easy | `Finset` sorting by `R` |
| §3 Lemma 1 | [Lemma1](Lemma1.md) | medium | envelope algebra |
| §3 Lemma 2 | [Lemma2](Lemma2.md) | medium | `implements_linearWage_iff` |
| §3 Cor. 1 | [Corollary1](Corollary1.md) | medium | Lemmas 1–2, Obs. 2, `minShare_mem` |
| §3 Cor. 2 | [Corollary2](Corollary2.md) | easy | Lemmas 1–2 |
| §3 Cor. 3 | [Corollary3](Corollary3.md) | medium | Cor. 1 |
| §3 Cor. 4 | [Corollary4](Corollary4.md) | easy | `implements_linearWage_iff` |
| §4 Obs. 4 | [Observation4](Observation4.md) | easy | — |
| §4 Obs. 5 | [Observation5](Observation5.md) | easy | `payment_affineWage`, payment shift |
| §4 Lemma 3 | [Lemma3](Lemma3.md) | hard (elementary) | two-point laws, `payoff_le_of_payment_shift` |
| §4 Cor. 5 | [Corollary5](Corollary5.md) | easy | Obs. 5, `payoff_congr` |
| §4 Thm. 1 | [Theorem1](Theorem1.md) | medium | Lemma 3, Obs. 5, Cor. 4 / `payoff_congr` |
| §5.1 Obs. 6 | [Observation6](Observation6.md) | done (scratch) | — |
| §5.1 Lemma 4 | [Lemma4](Lemma4.md) | medium | Cors. 1–3 |
| §5.1 Lemma 5 | [Lemma5](Lemma5.md) | medium | Lemma 2, `profit_le_welfare` |
| §5.1 Thm. 2 | [Theorem2](Theorem2.md) | medium | Lemmas 4–5, Cor. 3 |
| §5.1 Thm. 3 | [Theorem3](Theorem3.md) | medium | DRT family helper |
| App. F.2 Thm. 7 | [Theorem7](Theorem7.md) | medium–hard | DRT family helper, `N = n` sign argument |
| §5.2 Thm. 4 | [Theorem4](Theorem4.md) | medium | bucket chain helper |
| §5.2 Cor. 6 | [Corollary6](Corollary6.md) | easy (given helper) | DRT family, δ = 1/2 |
| §5.3 Thm. 5 | [Theorem5](Theorem5.md) | medium–hard | bucket chain, §3 without A3 |
| §5.3 Cor. 7 | [Corollary7](Corollary7.md) | easy (given helper) | DRT family, costs + 1 |
| §6 Thm. 6 | [Theorem6](Theorem6.md) | hard (long computation) | explicit 4-outcome model, `MON` bounds |
| App. A.2 Prop. 2 | [Proposition2](Proposition2.md) | done (atlas) | atlas `weaklyImplementable_iff_no_cheaperRivalMixture` |
| App. A.2 Prop. 3 | [Proposition3](Proposition3.md) | medium–hard | Farkas, tail decomposition of monotone contracts |
| App. A.3 Lemma 6 | [Lemma6](Lemma6.md) | medium–hard | support reduction (no vertex theory available) |
| App. B Ex. 3–6 | [Example3](Example3.md), [Example4](Example4.md), [Example5](Example5.md), [Example6](Example6.md) | easy | — |
| App. C Prop. 5 | [Proposition5](Proposition5.md) | medium | `weights_mul_payment_le` |
| App. C Lemma 7 | [Lemma7](Lemma7.md) | medium | weak Lemma 7 `exists_topOnly_lowerIC` |
| App. C Prop. 6 | [Proposition6](Proposition6.md) | medium | weak Lemma 7, CDFP |
| App. C Prop. 7 | [Proposition7](Proposition7.md) | medium | Prop. 6 |
| App. C Prop. 8 | [Proposition8](Proposition8.md) | medium–hard | intermediate value theorem along a payment path |
| §1 Ex. 1 | [Example1](Example1.md) | done (scratch) | LP dual certificate `y = (9/11, 6/11, 8/11)` |
| §1 Ex. 2 | [Example2](Example2.md) | done (scratch) | — |

## Missing preliminaries (consolidated)

This list deduplicates the "Missing preliminaries" sections of all the blueprints; each blueprint gives the exact proposed signatures. Items marked ✓ were already compiled in scratch Lean.

### For `Definition.lean`

**Payments and expectations**
- `expReward_nonneg` ✓
- `payment_add_smul`: linearity of `payment` in the contract. Atlas has no additivity lemma.
- `payment_affineWage`
- `payment_single`: payment of `Pi.single j v`.
- `payment_eq_of_law_eq_single`: payment under a point-mass law.
- `expectedUtility_single`, `expectedUtility_duple`.
- `StdSimplex.ofFun`: a simplex from a weight function, plus `weights_ofFun`.
- `twoPoint`: a two-point law with a prescribed mean, with its mean and support lemmas.

**Linear contracts in terms of `(R, c)`**
- `bestResponse_linearWage_iff`
- `implements_linearWage_iff` ✓
- `payoff_linearWage_nonneg` (for `α ≤ 1`) and `payoff_linearWage_nonpos` (for `1 ≤ α`)
- `payoff_le_ALG`, `ALG_nonneg` (without A3)

**Envelope and `I_N`**
- `exists_onUpperEnvelope`, `OnUpperEnvelope.eq_of_injective`
- `N_pos` ✓
- `IsLinImplEnum.mem_linImpl` ✓, `IsLinImplEnum.injOn`, `IsLinImplEnum.exists_eq`
- `minShare_mem_Icc` ✓, `minShare_le` ✓
- `mem_linImpl_of_welfare_max`

**Invariance and comparison**
- `implements_congr`, `payoff_congr`: implementation and payoff depend only on costs, expected rewards and expected payments. This is the general form of Corollary 4, and also covers affine contracts and `α > 1`.
- `payoff_le_of_payment_shift`: the payment-shift comparison used for Lemma 3's Claims 3–4.
- `profit_le_payoff`
- `implements_of_full_extraction`
- `OPT_le_of_welfare_le` ✓, `opt_le_max_zero_welfare` (without A3), `MON_le_OPT`, `MON_nonneg`

**Assumptions**
- `NoDominatedActions.cost_lt_iff`, `NoDominatedActions.cost_injective`
- `expReward_le_of_cost_eq_zero`, `eq_of_cost_eq_zero`: the zero-cost action is unique, and its reward is the lowest.

**Ambiguous settings**
- `AmbiguousSetting.expReward_toModel`
- `AmbiguousSetting.isSetting_toModel`
- `AmbiguousSetting.exists_extreme_outcomes`

**Order, MLR and FOSD**
- `LikelihoodRatioMonotone.mul_le_of_isTop`, `.weights_top_pos`, `.eq_of_weights_top_eq`
- `FirstOrderDominates.apply_top`
- `weights_mul_payment_le`: a pointwise form of DRT's one-constraint dual. It serves Proposition 5, Lemma 7 and Propositions 6 and 8.
- `sum_mul_le_of_firstOrderDominates`, `payment_tailSum`, `exists_tail_decomposition`: monotone contracts as sums of tail indicators.

**Linear programming**
- `finite_farkas`: a public copy of atlas's private helper.
- `exists_stdSimplex_normalize`
- `exists_minPay_supp_lt` or a generic `exists_sparse_minimizer`: support reduction for Lemma 6, since there is no vertex theory to reuse.

**Buckets**
- `bucketIdx`, `bucketSet`, `bucketSet_subset_Iio`, `ncard_bucketSet_le`
- `le_mul_card_image_of_sub_le`: telescoping over buckets.

### Helper modules

- **`BucketChain.lean`** (Theorems 4–5): `implements_chainShare`, `welfare_sub_le_chainShare` (DRT's Claim 5 in general form, including the first-bucket repair), `chainShare_payoff_le_ALG`.
- **`Section3NoA3.lean`** (Theorem 5): A3-free versions of the §3 facts. These are `exists_linImplEnum'`, `minShare_mem'`, `corollary2'`, `corollary3'` and `top_welfare_max'`. They are needed because without A3:
  - the agent may refuse a contract;
  - `I_N` is empty exactly when all welfare is negative;
  - `α₁ = c₁/R₁` instead of 0.
- **DRT family / point-mass constructions** (Theorems 3 and 7, Corollaries 6–7, Theorem 6):
  - `pointMassModel`;
  - the ladder `R_i = δ^{−i}` with `c_i = δ^{−i} − (i+1) + δ i + s`;
  - its welfare, MLRP, `ALG = 1`, and the step identity.
- **Weak Lemma 7, `exists_topOnly_lowerIC`** (Lemma 7, Proposition 6): incentive compatibility against lower-cost rivals only. With it, Proposition 6 needs no sub-model (`Model.restrict`).

## Suggested proving order

1. The preliminaries above, together with the examples, Observations 1, 3, 4 and 6, and Proposition 2. Several of these are already done in scratch.
2. §3: `LinImplEnum`, Observation 2, Lemmas 1–2, Corollaries 1–4. The rest of §§4–5 depends on them.
3. §5.1 (Lemmas 4–5, Theorem 2) and the constructions (Theorems 3 and 7, Corollary 6).
4. §4 (Observation 5, Lemma 3, Corollary 5, Theorem 1).
5. §5.2–5.3 (Theorems 4–5, Corollary 7), Theorem 6, and Appendices A–C.
