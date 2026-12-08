# Blueprint: DRT Theorem 2 (`OPT ≤ N · ALG`)

Lean target: `theorem2` and `theorem2_welfare` in `LinearContractTheory/Theorem2.lean`.
Paper: DRT §3 (Observations 1–3, Lemmas 1–2, Corollaries 1–3) and §5.1 (Observation 6,
Lemmas 4–5, chain (5)).

This is a working plan, not a frozen proof. Its purpose is to list the steps and to find the
preliminaries still missing from `Definition.lean`.

## Statements

```lean
theorem theorem2_welfare (M : Model A O) (hM : IsSetting M) (a : A) :
    expReward M a - M.cost a ≤ N M * ALG M
theorem theorem2 (M : Model A O) (hM : IsSetting M) :
    OPT M ≤ N M * ALG M
```

`theorem2` follows from `theorem2_welfare` and Lemma 5, so the welfare version is the real work.

## Paper proof (DRT)

Write `I_N = {a_1, …, a_N}` for the linearly implementable actions, sorted so that
`R_1 < ⋯ < R_N`, and let `α_i` be the smallest `α` implementing `a_i`.

1. **Lemma 5.** `OPT ≤ max_a (R_a − c_a) = R_N − c_N`.
2. **Corollary 2.** The welfare `R_i − c_i` increases along `I_N`.
3. **Observation 6 and Lemma 4.** By telescoping,
   `R_k − c_k ≤ ∑_{i ≤ k} (1 − α_{i−1,i}) R_i`, where `α_{i−1,i} = (c_i − c_{i−1}) / (R_i − R_{i−1})`.
4. **Corollary 3.** `α_i = α_{i−1,i}`, so `(1 − α_i) R_i` is the payoff of the linear contract
   `α_i`, which is at most `ALG`.
5. **Chain (5).** `OPT ≤ R_N − c_N ≤ ∑_{i ≤ N} (1 − α_i) R_i ≤ N · ALG`.

DRT get steps 2 and 4 from an "upper envelope" picture (Lemmas 1–2, Corollary 1).

## Proposed Lean route

Following the guide's advice to take the shortest path to Mathlib, we keep DRT's telescoping
argument but phrase it through the agent's **utility envelope**:

```
g(α) := max_a (α R_a − c_a)      (α ∈ [0, 1])
```

This is the paper's upper envelope. Working with `g` directly avoids defining the maps `a(·)` and
`u(·)` and proving Lemma 2, which says they are equal.

### Step 0. Facts already proved in `Definition.lean`

- `payoff_eq`: the payoff is the profit at any implemented action.
- `exists_implements`: under A3, every limited-liability contract implements some action.
- `profit_linearWage` (Observation 1): the principal gets `(1 − α) R_a`.
- `agentUtility_linearWage`: the agent gets `α R_a − c_a`.
- `profit_le_welfare`: under IR, profit is at most `R_a − c_a`.
- `isLUB_OPT`, `isLUB_ALG`.

### Step 1. Lemma 5: `OPT ≤ max welfare`

`P2.opt_le_welfare`:

```lean
∃ a, (∀ b, expReward M b - M.cost b ≤ expReward M a - M.cost a) ∧
  OPT M ≤ expReward M a - M.cost a
```

- Take a welfare maximizer with `Finset.exists_max_image`.
- Bound every payoff by `profit_le_welfare` and `payoff_eq`, using `exists_implements` to find an
  implemented action.
- Close with `csSup_le`; the set of payoffs is nonempty because it contains the zero contract.

The paper's extra fact "the maximizer is `a_N`" is not needed.

**Then `theorem2`** follows as `OPT ≤ welfare(a*) ≤ N · ALG`, using `theorem2_welfare` at `a*`.

### Step 2. Linear contracts, phrased through `R` and `c`

- `P2.implements_linear_iff`:
  - `Implements M (linearWage M α) a` holds iff `a` maximizes `α R_b − c_b` over `b`,
    `0 ≤ α R_a − c_a`, and `(1 − α) R_a` is maximal among the maximizers.
  - Proof: rewrite with `agentUtility_linearWage` and `profit_linearWage`.
- `P2.payoff_linear_le_ALG`: `0 ≤ α → payoff M (linearWage M α) ≤ ALG M`.
  - Proof: `isLUB_ALG.1`.
- `P2.ALG_nonneg`: `0 ≤ ALG M`.
  - Proof: under A3, `α = 0` implements an action with payoff `R_a ≥ 0`.

### Step 3. The utility envelope `g`

- **Definition** (new preliminary): `agentValue M α := Finset.sup' univ _ (fun a => α * R a - c a)`.
  It could also be written `⨆ a`.
- `g_zero`: `agentValue M 0 = 0`.
  - Proof: all costs are nonnegative and A3 gives a zero-cost action.
- `g_one`: `agentValue M 1 = max_a (R_a − c_a)`.
- `g_sub_le` (DRT Observation 6, which is easier stated this way):
  - If `b` is a best response at `β`, then `g β − g α ≤ R_b (β − α)`.
  - Proof: `g α ≥ α R_b − c_b`.
- `g_sub_ge`:
  - If `b` is a best response at `α`, then `g β − g α ≥ R_b (β − α)`.

### Step 4. The breakpoint sequence (DRT Corollaries 1–3)

This is the one step with real content.

- `P2.exists_breakpoints`: there exist `K ≤ N M`, points `0 = β_0 < β_1 < ⋯ < β_K = 1` and
  distinct actions `b_1, …, b_K` such that:
  - `b_k` is implemented by the linear contract `β_{k−1}`, so `b_k` is linearly implementable;
  - `b_k` is a best response at every point of `[β_{k−1}, β_k]`.
- **Construction (greedy).**
  - Start with `β_0 = 0` and let `b_1` be the action implemented at `0`.
  - Let `β_k = sup {β ≤ 1 | b_k is a best response at β}`. This set is closed, so the sup is
    attained.
  - Let `b_{k+1}` be the action implemented at `β_k`.
  - If `β_k < 1`, then `b_{k+1} ≠ b_k` and `R_{b_{k+1}} > R_{b_k}`. Otherwise `b_k`, which has the
    largest `R` among the best responses at `β_k`, would remain a best response slightly
    beyond `β_k`.
  - `R` strictly increases along the sequence, so the actions are distinct. Hence `K ≤ |I_N| = N`
    and the construction stops at `β_K = 1`.
- **Lean shape.**
  - Strong induction on the finite set `{a | R_a > R_{b_k}}`, or recursion on `ℕ` with a decreasing
    measure.
  - The closedness argument follows atlas `exists_optimal_bounded_share`, which already proves
    that IC sets of linear shares are closed (`isClosed_le` with continuous utilities).
  - Mathlib: `IsCompact.sSup_mem`, `isClosed_le`, `Finset.card_le_card_of_injOn`, `Set.ncard_coe_finset`.

### Step 5. Telescoping (DRT Lemma 4 and chain (5))

On `[β_{k−1}, β_k]` the action `b_k` is a best response at both ends, so by `g_sub_le`:

```
g(β_k) − g(β_{k−1}) = R_{b_k} (β_k − β_{k−1})
                    ≤ (1 − β_{k−1}) R_{b_k}
                    = payoff M (linearWage M β_{k−1})
                    ≤ ALG
```

Summing over `k` with `Finset.sum_range_sub`:

```
max welfare = g(1) − g(0) ≤ K · ALG ≤ N · ALG
```

using `ALG_nonneg` and `K ≤ N`. Any single action's welfare is at most the maximum. This proves
`theorem2_welfare`.

## Where A1 and A2 enter

- **Observation 2** (A1–A2): at most one action is implemented by each linear contract. It is not
  needed on the route above, because `b_k` is just *an* implemented action.
- **A1:** injective `R` makes "the best response with the largest `R`" unique. This simplifies
  Step 4; ties in `R` would otherwise need care.
- **A2:** not used by this route.
- **The theorem still assumes A1–A3**, as the paper does.

## Missing preliminaries to add to `Definition.lean`

1. `agentValue` (the envelope `g`) and its lemmas `g_zero`, `g_one`, `g_sub_le`, `g_sub_ge`.
2. Lemmas restating implementation by a linear contract in terms of `R` and `c`
   (`implements_linear_iff`, `payoff_linear_le_ALG`, `ALG_nonneg`). The last needs `isLUB_ALG`,
   which is already there.
3. Closedness of the set of `α` at which a given action is a best response. Adapt the argument
   inside atlas `exists_optimal_bounded_share`.
4. The breakpoint construction (`exists_breakpoints`). This is the main new piece of
   infrastructure; it may deserve its own file.

## Mathlib and atlas used

- **Mathlib:**
  - finite sets and maxima: `Finset.exists_max_image`, `Finset.sup'`;
  - suprema: `csSup_le`, `le_csSup`;
  - closedness: `IsCompact.sSup_mem`, `isClosed_le`, `continuous_id.mul continuous_const`;
  - counting and sums: `Finset.sum_range_sub`, `Finset.card_le_card_of_injOn`, `Set.ncard_coe_finset`.
- **atlas:** `exists_selected`, `participates_of_zero_cost`, `profit_le_observable`,
  `payment_linearWage`, `limitedLiability_linearWage`, `exists_optimal_bounded_share` (as a
  pattern).
