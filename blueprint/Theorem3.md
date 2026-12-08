# Blueprint: DRT Theorem 3 (the factor `n` is tight, even under MLRP)

Lean target: `theorem3` in `LinearContractTheory/Theorem3.lean`.
Paper: DRT §5.1 (proof of Theorem 3, equations (6)–(8)) and Appendix F.1 (Lemma 8, Claim 6).

This is a working plan, not a frozen proof. Its purpose is to list the steps and to find the
preliminaries still missing from `Definition.lean`.

## Statement

```lean
theorem theorem3 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin n),
      IsSetting M ∧ StrictMono M.reward ∧ (∀ j, ∃ a, 0 < (M.law a).weights j) ∧ MLRP M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M
```

## Paper construction (0-indexed here: actions and outcomes `i ∈ Fin n`)

Fix a parameter `δ ∈ (0, 1)`, chosen below. In DRT it is also called `ε`.

| quantity | value |
|---|---|
| law of action `i` | point mass at outcome `i` (full information) |
| reward `x_i` | `R_i = δ^{-i}` |
| cost `c_i` | `δ^{-i} − (i + 1) + δ i` |
| welfare `R_i − c_i` | `1 + i (1 − δ)` |
| indifference `α_{i−1,i}` | `1 − δ^{i}` |
| `(1 − α_{i−1,i}) R_i` | `1` |

Facts used:
- `OPT ≥ welfare(n−1) = n − δ (n − 1)`;
- `ALG = 1`;
- `(n − ε) · ALG ≤ OPT` once `δ (n − 1) ≤ ε`.

**Choice of `δ`:** `δ := min ε 1 / (n + 1)`. Then `0 < δ < 1` and `δ (n − 1) < ε`.

## Proposed Lean route

### Step 1. Build the model (`T3.model n δ`)

- `law i := StdSimplex.single i`. Mathlib has `Convexity.StdSimplex.single`.
- `reward i := (δ⁻¹) ^ (i : ℕ)`. Use natural-number powers of `δ⁻¹` to avoid `zpow`.
- `cost i := (δ⁻¹) ^ i − (i + 1) + δ * i`.
- `cost_nonneg`: `c_0 = 0` and `c` is increasing. Equivalently `δ⁻¹^i ≥ 1 + i (1 − δ)`, which
  follows from Bernoulli's inequality (`one_add_mul_le_pow`) since `δ⁻¹ ≥ 1 + (1 − δ)`.
- `expReward i = R_i`: `expectedUtility f (single i) = f i`. This is a new small lemma; it may
  already follow by `simp` from Mathlib's `StdSimplex.single` weights.

### Step 2. The hypotheses of `IsSetting`, and the normalizations

- **Rewards nonnegative:** powers of a positive number are positive.
- **A1:** `R` is strictly increasing, since `δ⁻¹ > 1` (`pow_lt_pow_right₀`), hence injective. For
  `R_a < R_b`, i.e. `a < b`, we also have `c_a < c_b`, because
  `c_{i+1} − c_i = (R_{i+1} − R_i)(1 − 1/R_{i+1}) > 0` for `i + 1 ≥ 1`.
  - The closed form makes this `c_{i+1} − c_i = (1 − δ)(δ⁻¹^{i+1} − 1) > 0`.
  - Monotonicity on `Fin n` comes from the one-step bound via `strictMono_nat_of_lt_succ` (or the
    `Fin` version).
- **A2:** the welfare `1 + i (1 − δ)` is strictly increasing in `i`, so `n − 1` is the unique
  maximizer.
- **A3:** `c_0 = 0`.
- **`StrictMono M.reward`:** shown above.
- **Every outcome reachable:** `(law j).weights j = 1`.
- **MLRP:** with point masses, take `a, a'` with `c_a < c_{a'}`, hence `a < a'`, and outcomes
  `j < j'`. Then `F = δ_{a'}` and `G = δ_a` give `F_j G_{j'} ≤ F_{j'} G_j`, because the left side
  is nonzero only when `j = a'` and `j' = a`, which would mean `a' < a`. Unfold the weights of
  `single` and split cases.

### Step 3. `ALG = 1` (DRT Lemma 8 and equation (8))

- **`ALG ≤ 1`.** Suppose `linearWage α`, with `α ≥ 0`, implements `i`. Then:
  - if `i = 0`: `payoff = (1 − α) · 1 ≤ 1`;
  - if `i > 0`: `i` is a best response, so `α R_i − c_i ≥ α R_{i−1} − c_{i−1}`. This gives
    `α ≥ α_{i−1,i} = 1 − δ^i`, hence `(1 − α) R_i ≤ δ^i δ^{-i} = 1`.

  Close with `csSup_le` (nonempty: `α = 0`) and `payoff_eq`. This avoids DRT's full Lemma 8: only
  the comparison with the predecessor `i − 1` is needed.
- **`ALG ≥ 1`, in particular `ALG > 0`.** The contract `α = 0` implements action `0`, the unique
  zero-cost action, so `payoff = R_0 = 1`. Then use `isLUB_ALG.1`.

### Step 4. `OPT ≥ n − δ (n − 1)` (full extraction)

- Take the contract `t := c_{n−1} · 1[outcome = n − 1]`. It has limited liability because
  `c ≥ 0`.
- The agent's utility is `0` at action `n − 1` and `−c_i ≤ 0` at every other action, so `n − 1`
  is a best response.
- The only other best response is action `0`, which also has utility `0`. The tie-break selects
  `n − 1`, since `R_{n−1} − c_{n−1} = n − δ(n−1) ≥ 1 = R_0`.
- So `payoff t = welfare(n − 1)`, and `isLUB_OPT.1` gives `OPT ≥ payoff t`.
- This is a direct instance of atlas `observable_attains` (and `exists_implements`); no LP is
  needed.

### Step 5. Conclude

Here `ALG = 1` and `OPT ≥ n − δ (n − 1)`.
- If `n − ε ≤ 0`: `(n − ε) · ALG ≤ 0 ≤ OPT`.
- Otherwise: `(n − ε) · 1 ≤ n − δ (n − 1) ≤ OPT`, because `δ (n − 1) ≤ ε`.

## Missing preliminaries to add to `Definition.lean`

1. `expectedUtility f (StdSimplex.single i) = f i` (and weights of `single`), unless Mathlib
   `simp` already does it.
2. A small lemma: for a point-mass law, `payment t a = t a`.
3. Possibly a general "full information" lemma: if laws are point masses on distinct outcomes,
   then `OPT ≥ max welfare`. It is reusable, but only Step 4 needs it.

## Notes and risks

- **Fully explicit, no topology.** This is the easiest of the three theorems and a good first
  target.
- **Arithmetic.** The real-power arithmetic (`δ⁻¹ ^ i`, Bernoulli) is the only fiddly part; use
  `field_simp`, `pow_succ`, `one_add_mul_le_pow`, `pow_lt_pow_right₀`.
- **Small `n`.** `n = 1` needs no special case: `OPT ≥ 1 = n − δ·0`, `ALG = 1`, and the claim is
  `(1 − ε) ≤ OPT`.
