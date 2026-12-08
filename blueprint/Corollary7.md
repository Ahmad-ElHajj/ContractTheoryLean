# Blueprint: DRT Corollary 7 (the Ω(log C) lower bound)

Lean target: `corollary7` in `LinearContractTheory/Results/Corollary7.lean`.
Paper: DRT §5.3 (statement); App. F.3 (proof of Corollary 7); construction from §5.1 (Theorem 3)
and App. F.1 (Lemma 8).

## Statement

```lean
theorem corollary7 (C : ℝ) (hC₁ : 1 < C) (hC : 3 ≤ Real.logb 2 (2 * C)) (n : ℕ)
    (hn : n = ⌊Real.logb 2 (2 * C)⌋₊) :
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < ALG M ∧ ((n - 1) / 2) * ALG M ≤ OPT M
```

## Paper proof (DRT)

Theorem 3's construction with `ε = 1/2`: `c_i = (2^i − i − 1)/2` (1-indexed), so
`c_n ∈ (C/2, C)`. `OPT = n − ε(n−1) > n/2` and `ALG ≤ 1`.

DRT's argument has a flaw: `c_1 = 0` and `c_2 = 1/2` lie outside `[1, C)`. The Lean statement
shifts every cost by `+1`. That gives `OPT = (n−1)/2` and the factor `(n−1)/2`; see the docstring.

## Proposed Lean route

The statement now has the hypothesis `hC₁ : 1 < C`. An earlier version without it was false
(see Notes); the route uses `0 < C`, which follows from `hC₁`.

Take `M := ladderModel n (1/2) 1` from `Constructions/PointMass.lean` (see `Corollary6.md`):
action `i` (0-indexed) leads to outcome `i` surely, with
`R_i = 2^i`, `c_i = 2^i − (i + 1) + i/2 + 1 = 2^i − i/2`, `welfare_i = i/2`.

1. **`n ≥ 3` and `2^{n−1} ≤ C`.**
   - `3 ≤ n` from `Nat.le_floor` and `hC`.
   - `(n : ℝ) ≤ logb 2 (2C)` from `Nat.floor_le` (with `logb ≥ 3 ≥ 0`).
   - With `0 < C` (from `hC₁`), `Real.le_logb_iff_rpow_le (by norm_num) (by positivity)` and `Real.rpow_natCast`
     give `2^n ≤ 2C`.
2. **`IsCostRangeSetting M C`:**
   - Rewards `2^i ≥ 0`.
   - A1: `R` is strictly increasing (`pow_lt_pow_right₀`), hence injective, and `R_a < R_b` gives
     `a < b`, hence `c_a < c_b` (`ladderCost_strictMono`; the shift does not matter).
   - A2: `welfare_ladderModel` gives `welfare_i = 1 + i/2 − 1 = i/2`, strictly increasing, so the
     unique maximizer is `⟨n−1, _⟩`.
   - Costs `≥ 1`: `ladderCost (1/2) 0 i ≥ 0` (`ladderCost_nonneg`), plus the shift `1`.
   - Costs `< C`: `c_i ≤ c_{n−1} = 2^{n−1} − (n−1)/2 < 2^{n−1} ≤ C`, using `n ≥ 2`.
3. **`StrictMono M.reward`, `EveryOutcomeReachable M`, `MLRP M`:** `pow_lt_pow_right₀`,
   `everyOutcomeReachable_pointMassModel`, and `mlrp_pointMassModel (ladderCost_strictMono _)`.
4. **`ALG M = 1`.**
   - `≤ 1`: `ALG_ladderModel_le_one` (shift-invariant).
   - `≥ 1`: `implements_ladderModel` at `i = 2` (valid since `n ≥ 3`), with `s = 1 ≤ 2·(1 − 1/2)`.
     The contract `α = 3/4` implements action `2` with payoff `(1/4)·4 = 1`.
     - Concretely, `U_j = j/2 − 2^{j−2}`: `−1/4, 0, 0, −1/2, …`.
     - BR set `{1, 2}`; the tie-break picks `2`; IR holds with equality.
   - Then `payoff_le_ALG`. So `0 < ALG`.
   - The zero contract is refused here (all costs `≥ 1`). This is why `α = 0` cannot be used, as
     it is for Theorem 3.
5. **`OPT ≥ (n − 1)/2`:** `welfare_le_OPT_pointMassModel` at `n − 1` (contract `c_{n−1}` on outcome
   `n − 1`; every other action has utility `−c_j < 0`).
6. **Conclude.** `((n − 1)/2) · 1 ≤ (n − 1)/2 ≤ OPT`.

## Depends on
- Results: none (Theorem 3's construction comes from the helper).
- Helper: `LinearContractTheory/Constructions/PointMass.lean` (`ladderModel`, `ladderCost_nonneg`,
  `ladderCost_strictMono`, `welfare_ladderModel`, `expReward_pointMassModel`,
  `mlrp_pointMassModel`, `everyOutcomeReachable_pointMassModel`, `welfare_le_OPT_pointMassModel`,
  `ALG_ladderModel_le_one`, `implements_ladderModel`).
- Definition.lean preliminaries: `isLUB_ALG`, `payoff_eq`, `profit_linearWage`; proposed
  `payoff_le_ALG`.
- atlas: `Model.exists_selected` (inside the helper).
- Mathlib: `Nat.le_floor`, `Nat.floor_le`, `Real.le_logb_iff_rpow_le`, `Real.rpow_natCast`,
  `pow_lt_pow_right₀`, `Real.logb_neg_eq_logb` (for the counterexample).

## Missing preliminaries

All are in the shared helper `LinearContractTheory/Constructions/PointMass.lean`, with signatures in
`Corollary6.md`. Corollary 7 is the only user of a nonzero shift `s` and of
`implements_ladderModel` with `s > 0`. `payoff_le_ALG` is from `Theorem4.md`.

## Notes and risks

- **The statement was false before `hC₁` was added.** Mathlib's `Real.log` is `log |x|`
  (`Real.logb_neg_eq_logb`), so `hC` does not force `C > 0`.
  - For `C = −4`: `logb 2 (2·(−4)) = logb 2 (−8) = 3`, so `hC` holds and `n = 3`. Checked with
    `lake env lean`: `Real.logb 2 (2 * (-4)) = 3` and `⌊…⌋₊ = 3`.
  - The conclusion then needs `M.cost a ∈ Set.Ico 1 (−4) = ∅` for the three actions of `Fin 3`,
    which is impossible.
  - Fixed by adding `(hC₁ : 1 < C)`, as DRT's `[1, C)` presupposes (done in `Showcase.lean` and
    `Results/Corollary7.lean`, confirmed by the statement auditor). With it, `hC` gives `C ≥ 4`.
- With that fix, the auditors' computation holds: `OPT = (n−1)/2` exactly and `ALG = 1`.
- Difficulty: easy given the helper. The one new piece is `implements_ladderModel` with `s = 1`,
  which also serves Theorem 7.
