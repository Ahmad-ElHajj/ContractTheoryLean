# Blueprint: DRT Corollary 6 (the Ω(log H) lower bound)

Lean target: `corollary6` in `LinearContractTheory/Results/Corollary6.lean`.
Paper: DRT §5.2 (Corollary 6 and its proof); construction from §5.1 (proof of Theorem 3, (6)–(8))
and App. F.1 (Lemma 8).

## Statement

```lean
theorem corollary6 (H : ℝ) (hH : 1 < H) (n : ℕ) (hn : n = ⌈Real.logb 2 H⌉₊) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧
        (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < ALG M ∧ (n / 2) * ALG M ≤ OPT M
```

## Paper proof (DRT)

Take Theorem 3's construction with `ε = 1/2`: `R_i = 2^{i−1}`. Since `n = log H`,
`R_n = 2^{n−1} < H`. Then `OPT ≥ n − ε(n − 1) > n/2`, while `ALG ≤ 1`.

## Proposed Lean route

Use the shared ladder construction (see *Missing preliminaries*) with `δ = 1/2` and no cost shift:
`M := ladderModel n (1/2) 0`. This is Theorem 3's model, 0-indexed: action `i` leads to outcome
`i` surely,
`R_i = 2^i`, `c_i = 2^i − (i + 1) + i/2`, `welfare_i = 1 + i/2`.

1. **`n ≥ 1`.** `Real.logb_pos (by norm_num : (1:ℝ) < 2) hH` and `Nat.ceil_pos` give `0 < n`.
2. **`IsMLRPSetting M`:** `isMLRPSetting_ladderModel` (needs `0 < n`, `δ ∈ (0,1)`, `s = 0`).
3. **Rewards in `[1, H)`.** By `expReward_ladderModel`, `R_i = 2^i`.
   - `1 ≤ 2^i`: `one_le_pow₀`.
   - `2^i ≤ 2^{n−1}` (`pow_le_pow_right₀`, `i ≤ n − 1`).
   - `2^{n−1} < H`: from `Nat.ceil_lt_add_one (Real.logb_nonneg _ hH.le)`, `((n − 1 : ℕ) : ℝ) < logb 2 H`.
     Then `(Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).1` and `Real.rpow_natCast`.
4. **`ALG M = 1`:** `ALG_ladderModel_eq_one` (case `s = 0`).
   - `≤ 1`: for `α ≥ 0` implementing `i ≥ 1`, IC against `i − 1` gives `α ≥ 1 − δ^i`, so
     `(1 − α) R_i ≤ 1`. For `i = 0`, `(1 − α)·1 ≤ 1`. A refused contract pays `0`. Close with
     `csSup_le`.
   - `≥ 1`: `linearWage M 0` implements action `0`, the unique zero-cost action, so the payoff is
     `R_0 = 1` (`payoff_le_ALG`).
   - Hence `0 < ALG`.
5. **`OPT ≥ (n + 1)/2`.** `welfare_le_OPT_pointMassModel` at `i = n − 1`, which pays `c_{n−1}` on
   outcome `n − 1`, gives `OPT ≥ welfare (n−1) = 1 + (n − 1)/2` (`welfare_ladderModel`).
6. **Conclude.** `(n/2) · 1 ≤ (n + 1)/2 ≤ OPT` (`linarith` after rewriting `ALG M = 1`).

Departure from DRT: DRT write `n = log H`. The Lean statement fixes `n = ⌈log₂ H⌉₊`, so
`2^{n−1} < H ≤ 2^n`. The loss is `(n+1)/2 ≥ n/2` exactly, with no `ε`.

## Depends on
- Results: none (the construction is shared with `Theorem3.lean` through the helper module;
  `Results/Theorem3.lean` itself is a bare `∃` and cannot be reused).
- Helper: **`LinearContractTheory/Constructions/PointMass.lean`** (below).
- Definition.lean preliminaries: `isLUB_ALG`, `isLUB_OPT`, `payoff_eq`, `payoff_of_forall_not`,
  `profit_linearWage`, `agentUtility_linearWage`, `exists_implements`.
- atlas: `Model.exists_selected`, `limitedLiability_linearWage`.
- Mathlib: `Convexity.StdSimplex.single`, `StdSimplex.weights_single`, `Finsupp.single_apply`,
  `Nat.ceil_pos`, `Nat.ceil_lt_add_one`, `Real.logb_pos`, `Real.logb_nonneg`,
  `Real.lt_logb_iff_rpow_lt`, `Real.rpow_natCast`, `one_le_pow₀`, `pow_le_pow_right₀`,
  `one_add_mul_le_pow` (Bernoulli), `csSup_le`.

## Missing preliminaries

**Shared helper module `LinearContractTheory/Constructions/PointMass.lean`** (imports `Definition`).
It holds the deterministic-outcome constructions of Theorem 3, Corollaries 6–7 and Theorem 7, and
`Results/Theorem3.lean`, `Corollary6.lean`, `Corollary7.lean` and `Theorem7.lean` import it.

- `expectedUtility_single [Fintype X] [DecidableEq X] (u : X → ℝ) (x : X) :
  expectedUtility u (StdSimplex.single x) = u x` (checked: `simp [expectedUtility,
  Finsupp.single_apply]` closes it).
- `noncomputable def pointMassModel {n : ℕ} (x c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
  Model (Fin n) (Fin n)` with `law i := StdSimplex.single i`, `reward := x`, `cost := c`.
- `payment_pointMassModel (t) (i) : (pointMassModel x c hc).payment t i = t i`;
  `expReward_pointMassModel : expReward (pointMassModel x c hc) i = x i`.
- `everyOutcomeReachable_pointMassModel : EveryOutcomeReachable (pointMassModel x c hc)`.
- `mlrp_pointMassModel (hc' : StrictMono c) : MLRP (pointMassModel x c hc)`. With `c_a < c_{a'}`,
  hence `a < a'`, `F_{a'}(j) F_a(j') ≠ 0` would need `j = a'` and `j' = a`, so `j' < j`.
- `welfare_le_OPT_pointMassModel (i : Fin n) : welfare (pointMassModel x c hc) i ≤ OPT _`.
  Contract `Pi.single i (c i)`: `i` has utility `0` and every other action `−c_j ≤ 0`. The
  selected action (`exists_selected`) is IR and has profit `≥ welfare i`.
- `noncomputable def ladderCost (δ s : ℝ) (i : ℕ) : ℝ := δ⁻¹ ^ i - (i + 1) + δ * i + s`, with
  `ladderCost_nonneg (hδ : δ ∈ Set.Ioo 0 1) (hs : 0 ≤ s)` (Bernoulli `one_add_mul_le_pow`) and
  `ladderCost_strictMono (hδ) : StrictMono (ladderCost δ s)`. The step is
  `(1 − δ)(δ⁻¹^{i+1} − 1) > 0`; use `strictMono_nat_of_lt_succ`.
- `noncomputable def ladderModel (n : ℕ) (δ s : ℝ) (hδ) (hs) : Model (Fin n) (Fin n) :=
  pointMassModel (fun i => δ⁻¹ ^ (i : ℕ)) (fun i => ladderCost δ s i) _`.
- `welfare_ladderModel : welfare (ladderModel n δ s hδ hs) i = 1 + i * (1 - δ) - s`.
- `isMLRPSetting_ladderModel (hn : 0 < n) : IsMLRPSetting (ladderModel n δ 0 hδ le_rfl)`.
- `ALG_ladderModel_le_one : ALG (ladderModel n δ s hδ hs) ≤ 1`. The proof is shift-invariant:
  only IC against `i − 1`.
- `implements_ladderModel (i : Fin n) (hi : 1 ≤ (i : ℕ)) (hs' : s ≤ i * (1 - δ)) :
  Implements (ladderModel n δ s hδ hs) (linearWage _ (1 - δ ^ (i : ℕ))) i`, with payoff `1`.
  - Closed form at `α = 1 − δ^i`: `U_j = −δ^{i−j} + j(1−δ) + 1 − s`.
  - For `j < i`, `U_j ≤ U_i` reduces to `1 + δ + ⋯ + δ^{k−1} ≤ k`.
  - For `j > i`, it reduces to Bernoulli `δ^{−k} ≥ 1 + k(1−δ)`.
  - The tie with `i − 1` goes to `i` (profit `1` vs `δ`).
  - It also serves Theorem 7's `N = n` and Corollary 7.
- `ALG_ladderModel_eq_one (hn : 0 < n) : ALG (ladderModel n δ 0 hδ le_rfl) = 1` (`α = 0` implements
  action `0`).

## Notes and risks

- Arithmetic with `δ⁻¹ ^ i` at `δ = 1/2` simplifies to `2 ^ i` (`inv_div`, `div_one`/`norm_num`).
  Stating the ladder with `δ⁻¹ ^ (i : ℕ)` (no `zpow`) keeps `ring`/`field_simp` workable.
- `n = 1`: `H ∈ (1, 2]`, one action, `ALG = OPT = 1`, and the claim is `1/2 ≤ 1`.
- Statement checked against DRT: OPT `= (n+1)/2` and `ALG = 1` give the ratio `(n+1)/2 ≥ n/2`. No
  issue found.
- Difficulty: easy once the helper module exists. The helper itself is medium (Bernoulli and
  geometric-sum inequalities, `Fin`/`ℕ` casts).
