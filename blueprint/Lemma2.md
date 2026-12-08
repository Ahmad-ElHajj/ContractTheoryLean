# Blueprint: DRT Lemma 2 (linear implementability = upper envelope)

Lean target: `lemma2` in `LinearContractTheory/Results/Lemma2.lean`.
Paper: DRT §3, Lemma 2; proof in App. D.2.

## Statement

```lean
theorem lemma2 (hM : IsSetting M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    Implements M (linearWage M α) a ↔ OnUpperEnvelope (expReward M) M.cost α a
```

## Paper proof (DRT)

IR ⟺ `α R_a − c_a ≥ 0`; IC ⟺ the line `ℓ_a` is on the envelope at `α`; ties: the principal's
payoff `(1 − α) R_a` is maximized by the highest `R_a`, which is `u`'s tie-break.

## Proposed Lean route

Write `U b := α R b − c b`. `hM = ⟨-, -, h2, -⟩`.

1. Rewrite the left side with the proposed `implements_linearWage_iff`:
   `((∀ b, U b ≤ U a) ∧ (∀ b, (∀ b', U b' ≤ U b) → (1 − α) R b ≤ (1 − α) R a)) ∧ 0 ≤ U a`.
2. BR and IR clauses match `OnUpperEnvelope` directly.
3. Tie clauses, given `∀ b, U b ≤ U a`: for any `b`, "`b` is a best response" ⟺ `U b = U a`
   (`le_antisymm`). So it remains: `(1 − α) R b ≤ (1 − α) R a ⟺ R b ≤ R a` for such `b`.
   - `α < 1`: `mul_le_mul_iff_of_pos_left` (or `mul_le_mul_left`) with `0 < 1 − α`.
   - `α = 1`: the `Implements` side is `0 ≤ 0`; for the envelope side, `U = welfare`, so `a` and
     `b` both maximize welfare; `h2.unique` gives `b = a`, hence `R b ≤ R a`.
4. (←) direction: `(1 − α) R b ≤ (1 − α) R a` from `R b ≤ R a` by `mul_le_mul_of_nonneg_left`
   (`1 − α ≥ 0`).

## Depends on
- Results: none
- Definition.lean preliminaries: `agentUtility_linearWage`, `profit_linearWage`
- atlas: none
- Mathlib: `ExistsUnique.unique`, `mul_le_mul_of_nonneg_left`, `le_of_mul_le_mul_left`

## Missing preliminaries

- `implements_linearWage_iff {α : ℝ} {a : A} : Implements M (linearWage M α) a ↔
  ((∀ b, α * expReward M b - M.cost b ≤ α * expReward M a - M.cost a) ∧
   (∀ b, (∀ b', α * expReward M b' - M.cost b' ≤ α * expReward M b - M.cost b) →
      (1 - α) * expReward M b ≤ (1 - α) * expReward M a)) ∧
  0 ≤ α * expReward M a - M.cost a`
  (the grouping mirrors `Selected ∧ Participates`; proof, checked in a scratch file:
  `simp only [Implements, Model.Selected, Model.BestResponse, Model.Participates,
  agentUtility_linearWage, profit_linearWage]`). Holds with no hypotheses; used by Lemma 2,
  Observation 3's example and Corollary 4.
- `bestResponse_linearWage_iff` (see `Observation2.md`).

## Notes and risks

- Uses **A2 only, and only at `α = 1`** (where the principal's tie-break is vacuous). No A1, no A3;
  `0 ≤ α` unused. Without A2 the statement is false at `α = 1` (two welfare maximizers are both
  implemented but only the higher-`R` one is on the envelope). The §5.3 setting keeps A2, so an
  A3-free primed version `lemma2'` with `(h2 : UniqueWelfareMaximizer (expReward M) M.cost)`
  serves Theorem 5.
- Difficulty: easy.
