# Blueprint: DRT Observation 2 (a linear contract implements at most one action)

Lean target: `observation2` in `LinearContractTheory/Results/Observation2.lean`.
Paper: DRT §3, Observation 2; proof in App. D.1.

## Statement

```lean
theorem observation2 (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α) {a b : A}
    (ha : Implements M (linearWage M α) a) (hb : Implements M (linearWage M α) b) : a = b
```

## Paper proof (DRT)

Two implemented actions tie for the agent and for the principal. For `α < 1` the principal's
payoff `(1 − α) R_a` separates them (A1: `R` injective). For `α = 1` the agent's utility is the
welfare, maximized uniquely (A2).

## Proposed Lean route

`hM = ⟨-, ⟨hinj, -⟩, h2, -⟩`.

1. `profit_eq_of_implements ha hb` and `profit_linearWage`: `(1 − α) R_a = (1 − α) R_b`.
2. Case `α ≠ 1`: cancel (`mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm h))`), get `R_a = R_b`,
   conclude `hinj`.
3. Case `α = 1`: `subst`; `ha.1.1 : M.BestResponse (lw 1) a`, rewrite with
   `agentUtility_linearWage` and `one_mul`: `∀ a', R a' − c a' ≤ R a − c a`; same for `b`.
   Conclude `h2.unique hA hB` (`ExistsUnique.unique`).

## Depends on
- Results: none
- Definition.lean preliminaries: `profit_eq_of_implements`, `profit_linearWage`,
  `agentUtility_linearWage` (or proposed `bestResponse_linearWage_iff`)
- atlas: none  ·  Mathlib: `ExistsUnique.unique`, `mul_left_cancel₀`

## Missing preliminaries

- `bestResponse_linearWage_iff {α : ℝ} {a : A} : M.BestResponse (linearWage M α) a ↔
  ∀ b, α * expReward M b - M.cost b ≤ α * expReward M a - M.cost a`
  (unfold `Model.BestResponse`, `simp only [agentUtility_linearWage]`). Shared with Lemma 2,
  Corollary 4.
- Convenience (put in this file, used by Corollaries 1–3):
  `existsUnique_implements_linearWage (hM : IsSetting M) {α} (hα : 0 ≤ α) :
   ∃! a, Implements M (linearWage M α) a` from `exists_implements_of_limitedLiability`
  (`NoRejection`) + `observation2`.

## Notes and risks

- `hα` is unused (the proof works for every real `α`). Not a defect.
- Uses A1 (injectivity only) and A2; **not A3**. For Theorem 5 an A3-free version is immediate:
  state a primed variant with `(h1 : NoDominatedActions (expReward M) M.cost)
  (h2 : UniqueWelfareMaximizer (expReward M) M.cost)` and derive `observation2` from it.
- Difficulty: easy.
