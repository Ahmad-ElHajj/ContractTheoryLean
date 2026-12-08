# Blueprint: DRT §2 no-rejection remark (A3 ⟹ the agent accepts every limited-liability contract)

Lean target: `exists_implements_of_limitedLiability` in
`LinearContractTheory/Results/NoRejection.lean`.
Paper: DRT §2, paragraph after A1–A3 ("there is always an individually rational choice of action").

## Statement

```lean
theorem exists_implements_of_limitedLiability (hM : IsSetting M) (t : O → ℝ)
    (ht : Model.LimitedLiability t) :
    ∃ a, Implements M t a
```

## Paper proof (DRT)

Immediate: the zero-cost action gives utility `T_z ≥ 0`, so every best response is IR.

## Proposed Lean route

1. `hM.2.2.2 : HasZeroCostAction M.cost` (destructure `hM = ⟨hr, ⟨hinj, hmono⟩, h2, h3⟩`).
2. `exact exists_implements h3 ht` (Definition.lean; `Fintype A` provides `Finite A`).

`exists_implements` itself is `exists_selected` + `participates_of_zero_cost` (atlas).

## Depends on
- Results: none
- Definition.lean preliminaries: `exists_implements`
- atlas: (through it) `Model.exists_selected`, `Model.participates_of_zero_cost`
- Mathlib: none

## Missing preliminaries

None.

## Notes and risks

- Uses only A3 (not A1, A2, nor nonnegative rewards).
- **A3 is the whole content.** Theorem 5 (§5.3, no A3) cannot use this; there the agent may
  refuse and `payoff = 0` (`payoff_of_forall_not`). For linear contracts an A3-free substitute is:
  if some action is on the upper envelope at `α` then also at every `α' ∈ (α, 1]`
  (first conjunct of `lemma1`), combined with `lemma2`.
- Difficulty: easy (one line).
