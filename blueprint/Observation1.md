# Blueprint: DRT Observation 1 (payoffs under a linear contract)

Lean target: `observation1` in `LinearContractTheory/Results/Observation1.lean`.
Paper: DRT §3, Observation 1.

## Statement

```lean
theorem observation1 (α : ℝ) (a : A) :
    M.agentUtility (linearWage M α) a = α * expReward M a - M.cost a ∧
      M.profit (linearWage M α) a = (1 - α) * expReward M a
```

## Paper proof (DRT)

Immediate: `T_a = α R_a` by linearity of expectation.

## Proposed Lean route

Already proved in `Definition.lean`:

```lean
⟨agentUtility_linearWage (M := M) α a, profit_linearWage (M := M) α a⟩
```

(`M` is implicit in those preliminaries, explicit here.) Both rest on atlas `payment_linearWage`.

## Depends on
- Results: none
- Definition.lean preliminaries: `agentUtility_linearWage`, `profit_linearWage`
- atlas: (through them) `payment_linearWage`  ·  Mathlib: none

## Missing preliminaries

None.

## Notes and risks

- The statement is unconditional (no `IsSetting`, any real `α`); DRT phrase it for an implemented
  action, which is weaker.
- No assumption used; valid for Theorem 5 as is.
- Difficulty: trivial.
