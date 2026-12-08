# Blueprint: `PortNoRejection` (port of DRT §2, "there is always an individually rational choice")

Lean file: `CurvedContracts/Results/PortNoRejection.lean`. Source: DRT §2; PORTING #3 (G2).
Stage B original: `exists_implements_of_limitedLiability` in `LinearContractTheory/Results/NoRejection.lean`.

## `port_exists_implements_of_limitedLiability`

### Statement

Under A1–A3, every curved contract with `α ≥ 0` implements some action.

```lean
def port_exists_implements_of_limitedLiability : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α : ℝ, 0 ≤ α → ∀ lam : ℝ, ∃ a : A, Implements M (curvedWage M α lam) a
```

### Expected verdict: **true**

Sources: PORTING #3, "likely true: `cw α λ` is LL because `φ_λ ≥ 0` on `[0, ∞)`" (main.tex
Prop 2(b)). All agree.

### Proof

The contract is LL:
- rewards are `≥ 0` (`hM.1`);
- `φ_λ(y) ≥ 0` for `y ≥ 0` (`curvedTransform_nonneg`);
- `α ≥ 0`.

A3 (`hM.2.2.2`) and Prelims `exists_implements` then give an implemented action.

### Lean route

```lean
theorem port_exists_implements_of_limitedLiability_verdict :
    port_exists_implements_of_limitedLiability := by
  intro A O _ _ M hM α hα lam
  exact exists_implements hM.2.2.2 (DefinitionTests.limitedLiability_curvedWage M lam hα hM.1)
```

If `DefinitionTests` is not imported, inline:
`fun j => mul_nonneg hα (DefinitionTests.curvedTransform_nonneg (hM.1 j))`. Or reprove
`curvedTransform_nonneg` from `curvedTransform_strictMono`, which takes three lines.

### Dependencies

- Stage B Prelims: `exists_implements`.
- DefinitionTests: `limitedLiability_curvedWage`.
- Stage C claims: none.

### Missing preliminaries

None.

### Difficulty

Easy (2 lines).
