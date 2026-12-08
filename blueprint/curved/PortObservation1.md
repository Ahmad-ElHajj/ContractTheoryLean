# Blueprint: `PortObservation1` (port of DRT Observation 1)

Lean file: `CurvedContracts/Results/PortObservation1.lean`. Source: DRT Obs 1; PORTING #6 (G1).
Stage B original: `observation1` in `LinearContractTheory/Results/Observation1.lean`.

## `port_observation1`

### Statement

Under the curved contract `(α, λ)` the agent's utility at `a` is `α Φ_a(λ) − c_a`, and the
principal's profit at `a` is `R_a − α Φ_a(λ)`. In DRT's `(1 − α) R_a = R_a − α R_a`, the first
`R_a` is revenue (it stays) and the second is the slope (it becomes `Φ_a(λ)`). There are no
hypotheses (no `IsSetting`, any `α`, any `λ`).

```lean
def port_observation1 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam α : ℝ) (a : A),
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a ∧
      M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a
```

### Expected verdict: **true**

- File docstring: true (PORTING).
- PORTING #6: likely true (unfolding; `payment` is linear in the contract).
- Auditor C, round 1: T (unfolding).

All sources agree.

### Proof

1. `M.payment (curvedWage M α lam) a = α * expTransfer M lam a`. Both sides are
   `∑_j (F_a)_j · α φ_λ(x_j)`; pull `α` out of the sum (`Finset.mul_sum`).
2. `agentUtility = payment − cost` and `profit = payment reward − payment wage`, by definition.
   `expReward M a` is `M.payment M.reward a`.

### Lean route (compiled in scratch ✓)

```lean
theorem port_observation1_verdict : port_observation1 := fun M lam α a =>
  ⟨agentUtility_curvedWage M α lam a, profit_curvedWage M α lam a⟩
```

The two lemmas exist, proved, in `CurvedContracts/DefinitionTests.lean` as
`CurvedContracts.DefinitionTests.agentUtility_curvedWage` / `profit_curvedWage`, with
`(M) (α lam) (a)` explicit. Two options:

- import `CurvedContracts.DefinitionTests`; there is no import cycle for this file;
- better: move them to the proposed shared `CurvedContracts/Prelims.lean` (see below).

**Transformed-model reuse.** `payment_curvedWage` is literally Stage B on `G_λ`:
`payment_linearWage (transformedModel M lam) α a`, because
`linearWage (transformedModel M lam) α = curvedWage M α lam` and
`expReward (transformedModel M lam) = expTransfer M lam` are both `rfl` (✓ compiled). The profit
half does **not** transfer: `(transformedModel M lam).profit` uses the transformed reward
`φ_λ(x)` as revenue, so it equals `Φ_a − αΦ_a`, not `R_a − αΦ_a`. Use the direct lemma.

### Dependencies

- Stage C claims: none.
- Stage B: atlas `payment_linearWage` (if going through `G_λ`).
- DefinitionTests: `payment_curvedWage`, `agentUtility_curvedWage`, `profit_curvedWage`.

### Missing preliminaries

- `CurvedContracts.payment_curvedWage (M) (α lam) (a) : M.payment (curvedWage M α lam) a = α * expTransfer M lam a` ✓
- `CurvedContracts.agentUtility_curvedWage`, `CurvedContracts.profit_curvedWage` ✓

All three exist in DefinitionTests; the proposal is to move them to `CurvedContracts/Prelims.lean`.

### Difficulty

Easy (one line). No risk.
