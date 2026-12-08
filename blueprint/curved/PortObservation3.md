# Blueprint: `PortObservation3` (port of DRT Observation 3)

Lean file: `CurvedContracts/Results/PortObservation3.lean`. Source: DRT Obs 3; PORTING #9 (G3). It
coincides with the first part of main.tex Prop 15(c) (`prop_joint_c`, `PropJoint.lean`).
Stage B original: `observation3` in `LinearContractTheory/Results/Observation3.lean`.

## `port_observation3`

### Statement

If `Φ_a(λ) < Φ_{a'}(λ)` and `c_a < c_{a'}`, then the curved contract at the indifference share
`α_{a,a'}(λ) = (c_{a'} − c_a)/(Φ_{a'}(λ) − Φ_a(λ))` makes the agent indifferent between `a` and `a'`.

```lean
def port_observation3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam : ℝ) (a a' : A),
    expTransfer M lam a < expTransfer M lam a' → M.cost a < M.cost a' →
      indiffShareCurved M lam a a' * expTransfer M lam a - M.cost a =
        indiffShareCurved M lam a a' * expTransfer M lam a' - M.cost a'
```

### Expected verdict: **true**

Sources:
- PORTING #9: likely true (`field_simp`);
- the docstring: the hypothesis is ported to `Φ`, so the share is not a junk value.

All sources agree. Only `Φ_a ≠ Φ_{a'}` is used. The cost hypothesis is not needed.

### Proof

Let `s = (c_{a'} − c_a)/(Φ_{a'} − Φ_a)`, with denominator `≠ 0`. Then `s(Φ_{a'} − Φ_a) = c_{a'} − c_a`,
which rearranges to the claim.

### Lean route

A copy of Stage B `observation3`:

```lean
theorem port_observation3_verdict : port_observation3 := by
  intro A O _ _ M lam a a' hΦ _
  have h : expTransfer M lam a' - expTransfer M lam a ≠ 0 := (sub_pos.2 hΦ).ne'
  unfold indiffShareCurved
  field_simp
  ring
```

### Dependencies

- Stage B: none; Stage B `observation3` is only the template.
- Stage C: none. `prop_joint_c` is the more general statement (`Φ_i ≠ Φ_k` only) but is not needed.

### Missing preliminaries

None.

### Difficulty

Easy (about 6 lines). Risk: `field_simp` may close the goal by itself, in which case drop the `ring`.
