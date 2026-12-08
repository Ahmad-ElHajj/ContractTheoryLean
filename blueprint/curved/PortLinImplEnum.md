# Blueprint: `PortLinImplEnum` (port of DRT §3, the enumeration of `I_N`)

Lean file: `CurvedContracts/Results/PortLinImplEnum.lean`. Source: DRT §3; PORTING #11 (G1).
Stage B original: `exists_linImplEnum` in `LinearContractTheory/Results/LinImplEnum.lean`.

## `port_exists_linImplEnum`

### Statement

In every setting, for every curvature `λ`, the set `curvedImpl M λ` can be indexed as
`e 0, …, e (N_λ − 1)`, strictly increasing in `Φ(λ)`.

```lean
def port_exists_linImplEnum : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam : ℝ, ∃ e : ℕ → A, IsCurvedImplEnum M lam e
```

Here `IsCurvedImplEnum M lam e` is
`StrictMonoOn (fun i => expTransfer M lam (e i)) (Set.Iio (Ncurved M lam)) ∧ e '' Set.Iio (Ncurved M lam) = curvedImpl M lam`,
with `Ncurved M lam = (curvedImpl M lam).ncard`.

### Expected verdict: **true**

Sources:
- file docstring: true;
- PORTING #11: likely true;
- auditor C, round 1: T (random search: 0 failures).

All sources agree.

### Proof

1. **Nonempty `A`.** A3 gives a zero-cost action `z`.
2. **`Φ` is injective on `curvedImpl M λ`.** Let `a, b ∈ curvedImpl`, so that `a` is a best response at some share `α` and `b` at some share `β`, and suppose `Φ_a = Φ_b`.
   - From `a`'s best response: `αΦ_b − c_b ≤ αΦ_a − c_a`, so `c_a ≤ c_b`.
   - From `b`'s: `c_b ≤ c_a`.
   - Hence `c_a = c_b`, and `a = b` because A1 makes `c` injective (`NoDominatedActions.cost_injective`).
3. Apply Stage B's generic enumerator `LinImplEnum.exists_strictMonoOn_enum` (finite set, injective `f`) with `s = curvedImpl M λ` and `f = Φ`. Its conclusion is literally `IsCurvedImplEnum`, because `Ncurved` is `s.ncard`.

**Transformed-model reuse.** Stage B's `exists_linImplEnum` applied to `G_λ = transformedModel M λ` does **not** work, for two reasons:
- (i) `IsSetting G_λ` needs A1 on `(Φ, c)`: `Φ` injective and `Φ`-order = `c`-order. That fails, for example on witness S, where `Φ₀ > Φ₁` but `c₀ < c₁`.
- (ii) `linImpl G_λ ≠ curvedImpl M λ`: the principal's tie-break on `G_λ` is "highest `Φ`", and on `M` it is "highest welfare". On `convexModel` at `λ = log 4`, three concurrent lines give `curvedImpl = {0, 1, 2}` but `linImpl G_λ = {0, 2}`.

So reuse the **generic** helper `LinImplEnum.exists_strictMonoOn_enum` and replace "`R` injective" by step 2. Step 2 only needs `c` injective, which follows from A1 on `M`.

### Lean route (compiled in scratch ✓, `bp/bpD/Prelim1.lean`)

```lean
theorem cost_eq_of_bestResponse_curvedWage {lam α β : ℝ} {a b : A}
    (ha : M.BestResponse (curvedWage M α lam) a) (hb : M.BestResponse (curvedWage M β lam) b)
    (hΦ : expTransfer M lam a = expTransfer M lam b) : M.cost a = M.cost b := by
  have h1 := ha b
  have h2 := hb a
  rw [agentUtility_curvedWage, agentUtility_curvedWage, hΦ] at h1 h2
  linarith

theorem port_exists_linImplEnum_verdict : port_exists_linImplEnum := by
  intro A O _ _ M hM lam
  obtain ⟨z, -⟩ := hM.hasZeroCostAction
  have : Nonempty A := ⟨z⟩
  refine LinImplEnum.exists_strictMonoOn_enum (Set.toFinite _) ?_
  rintro a ⟨α, -, ha⟩ b ⟨β, -, hb⟩ hab
  exact hM.noDominatedActions.cost_injective (cost_eq_of_bestResponse_curvedWage ha.1.1 hb.1.1 hab)
```

Here `agentUtility_curvedWage` is the DefinitionTests lemma (or the proposed Prelims copy).

### Dependencies

- Stage C claims: none. This file is used by `PortCorollary1`, `PortCorollary2` and `PortCorollary3` only through the definition `IsCurvedImplEnum`, not through this theorem.
- Stage B: `LinImplEnum.exists_strictMonoOn_enum`, `IsSetting.hasZeroCostAction`, `IsSetting.noDominatedActions`, `NoDominatedActions.cost_injective` (Prelims).
- DefinitionTests: `agentUtility_curvedWage`.

### Missing preliminaries

- `cost_eq_of_bestResponse_curvedWage` ✓ (signature above).
- Proposed `IsCurvedImplEnum` API, mirroring Prelims' `IsLinImplEnum` namespace:
  - `IsCurvedImplEnum.mem (he) (hi : i < Ncurved M lam) : e i ∈ curvedImpl M lam`;
  - `IsCurvedImplEnum.exists_eq (he) (ha : a ∈ curvedImpl M lam) : ∃ k < Ncurved M lam, e k = a`;
  - `IsCurvedImplEnum.expTransfer_lt`, `expTransfer_le_iff` (`he.1.lt_iff_lt`, `he.1.le_iff_le`);
  - `IsCurvedImplEnum.injOn`.

  Each is a one-liner as in Stage B; used by Cor 1–3.

### Difficulty

Easy: about 10 lines, compiled. Risk: none.
