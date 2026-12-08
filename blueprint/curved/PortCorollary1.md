# Blueprint: `PortCorollary1` (port of DRT Corollary 1)

Lean file: `CurvedContracts/Results/PortCorollary1.lean`. Source: DRT Cor 1; PORTING #14 (G1).
Stage B original: `corollary1` in `LinearContractTheory/Results/Corollary1.lean`.

## `port_corollary1`

### Statement

Let `e` enumerate `curvedImpl M λ` by increasing `Φ(λ)`, and let `α ∈ [0, 1]`. The claim says:
- if `i + 1 < N_λ`, the curved contract `(α, λ)` implements `e i` iff `α_{e i}(λ) ≤ α < α_{e (i+1)}(λ)`;
- for the last action (`i + 1 = N_λ`), it implements `e i` iff `α_{e i}(λ) ≤ α`.

Here `α_a(λ) = minShareCurved M lam a` is the infimum of the implementing shares in `[0, 1]`.

```lean
def port_corollary1 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i < Ncurved M lam →
      ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        (i + 1 < Ncurved M lam → (Implements M (curvedWage M α lam) (e i) ↔
          minShareCurved M lam (e i) ≤ α ∧ α < minShareCurved M lam (e (i + 1)))) ∧
        (i + 1 = Ncurved M lam → (Implements M (curvedWage M α lam) (e i) ↔
          minShareCurved M lam (e i) ≤ α))
```

### Expected verdict: **false**

The sources:
- the `-- EXPECTED FALSE` comment: W at `λ = ln 2`, `i = 0`, `α = α* = 3 ln 2/13`;
- PORTING #14: likely false;
- auditor C, round 1: **F**, W exact.

The sources agree on the verdict. The witnesses differ: W (from the sources) needs an infimum
computation. I recommend **W′**, which avoids it, and it is shared with `PortObservation2` and
`PortLemma2`.

**Mechanism.** At a breakpoint the principal's welfare tie-break can keep the lower-`Φ` action.
- If welfare drops, the half-open intervals flip to `(α_i, α_{i+1}]`. That is witness W, and there `minShareCurved` is an unattained infimum.
- If welfare ties, both actions are implemented at the breakpoint. That is witness W′.

PORTING's companion claim `prop_carry_b` (closed intervals, agent side) is the true reading.

### Refutation with W′ (recommended; every step is rational)

The model is `M = wModel 1 (3/2)`, data in `PortObservation2.md`:
- outcomes `x = (0, 1, 3, 4)`;
- action 0: law `δ₁`, cost `0`;
- action 1: law `½δ₀ + ½δ₄`, cost `1`;
- action 2: law `δ₃`, cost `3/2`.

So `R = (1, 2, 3)`, `W = (1, 1, 3/2)` and `Φ(L) = (1, 15/2, 7)/L`, where `L = ln 2`.

The other data:
- `λ = L`, `α' = 2L/13 ∈ [0, 1]`;
- the enumeration `e i := if i = 0 then 0 else 1`;
- the index `i = 0`, so `i + 1 = 1 < 2 = Ncurved`.

Steps:
1. **`IsSetting M`.** This is `WpM_setting` in `audit/lean/C_C_RefuteWp.lean`.
2. **`curvedImpl M L = {0, 1}`.**
   - `⊇`: `Implements M (cw α' L) 0` and `… 1`. These are `himp` in `C_C_RefuteWp.lean`, at `α' ∈ [0, 1]`.
   - `⊆`: action 2 is never a best response for `α ≥ 0`. Its line minus action 1's is `α(Φ₂ − Φ₁) − (3/2 − 1) = −α/(2L) − 1/2 < 0`.
3. **`Ncurved M L = 2`.** Use `Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)`.
4. **`IsCurvedImplEnum M L e`.**
   - `StrictMonoOn` on `Iio 2`: the only pair is `(0, 1)`, and `Φ₀ = 1/L < Φ₁ = 15/(2L)`.
   - `e '' Iio 2 = {0, 1}`: `ext`, then case on `i < 2`.
5. **The first conjunct at `α = α'`.**
   - LHS: `Implements (cw α') (e 0 = 0)` holds.
   - RHS: `… ∧ α' < minShareCurved M L 1` is false, because `minShareCurved M L 1 ≤ α'` by `csInf_le` (bounded below by `0`; `α'` is a member, since action 1 is implemented at `α'`). This is `minShareCurved_le` below.
   - So the iff fails.

### Alternative: witness W at `α* = 3L/13`

This is the sources' witness. `M = wModel (3/2) (9/5)`, `curvedImpl = {0, 1}`, `e = (0, 1)`.
- At `α*`, action 0 is implemented: a tie with profits `10/13 > 7/26`.
- To falsify the RHS one needs `minShareCurved 1 ≤ α*`.
  - Action 1 is implemented exactly on `(α*, 1]`, as the unique best response, so `α*` is an **unattained** infimum.
  - This needs `le_of_forall_lt'`-style reasoning: for every `β ∈ (α*, 1]`, action 1 is implemented at `β`.

It is more work than W′, so it is not recommended.

**Another available witness.** Example 35 (`convexModel` in DefinitionTests) at `λ = log 4` refutes the claim at `i = 1`:
- `curvedImpl = {0, 1, 2}`;
- action 1 is implemented only at `α* = log 4/40`;
- `minShareCurved 2 = α*` is unattained, which again needs the infimum argument.

### Lean route (W′)

```lean
theorem port_corollary1_verdict : ¬ port_corollary1 := by
  intro h
  -- M := wModel 1 (3/2) …, L := Real.log 2, α' := 2 * L / 13, e := fun i => if i = 0 then 0 else 1
  have hset : IsSetting M := …
  have himp0 : Implements M (curvedWage M α' L) 0 := …   -- from C_C_RefuteWp
  have himp1 : Implements M (curvedWage M α' L) 1 := …
  have hImpl : curvedImpl M L = {0, 1} := …
  have hN : Ncurved M L = 2 := by rw [Ncurved, hImpl]; exact Set.ncard_pair (by decide)
  have he : IsCurvedImplEnum M L e := …
  have hα' : α' ∈ Set.Icc (0 : ℝ) 1 := …
  have key := ((h M hset L e he 0 (by omega) α' hα').1 (by omega)).1 himp0
  exact absurd key.2 (not_lt.2 (minShareCurved_le hα' himp1))
```

### Dependencies

- Stage C claims: none. The verdict is independent of `port_exists_linImplEnum`, since the enumeration is given explicitly.
- Existing Lean: `audit/lean/C_C_RefuteWp.lean` (the W′ facts).
- Shared witness: `wModel` (proposed; `PortObservation2.md`).
- Mathlib: `Set.ncard_pair`, `csInf_le`, `Real.log_le_sub_one_of_pos`.

### Missing preliminaries

- `minShareCurved_le {α} (hα : α ∈ Set.Icc 0 1) (ha : Implements M (curvedWage M α lam) a) : minShareCurved M lam a ≤ α` ✓. Compiled in `bp/bpD/Prelim2.lean` as `csInf_le ⟨0, fun _ hβ => hβ.1.1⟩ ⟨hα, ha⟩`. It mirrors Stage B's `minShare_le` and is shared with `PortCorollary3`.
- `IsCurvedImplEnum` API (see `PortLinImplEnum.md`).

### Difficulty

Medium. The W′ computations exist. New work, about 60 lines:
- `curvedImpl = {0, 1}`, in particular the "action 2 never a best response" direction;
- `Ncurved = 2`;
- the explicit enumeration.

Risk: low.
