# Blueprint: `PortCorollary2` (port of DRT Corollary 2)

Lean file: `CurvedContracts/Results/PortCorollary2.lean`. Source: DRT Cor 2; PORTING #15 (G1), with orchestrator decision 2.
Stage B original: `corollary2` in `LinearContractTheory/Results/Corollary2.lean`.

## `port_corollary2_a` (welfare `R − c`)

### Statement

Welfare `R − c` increases along the `Φ`-sorted enumeration of `curvedImpl M λ`.

```lean
def port_corollary2_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i + 1 < Ncurved M lam →
      welfare M (e i) ≤ welfare M (e (i + 1))
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment: witness W at `λ = ln 2`, `e = (0, 1)`, welfare `1` then `1/2`;
- PORTING #15(a): likely false;
- auditor C, round 1: **F**, W exact.

All sources agree. This is also an instance of main.tex `prop_breaks_c` (non-monotone welfare).

### Witness W (exact)

The model is `M = wModel (3/2) (9/5)`; see `PortObservation2.md` and `PortLemma1.md`:
- outcomes `x = (0, 1, 3, 4)`;
- action 0: law `δ₁`, cost `0`;
- action 1: law `½δ₀ + ½δ₄`, cost `3/2`;
- action 2: law `δ₃`, cost `9/5`.

So `R = (1, 2, 3)` and `W = (1, 1/2, 6/5)`. With `L = ln 2`, `Φ = (1, 15/2, 7)/L`.
The other data are `λ = L`, `e i := if i = 0 then 0 else 1` and `i = 0`.

Steps:
1. **`IsSetting`.**
   - A1: `R` is injective, and `R` and `c` are both increasing.
   - A2: action 2 is the unique maximizer, with `6/5`.
   - A3: `c₀ = 0`.
2. **`curvedImpl M L = {0, 1}`.**
   - Action 0 is implemented at `α = 0`. The lines are `−c`, so action 0 is the unique best response, and IR holds with `0 ≥ 0`. Alternatively, use `curvedWage M 0 L = 0` (`curvedWage_zero_share`) and the zero contract.
   - Action 1 is implemented at `α = L ≤ 1`. The lines are `ψ̄ − c = (1, 6, 26/5)`, with a unique maximum `6 ≥ 0`.
   - Action 2 is never a best response for `α ≥ 0`: `α(Φ₂ − Φ₁) − (c₂ − c₁) = −α/(2L) − 3/10 < 0`.
3. **`Ncurved = 2`.** Use `Set.ncard_pair`. The enumeration is strictly increasing in `Φ` because `1/L < 15/(2L)`.
4. **Conclusion at `i = 0`.** It reads `welfare 0 = 1 ≤ welfare 1 = 1/2`, which is false.

### Lean route

The skeleton is the same as `PortCorollary1.md`: build `hset`, `hImpl`, `hN` and `he`, then
`have := h M hset L e he 0 (by omega)` and `norm_num [welfare, expReward_wModel]`. The
implementations at `α ∈ {0, L}` are strict (unique best responses), so `Selected` is immediate.
The payments at `α = L` are `2^x − 1`.

## `port_corollary2_b` (welfare `Φ − c`)

### Statement

The welfare of `G_λ`, `Φ(λ) − c`, increases along the enumeration of `curvedImpl M λ`.

```lean
def port_corollary2_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i + 1 < Ncurved M lam →
      expTransfer M lam (e i) - M.cost (e i) ≤ expTransfer M lam (e (i + 1)) - M.cost (e (i + 1))
```

### Expected verdict: **true**

Sources:
- the file docstring: true;
- PORTING #15(b): likely true, "from Lemma 1(b)"; it adds that without the α cap the claim fails even at `λ = 0`;
- auditor C, round 1: T, with the direct proof `c' − c ≤ α'(Φ' − Φ) ≤ Φ' − Φ`; random tests, 0 failures.

All sources agree.

### Proof (direct; no `IsSetting` needed)

Let `a = e i` and `b = e (i+1)`.
1. `b ∈ curvedImpl M λ`, which is the image of the enumeration. So some `α' ∈ [0, 1]` gives `Implements (cw α') b`, and in particular `b` is a best response at `α'`.
2. `Φ_a < Φ_b`, by `StrictMonoOn` at `i < i + 1 < N_λ`.
3. The best response against `a` gives `α'Φ_a − c_a ≤ α'Φ_b − c_b`, so `c_b − c_a ≤ α'(Φ_b − Φ_a)`. Since `α' ≤ 1` and `Φ_b − Φ_a ≥ 0`, this is `≤ Φ_b − Φ_a`. Rearranging gives the claim.

**Transformed-model reuse.** Stage B's `corollary2` is not reusable on `G_λ`, for three reasons:
- it needs `IsSetting G_λ` (A1 and A2 on `(Φ, c)`), which fails;
- it is stated for `IsLinImplEnum G_λ`, whose set `linImpl G_λ` differs from `curvedImpl M λ` (the tie-break differs);
- Stage B proves it from `lemma1` + `lemma2`, and `port_lemma2` is false.

The direct argument above uses only the agent side, which does transfer.

### Lean route (compiled in scratch ✓, `bp/bpD/Prelim1.lean`)

```lean
theorem port_corollary2_b_verdict : port_corollary2_b := by
  intro A O _ _ M _ lam e he i hi
  obtain ⟨α, hα, himp⟩ : e (i + 1) ∈ curvedImpl M lam := he.2 ▸ ⟨i + 1, hi, rfl⟩
  have hlt : expTransfer M lam (e i) < expTransfer M lam (e (i + 1)) :=
    he.1 (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
  have hbr := himp.1.1 (e i)
  rw [agentUtility_curvedWage, agentUtility_curvedWage] at hbr
  nlinarith [mul_le_mul_of_nonneg_right hα.2 (sub_nonneg.2 hlt.le)]
```

(`agentUtility_curvedWage` takes implicit `M` in the scratch version; adapt to the
DefinitionTests/Prelims signature `(M) (α lam) (a)`.)

### Dependencies (file)

- Stage C claims: none. (b) does not need `port_lemma1_b`.
- Stage B / Prelims: `IsSetting` lemmas for (a).
- DefinitionTests: `agentUtility_curvedWage`, `curvedTransform_log_natCast` (for (a)).
- Shared witness: `wModel` (for (a)).

### Missing preliminaries

- `agentUtility_curvedWage` ✓ (move to Prelims).
- `wModel` and its facts (shared; see `PortObservation2.md`).
- `IsCurvedImplEnum` API (see `PortLinImplEnum.md`).

### Difficulty

- (a): medium. It needs the `curvedImpl = {0, 1}` computation on W, as in `PortCorollary1`. If both files are done, share a lemma `curvedImpl_wModel`. W and W′ have the same `curvedImpl = {0, 1}` at `λ = ln 2`, with different implementing shares.
- (b): easy, and already compiled.
