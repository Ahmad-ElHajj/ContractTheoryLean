# Blueprint: `PortObservation5` (port of DRT Observation 5)

Lean file: `CurvedContracts/Results/PortObservation5.lean`. Source: DRT Obs 5; PORTING #19 (G1).
Stage B original: `observation5` in `LinearContractTheory/Results/Observation5.lean`.

## `port_observation5`

### Statement

Let `α₀, α₁ ≥ 0` and let `λ` be any curvature. The affine-curved contract `α₀ + α₁ φ_λ(x)` pays
the principal at most what the curved contract `(α₁, λ)` pays.

```lean
def port_observation5 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → ∀ lam : ℝ,
      payoff M (affineCurvedWage M α₀ α₁ lam) ≤ payoff M (curvedWage M α₁ lam)
```

### Expected verdict: **true**

- The file docstring says true.
- PORTING #19 rates it likely true.
- Auditor C, round 1: T (random tests, 0 failures).

All sources agree.

### Proof

Write `t = cw α₁ λ`. Then `affineCurvedWage M α₀ α₁ λ = fun j => α₀ + t j`, so every expected
payment rises by the same constant `α₀`.

1. `t` has limited liability, because rewards are `≥ 0` and `φ_λ ≥ 0` on `[0, ∞)`.
2. The affine contract `α₀ + t` also has limited liability. By A3 it implements some `b` (`exists_implements`).
3. A constant shift changes neither the agent's best responses nor the principal's ranking among them: both utilities and profits move by `±α₀`. So `b` is also `Selected` under `t` (`selected_iff_of_payment_eq_add`).
4. IR holds under `t`, by limited liability of `t` and A3 (`participates_of_zero_cost`). Hence `Implements M t b`.
5. Compare profits: `payoff(α₀ + t) = R_b − (T_b + α₀) ≤ R_b − T_b = payoff(t)`.

### Transformed-model reuse

On `G_λ = transformedModel M λ` we have `affineWage G_λ α₀ α₁ = affineCurvedWage M α₀ α₁ λ` and
`linearWage G_λ α₁ = curvedWage M α₁ λ`, both by `rfl`. Still, Stage B's `observation5 G_λ`
cannot be applied, for two reasons:

- It needs `IsSetting G_λ`, that is, A1 and A2 on `(Φ, c)`, and these fail in general. The proof itself only uses nonnegative rewards and A3, both of which do hold on `G_λ`.
- It concludes about `payoff G_λ`, whose revenue is `Φ`, not `payoff M`.

So the plan is to **re-run Stage B's proof on `M`**. The proof never uses linearity, so state it
generically, for any contract `t` with limited liability (compiled ✓):

```lean
theorem payoff_const_add_le [Finite A] (hz : HasZeroCostAction M.cost) {t : O → ℝ}
    (ht : Model.LimitedLiability t) {k : ℝ} (hk : 0 ≤ k) :
    payoff M (fun j => k + t j) ≤ payoff M t := by
  have hpay : ∀ a, M.payment (fun j => k + t j) a = M.payment t a + k := fun a => by
    rw [payment_const_add]; ring
  obtain ⟨b, hb⟩ := exists_implements (t := fun j => k + t j) hz (fun j => add_nonneg hk (ht j))
  have hsel : M.Selected t b := (selected_iff_of_payment_eq_add k hpay).1 hb.1
  obtain ⟨z, hz⟩ := hz
  have hlin : Implements M t b := ⟨hsel, M.participates_of_zero_cost ht hz hsel.1⟩
  rw [payoff_eq hb, payoff_eq hlin, Model.profit, Model.profit, hpay]
  linarith

theorem port_observation5_verdict : port_observation5 := by
  intro A O _ _ M hM α₀ α₁ h₀ h₁ lam
  exact payoff_const_add_le hM.hasZeroCostAction
    (limitedLiability_curvedWage M lam h₁ hM.1) h₀
```

Both were compiled in scratch (`bp/bpD/Prelim1.lean`, `Prelim3.lean`). The `fun j => k + t j`
form unifies with `affineCurvedWage M α₀ α₁ lam` by definitional unfolding: the scratch proof
passes `affineCurvedWage …` directly to `payoff_const_add_le`.

### Dependencies

- Stage C claims: none. **Used by** `PortCorollary5` (both readings), applied to `S.toModel G`.
- Stage B (Prelims / Definition): `payment_const_add`, `selected_iff_of_payment_eq_add`, `exists_implements`, `payoff_eq`, `IsSetting.hasZeroCostAction`.
- atlas: `Model.participates_of_zero_cost`.
- DefinitionTests: `limitedLiability_curvedWage (M) (lam) (hα) (hr)`.

### Missing preliminaries

- `payoff_const_add_le` ✓. Generic in `t`; propose it for `CurvedContracts/Prelims.lean`. It could equally live in Stage B Prelims, but Stage B is frozen.
- `limitedLiability_curvedWage` ✓ (move to Prelims).

### Difficulty

Easy (compiled). No risk.
