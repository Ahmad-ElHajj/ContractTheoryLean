# Blueprint: `PortCorollary5` (port of DRT Corollary 5, readings A and B)

Lean file: `CurvedContracts/Results/PortCorollary5.lean`. Source: DRT Cor 5; PORTING #21 (G1).
Stage B original: `corollary5` in `LinearContractTheory/Results/Corollary5.lean`.

## `port_corollary5_a` (reading A)

### Statement

Take DRT's ambiguity set and any curvature `λ`. For every affine-curved contract with
`α₀, α₁ ≥ 0`, some curved contract `(α, λ)` with `α ≥ 0` has a weakly higher worst-case payoff.

```lean
def port_corollary5_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ →
      ∃ α ≥ 0, S.worstCase (S.affineCurvedContract α₀ α₁ lam) ≤
        S.worstCase (S.curvedContract α lam)
```

## `port_corollary5_b` (reading B)

### Statement

The same, with `IsAmbiguousAt lam T` and `worstCaseAt lam T`, where the infimum is taken over
`F` compatible with `R` and `T = Φ(λ)`.

```lean
def port_corollary5_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ →
      ∃ α ≥ 0, S.worstCaseAt lam T (S.affineCurvedContract α₀ α₁ lam) ≤
        S.worstCaseAt lam T (S.curvedContract α lam)
```

### Expected verdicts: **both true**

- File docstring: true and true.
- PORTING #21: both likely true ("take `α = α₁` and apply Obs 5 for each `F`").
- Auditor C, round 1: T for both.

All sources agree.

### Proof (both readings)

Take `α = α₁`. To get `worstCase(acw) ≤ worstCase(cw α₁)` it suffices to show that
`worstCase(acw)` is a lower bound of the set whose infimum is `worstCase(cw α₁)` (GLB property).
Fix a compatible `G`; in reading B, `CompatibleAt`, which implies `Compatible`.
1. `worstCase(acw) ≤ payoff_G(acw)`, since `worstCase(acw)` is a lower bound of the set containing `payoff_G(acw)`.
2. `payoff_G(acw) ≤ payoff_G(cw α₁)` by the port of Obs 5 on the model `S.toModel G`.
   - `S.toModel G` is a setting by `AmbiguousSetting.isSetting_toModel hS hG`.
   - Its definitional identities are `S.affineCurvedContract α₀ α₁ lam = affineCurvedWage (S.toModel G) α₀ α₁ lam` and `S.curvedContract α lam = curvedWage (S.toModel G) α lam`, both `rfl`.

Junk check: both infima are genuine.
- **Reading A.** `isGLB_worstCase` holds: the set of compatible `F` is nonempty, and payoffs are bounded below by `−∑|t_j|`.
- **Reading B.** The same holds for `worstCaseAt` under `IsAmbiguousAt`, which supplies a `CompatibleAt` family. This is `isGLB_worstCaseAt` below.

### Transformed-model reuse

Stage B's `corollary5` cannot be applied as is: it is about `affineContract`/`linearContract` on `S`. Its proof transfers line by line. The only change is that `observation5` becomes the generic `payoff_const_add_le`. Stage B's `observation5` on `G_λ` would need `IsSetting G_λ` (A1, A2 on `(Φ, c)`, which fail) and would bound the wrong payoff (`payoff G_λ`, whose revenue is `Φ`); see `PortObservation5.md`.

### Lean route (both compiled in scratch ✓, `bp/bpD/Prelim3.lean`)

```lean
theorem isGLB_worstCaseAt {lam : ℝ} {T : A → ℝ} (hS : S.IsAmbiguousAt lam T) (t : O → ℝ) :
    IsGLB {payoff (S.toModel F) t | (F) (_ : S.CompatibleAt lam T F)} (S.worstCaseAt lam T t) := by
  obtain ⟨⟨-, hr, -⟩, ⟨F, hF⟩⟩ := hS
  exact isGLB_csInf ⟨_, F, hF, rfl⟩
    ⟨-∑ j, |t j|, by rintro _ ⟨G, -, rfl⟩; exact S.neg_sum_abs_le_payoff hr G t⟩

theorem port_corollary5_a_verdict : port_corollary5_a := by
  intro A O _ _ S lam hS α₀ α₁ h₀ h₁
  refine ⟨α₁, h₁, (S.isGLB_worstCase hS (S.curvedContract α₁ lam)).2 ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  have hset := AmbiguousSetting.isSetting_toModel hS hG
  calc S.worstCase (S.affineCurvedContract α₀ α₁ lam)
      ≤ payoff (S.toModel G) (S.affineCurvedContract α₀ α₁ lam) :=
        (S.isGLB_worstCase hS _).1 ⟨G, hG, rfl⟩
    _ ≤ payoff (S.toModel G) (S.curvedContract α₁ lam) :=
        payoff_const_add_le hset.hasZeroCostAction
          (limitedLiability_curvedWage (M := S.toModel G) hset.1 h₁ lam) h₀

theorem port_corollary5_b_verdict : port_corollary5_b := by
  intro A O _ _ S lam T hS α₀ α₁ h₀ h₁
  refine ⟨α₁, h₁, (isGLB_worstCaseAt hS (S.curvedContract α₁ lam)).2 ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  have hset := AmbiguousSetting.isSetting_toModel hS.1 hG.1
  calc S.worstCaseAt lam T (S.affineCurvedContract α₀ α₁ lam)
      ≤ payoff (S.toModel G) (S.affineCurvedContract α₀ α₁ lam) :=
        (isGLB_worstCaseAt hS _).1 ⟨G, hG, rfl⟩
    _ ≤ payoff (S.toModel G) (S.curvedContract α₁ lam) :=
        payoff_const_add_le hset.hasZeroCostAction
          (limitedLiability_curvedWage (M := S.toModel G) hset.1 h₁ lam) h₀
```

Two notes on the scratch code:
- In scratch, `limitedLiability_curvedWage (hr) (hα) (lam)` takes `M` implicitly. With the DefinitionTests signature, write `limitedLiability_curvedWage (S.toModel G) lam h₁ hset.1`.
- One can apply `port_observation5_verdict` directly instead of `payoff_const_add_le`.

### Dependencies

- Stage C claims: `port_observation5` (`PortObservation5`), or the shared lemma `payoff_const_add_le` that proves it.
- Stage B: `AmbiguousSetting.isGLB_worstCase`, `AmbiguousSetting.isSetting_toModel`, `AmbiguousSetting.neg_sum_abs_le_payoff` (Definition / Prelims).
- DefinitionTests: `limitedLiability_curvedWage`.

### Missing preliminaries

- `isGLB_worstCaseAt` ✓ (signature above). Shared with `PortTheorem1` (reading B) and, for the bound, with `PortLemma3`.
- `payoff_const_add_le` ✓ (see `PortObservation5.md`).

### Difficulty

Easy (both compiled). No risk.
