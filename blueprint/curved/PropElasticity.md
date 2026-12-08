# Blueprint: `CurvedContracts/Results/PropElasticity.lean` (main.tex Prop 24, §6)

Writer: bpC.

Both claims follow from one **local formula**. Near `λ₀`,

  `U_i(λ) = R_i − (c_i − c_k) Φ_i(λ)/(Φ_i(λ) − Φ_k(λ))`,

which holds because the unique-binding-constraint hypothesis persists in a neighbourhood. Differentiate it with the quotient rule.

---

## 1. `prop_elasticity`

### Statement

If at `λ₀` action `i` is implemented with a unique binding constraint against `k` (`UniqueBindingConstraint M λ₀ i k`: `Φ_k < Φ_i`, `c_k < c_i`, every third action strictly worse at the indifference share), and `R_k > 0`, then `U_i` has derivative

  `(c_i − c_k) · ρ/(1 − ρ)² · (η_i − η_k)` at `λ₀`,

with `ρ = ρ_{ki}(λ₀)` and `η = Φ'/Φ` (`curvatureElasticity`, defined with `deriv`).

```lean
def prop_elasticity : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (i k : A) (lam₀ : ℝ), UniqueBindingConstraint M lam₀ i k → 0 < expReward M k →
      HasDerivAt (fun lam => curvedUtility M lam i)
        ((M.cost i - M.cost k) * (transferRatio M lam₀ k i / (1 - transferRatio M lam₀ k i) ^ 2) *
          (curvatureElasticity M lam₀ i - curvatureElasticity M lam₀ k)) lam₀
```

### Expected verdict: **true**

- Not flagged.
- B checked it numerically on 2792 cases (max relative error 4e-5). E derived it by hand. A: the junk division never fires, since `UBC` gives `Φ_i > Φ_k` and `R_k > 0` gives `Φ_k > 0`.

### Proof

1. **`Φ` is smooth in `λ`.** `λ ↦ φ_λ(y)` is the `dslope` of `l ↦ e^{l y}` at `0`, hence analytic (✓ `analyticAt_curvedTransform`), and so is `Φ_a`, a finite sum (✓ `analyticAt_expTransfer`). So `HasDerivAt (Φ_a) (deriv Φ_a λ₀) λ₀`.
2. **`UBC` persists.** Each conjunct is a strict inequality between continuous functions of `λ` near `λ₀`:
   - `Φ_k < Φ_i`;
   - `c_k < c_i`, which is constant;
   - for each `j ∉ {i, k}`, `α₀(λ) Φ_j − c_j < α₀(λ) Φ_i − c_i`, with `α₀(λ) = (c_i − c_k)/(Φ_i(λ) − Φ_k(λ))`. This is continuous where `Φ_i − Φ_k ≠ 0`, which holds near `λ₀`.

   There are finitely many `j`, so `∀ᶠ λ in 𝓝 λ₀, UBC M λ i k` (P-UBC1).
3. **Local formula.** If `UBC M λ i k`, then:
   - `minCurvedShare M λ i = α₀(λ)` (`UniqueBindingConstraint.minCurvedShare_eq`, `DefinitionTests`);
   - `P_i(λ) = α₀(λ) Φ_i(λ)` (`minCurvedPayment_eq`);
   - so `U_i(λ) = R_i − (c_i − c_k) Φ_i/(Φ_i − Φ_k)` (P-UBC2).
4. **Differentiate.** Write `D = Φ_i − Φ_k > 0`. Then
   `(Φ_i/D)' = (Φ_i' D − Φ_i D')/D² = (Φ_i Φ_k' − Φ_i' Φ_k)/D²`,
   so `U_i'(λ₀) = (c_i − c_k)(Φ_i' Φ_k − Φ_i Φ_k')/D²`.
5. **Match the target.**
   - `ρ/(1 − ρ)² = Φ_k Φ_i/D²`.
   - `η_i − η_k = (Φ_i' Φ_k − Φ_k' Φ_i)/(Φ_i Φ_k)`.
   - Their product is `(Φ_i' Φ_k − Φ_k' Φ_i)/D²`.
   - Nonzero denominators: `Φ_k(λ₀) > 0`, because `R_k > 0` and `expTransfer_eq_zero_iff`; `Φ_i > Φ_k > 0`; `D > 0`.

### Lean route

```text
have hd : ∀ a, HasDerivAt (fun l => expTransfer M l a) (deriv (fun l => expTransfer M l a) λ₀) λ₀ :=
  fun a => (analyticAt_expTransfer M a λ₀).differentiableAt.hasDerivAt
have hloc : (fun l => curvedUtility M l i) =ᶠ[𝓝 λ₀]
    fun l => expReward M i - (M.cost i - M.cost k) * (expTransfer M l i /
      (expTransfer M l i - expTransfer M l k)) :=
  (UBC.eventually …).mono fun l hl => UBC.curvedUtility_eq …
refine (((hd i).div ((hd i).sub (hd k)) hD).const_mul _ |>.const_sub _).congr_of_eventuallyEq hloc |>.congr_deriv ?_
-- value: unfold transferRatio curvatureElasticity; field_simp; ring
```

Mathlib: `HasDerivAt.div`, `HasDerivAt.sub`, `HasDerivAt.const_mul`, `HasDerivAt.const_sub`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_deriv`, `AnalyticAt.differentiableAt`, `Filter.eventually_all`, `ContinuousAt.eventually_lt`.

Imports: `Mathlib.Analysis.SpecialFunctions.ExpDeriv` (for `analyticAt_rexp`; the scratch proof of `analyticAt_curvedTransform` needs it, and `Definition.lean` does not import it).

### Dependencies

- `DefinitionTests`: `UniqueBindingConstraint.minCurvedShare_eq`, `minCurvedPayment_eq`, `expTransfer_eq_zero_iff`, `expTransfer_nonneg`.
- Proposed preliminaries: P-AN (analyticity), P-UBC1, P-UBC2.

### Difficulty

Medium. The analytic input is done (✓). The rest is filter bookkeeping and `field_simp`.

---

## 2. `prop_elasticity_zero`

### Statement

The case `λ₀ = 0`:

  `U_i'(0) = (c_i − c_k)(μ_{i,2} R_k − μ_{k,2} R_i)/(2 (R_i − R_k)²)`.

```lean
def prop_elasticity_zero : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, UniqueBindingConstraint M 0 i k → 0 < expReward M k →
      HasDerivAt (fun lam => curvedUtility M lam i)
        ((M.cost i - M.cost k) * (moment M 2 i * expReward M k - moment M 2 k * expReward M i) /
          (2 * (expReward M i - expReward M k) ^ 2)) 0
```

### Expected verdict: **true**

Not flagged. E checked `η(0) = μ₂/(2R)`; B checked it numerically.

### Proof

Same as `prop_elasticity`, with two extra facts:
- `Φ_a(0) = R_a` (`expTransfer_zero`);
- `Φ_a'(0) = μ_{a,2}/2` (P-D0), because `∂_λ φ_λ(y)|_{λ=0} = ∫_0^y s ds = y²/2`.

Substituting into step 4 gives `(c_i − c_k)((μ_{i,2}/2) R_k − R_i (μ_{k,2}/2))/(R_i − R_k)²`, which is the target. Here `R_i − R_k = Φ_i(0) − Φ_k(0) > 0`.

You can either reuse step 4's local `HasDerivAt` directly, or apply `prop_elasticity` and rewrite `curvatureElasticity M 0 a = (μ_{a,2}/2)/R_a` with `HasDerivAt.deriv`.

### Lean route for P-D0

`hasDerivAt_curvedTransform_lam_zero (y) : HasDerivAt (fun l => curvedTransform l y) (y ^ 2 / 2) 0`.

The `PropPhi` blueprint (§B of its preliminaries) already lists this lemma, and also `hasDerivAt_curvedTransform_lam (y λ) : HasDerivAt (fun l => curvedTransform l y) (∫ s in 0..y, s * exp (λ * s)) λ`, both marked ✓ (compiled by that writer). **Reuse them**; the routes below are only for the case where they are unavailable.

- **Preferred:** from `prop_phi_d` (`PropPhi`) at `k = 1`:
  - `iteratedDeriv 1 = deriv` (`iteratedDeriv_one`);
  - the value is `∫ s in 0..y, s * exp (0 * s) = y²/2` (`integral_id`);
  - differentiability from analyticity (✓).

  Case `y = 0`: `φ_l(0) = 0` is constant.
- **Fallback, without `PropPhi`:** take the integral form (`prop_phi_a`) and `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`.

Then `hasDerivAt_expTransfer_zero : HasDerivAt (fun l => expTransfer M l a) (moment M 2 a / 2) 0` follows by `HasDerivAt.sum`/`const_mul` over the finite sum.

### Dependencies

- `prop_phi_d` (or `prop_phi_a`) in `PropPhi`.
- Otherwise as `prop_elasticity`, plus `expTransfer_zero`.

### Difficulty

Medium.

---

## Missing preliminaries

- ✓ **P-AN** `analyticAt_curvedTransform (y λ) : AnalyticAt ℝ (fun l => curvedTransform l y) λ`, via `curvedTransform_eq_dslope : curvedTransform λ y = dslope (fun l => Real.exp (l * y)) 0 λ` and `AnalyticAt.dslope`. Also `analyticAt_expTransfer (M) (a) (λ)` and `continuous_expTransfer (M) (a)`.
- **P-UBC1** `UniqueBindingConstraint.eventually (h : UniqueBindingConstraint M λ₀ i k) : ∀ᶠ λ in 𝓝 λ₀, UniqueBindingConstraint M λ i k` (needs `[Fintype A]`, continuity of `Φ`).
- **P-UBC2** `UniqueBindingConstraint.curvedUtility_eq (hr : ∀ j, 0 ≤ M.reward j) (h : UBC M λ i k) : curvedUtility M λ i = expReward M i - (M.cost i - M.cost k) * (expTransfer M λ i / (expTransfer M λ i - expTransfer M λ k))`.
- **P-D0** `hasDerivAt_expTransfer_zero (a) : HasDerivAt (fun l => expTransfer M l a) (moment M 2 a / 2) 0`. Obtain it as a finite sum of `PropPhi`'s ✓ `hasDerivAt_curvedTransform_lam_zero`.
