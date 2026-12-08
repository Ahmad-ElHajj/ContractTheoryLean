# Blueprint: main.tex Prop 7 (survival-function representation of `Φ_a`)

Lean file: `CurvedContracts/Results/PropLaplace.lean`, with the claims `prop_laplace`,
`prop_laplace_a`, `prop_laplace_b` and `prop_laplace_c`. Source: main.tex §3, Proposition 7 and
(a)–(c).

All four are **true**. None is flagged, and PORTING and the audits raise nothing.
A_round1 notes that `curvatureElasticity`'s `deriv` is genuine at `λ = 0`, which is "the content of
Prop 2(d)/7". The junk value of `η` at `R_a = 0` is excluded by `0 < expReward M a` in (a)–(c).

Everything here uses the shared φ/Φ API of PropPhi.md §C:
- `transferDeriv M k lam a := M.payment (fun j => ∫ s in (0:ℝ)..M.reward j, s^k * exp (lam*s)) a`;
- `iteratedDeriv_expTransfer` ✓ and `hasDerivAt_transferDeriv` ✓;
- the layer cake `payment_integral_eq_setIntegral_survival` ✓;
- `transferDeriv_sq_le` ✓ (Cauchy–Schwarz by the discriminant);
- `convexOn_log_of_sq_deriv_le`;
- `hasSum_curvedTransform` ✓.

`IsSetting M` is used only for `hr : ∀ j, 0 ≤ M.reward j` (`hM.1`). The survival representation
genuinely needs it, since `survival` is integrated over `(0, ∞)` only.

---

## `prop_laplace`

```lean
def prop_laplace : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ (a : A) (lam : ℝ),
    expTransfer M lam a = ∫ s in Set.Ioi (0 : ℝ), Real.exp (lam * s) * survival M a s ∧
      HasSum (fun k : ℕ => moment M (k + 1) a / (k + 1).factorial * lam ^ k)
        (expTransfer M lam a)
```
Statement. `Φ_a(λ) = ∫_0^∞ e^{λs} S_a(s) ds = ∑_{k≥0} μ_{a,k+1} λ^k/(k+1)!`.

**Verdict: true.**

1. Integral. `expTransfer M lam a = M.payment (fun j => ∫ s in 0..x_j, exp (lam*s)) a`, by
   `curvedTransform_eq_integral` under `Model.payment`. Then apply the layer cake with
   `h = fun s => exp (lam*s)` (continuous) ✓. "Fubini" here is only linearity of the integral
   over a finite sum: `survival = ∑_j w_j · 1[s < x_j]`.
2. Series. For each `j`, `hasSum_curvedTransform lam (x_j)` ✓. Multiply by `w_j`
   (`HasSum.mul_left`) and sum over `j` (`hasSum_sum`, finite). The sum is `expTransfer` by
   definition. The terms match since
   `∑_j w_j · (x_j^{k+1}/(k+1)! · λ^k) = (∑_j w_j x_j^{k+1})/(k+1)! · λ^k`
   (`Finset.sum_mul`, `Finset.sum_div`, `ring`), with `moment M (k+1) a = ∑_j w_j x_j^{k+1}`
   (unfold `moment`, `Model.payment`, `expectedUtility`). Use `HasSum.congr_fun` or
   `(funext …) ▸`.

Difficulty: medium-easy (the hard part, the layer cake, is ✓).

## `prop_laplace_a`

```lean
def prop_laplace_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      (∀ (k : ℕ) (lam : ℝ),
        iteratedDeriv k (fun l => expTransfer M l a) lam =
            ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (lam * s) * survival M a s ∧
          0 < iteratedDeriv k (fun l => expTransfer M l a) lam) ∧
      (∀ lam, 0 < expTransfer M lam a) ∧ StrictMono (fun l => expTransfer M l a) ∧
      ConvexOn ℝ Set.univ (fun l => expTransfer M l a)
```
**True.**
1. `iteratedDeriv k Φ = transferDeriv M k · a` (`iteratedDeriv_expTransfer` ✓). Then apply the
   layer cake with `h = fun s => s^k * exp (lam*s)`. The integrand `h s * survival M a s` is
   syntactically `s ^ k * Real.exp (lam * s) * survival M a s` ✓.
2. Positivity (`transferDeriv_pos`). From `R_a = ∑ w_j x_j > 0` there is `j` with `w_j > 0` and
   `x_j > 0` (by contradiction: otherwise every term is `0`, using `Finset.sum_eq_zero`). That
   term has `∫_0^{x_j} s^k e^{λs} > 0` (`intervalIntegral.intervalIntegral_pos_of_pos_on`); the
   others are `≥ 0` (`intervalIntegral.integral_nonneg`). Conclude with `Finset.sum_pos'`.
3. `0 < Φ(λ)` is the case `k = 0` (`transferDeriv_zero`).
4. `StrictMono`: `strictMono_of_deriv_pos`, where `deriv Φ = transferDeriv 1 > 0`.
5. `ConvexOn`: `MonotoneOn.convexOn_of_deriv convex_univ`. The derivative `transferDeriv 1` is
   monotone (`monotone_of_deriv_nonneg`, its derivative `transferDeriv 2 ≥ 0`). Alternatively
   `convexOn_univ_of_deriv2_nonneg`.

Difficulty: medium-easy.

## `prop_laplace_b`

```lean
def prop_laplace_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      ConvexOn ℝ Set.univ (fun l => Real.log (expTransfer M l a)) ∧
      (∀ lam, curvatureElasticity M lam a =
        (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (lam * s) * survival M a s) /
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (lam * s) * survival M a s) ∧
      curvatureElasticity M 0 a = moment M 2 a / (2 * expReward M a) ∧
      Monotone (fun l => curvatureElasticity M l a)
```
Statement. `Φ_a` is log-convex. The elasticity `η = Φ'/Φ` is the ratio of the two Laplace
integrals, equals `μ₂/(2R)` at `0`, and is non-decreasing.

**Verdict: true.**

Let `f = Φ_a`, `f' = transferDeriv 1`, `f'' = transferDeriv 2`. Then `f > 0` (part (a)), and
`f'² ≤ f f''` (`transferDeriv_sq_le` ✓, with `transferDeriv 0 = Φ`).
1. Log-convexity and monotone `f'/f`: the generic `convexOn_log_of_sq_deriv_le` (PropPhi.md §C).
   - `(f'/f)' = (f'' f − f'²)/f² ≥ 0` (`HasDerivAt.div`), so `monotone_of_deriv_nonneg`.
   - `(log ∘ f)' = f'/f` (`HasDerivAt.log`, `f ≠ 0`), so
     `MonotoneOn.convexOn_of_deriv convex_univ` gives convexity of `log ∘ f`.
2. `curvatureElasticity M lam a = deriv f lam / f lam = f' lam / f lam`, by
   `(hasDerivAt_expTransfer …).deriv`. Then apply the layer cake twice: `h = s * exp (lam*s)`
   for the numerator (the claim writes `s * exp(..) * S`; note `s^1` vs `s`, so use `pow_one`),
   and `h = exp (lam*s)` for the denominator.
3. At `0`: `deriv f 0 = moment M 2 a / 2` (`hasDerivAt_expTransfer_zero` ✓), and
   `f 0 = expReward M a` (`expTransfer_zero`). Then `div_div`.
4. `Monotone η`: rewrite `η = f'/f` pointwise (step 2), then use step 1.

Difficulty: medium. Risk: keep `deriv` versus `HasDerivAt` straight; prove
`deriv (fun l => expTransfer M l a) = transferDeriv M 1 · a` once, with `funext`.

## `prop_laplace_c` (Jensen)

```lean
def prop_laplace_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      (∀ lam : ℝ, 0 ≤ lam →
        curvedTransform lam (expReward M a) ≤ expTransfer M lam a ∧
          expReward M a ≤ curvedTransform lam (expReward M a)) ∧
      ∀ lam : ℝ, lam ≤ 0 →
        expTransfer M lam a ≤ curvedTransform lam (expReward M a) ∧
          curvedTransform lam (expReward M a) ≤ expReward M a
```
**True.**
1. `λ ≥ 0`, first inequality: `(convexOn_curvedTransform h).map_sum_le` with `t = univ`,
   `w = w_j`, `p = x_j`. The weights are `≥ 0` with `∑ w = 1` (`(M.law a).total_of_fintype`).
   `∑ w_j • x_j = expReward M a` and `∑ w_j • φ(x_j) = expTransfer M lam a`; unfold
   `expReward`, `Model.payment`, `expectedUtility`, and `smul_eq_mul`.
2. `λ ≥ 0`, second inequality: `R ≤ φ_λ(R)` by `le_curvedTransform h (expReward_nonneg …)`,
   from monotonicity in `λ` and `φ_0 = id`.
3. `λ ≤ 0`: `(concaveOn_curvedTransform h).le_map_sum` and `curvedTransform_le`.

`0 < R` is not needed. Difficulty: easy.

## Dependencies

- Stage C claims: none needed as verdicts. Shared API from PropPhi.md (§A–C). `prop_laplace_c`
  is main.tex's "Jensen + Prop 2(d)". In Lean it uses `le_curvedTransform` and
  `curvedTransform_le`, which come from `strictMono_curvedTransform_lam` ✓.
- Downstream:
  - `prop_orders_a` (PropOrders) reuses the layer cake, `transferDeriv` and the generic
    log-convexity lemma.
  - `prop_elasticity` (PropElasticity, another writer) reuses `curvatureElasticity = f'/f` and
    `hasDerivAt_expTransfer`.
  - `cor_local` and `cor_equal_means` (others) reuse `hasDerivAt_expTransfer_zero` ✓ and
    `hasSum_expTransfer`.
- Stage B Prelims: `expReward_nonneg`.
- DefinitionTests (to move): `expTransfer_zero`, `expTransfer_nonneg`.
- Mathlib: `MeasureTheory.integral_finsetSum`, `MeasureTheory.setIntegral_indicator`,
  `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `intervalIntegral.integral_of_le`,
  `intervalIntegral.intervalIntegral_pos_of_pos_on`, `hasSum_sum`, `HasSum.mul_left`,
  `strictMono_of_deriv_pos`, `monotone_of_deriv_nonneg`, `MonotoneOn.convexOn_of_deriv`,
  `HasDerivAt.div`, `HasDerivAt.log`, `discrim_le_zero`, `ConvexOn.map_sum_le`,
  `ConcaveOn.le_map_sum`.

Note on the suggested Mathlib route for log-convexity: `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`
**does not exist** (checked by `#check`). Hölder in Mathlib is
`Real.inner_le_Lp_mul_Lq_of_nonneg` (finite sums) or `integral_mul_le_Lp_mul_Lq_of_nonneg`
(integrals), and discrete Cauchy–Schwarz is `Finset.sum_mul_sq_le_sq_mul_sq`. All of them need
square roots or `rpow` to apply here. The discriminant trick (`discrim_le_zero`, quadratic
`∑ w_j ∫_0^{x_j} (s+t)² e^{λs} ≥ 0`) avoids them and is ✓.

## Missing preliminaries

All are in PropPhi.md §C:
- `transferDeriv`, `transferDeriv_zero`, `hasDerivAt_transferDeriv` ✓, `iteratedDeriv_expTransfer` ✓;
- `hasDerivAt_expTransfer_zero` ✓;
- `transferDeriv_nonneg`, `transferDeriv_pos`, `expTransfer_pos`, `strictMono_expTransfer`,
  `convexOn_expTransfer`;
- `payment_integral_eq_setIntegral_survival` ✓, `integrableOn_mul_survival`;
- `transferDeriv_sq_le` ✓, `convexOn_log_of_sq_deriv_le`;
- `hasSum_expTransfer`;
- `convexOn_curvedTransform`, `concaveOn_curvedTransform`, `le_curvedTransform`,
  `curvedTransform_le`.

## Difficulty summary

`prop_laplace` medium-easy; `a` medium-easy; `b` medium; `c` easy.
