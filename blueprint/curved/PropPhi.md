# Blueprint: main.tex Prop 2 (properties of `φ_λ`) and the shared φ/Φ API

Lean file: `CurvedContracts/Results/PropPhi.lean` (claims `prop_phi_a` … `prop_phi_h`, plus
`prop_phi_b_contract`). Source: main.tex §2, Proposition 2 (`prop:phi`) and its proof sketch.

Every claim here is **true**. The file's module docstring marks all nine as "not flagged". PORTING
and the audit reports agree: the audits checked `prop_phi_c`'s `α ∈ ℝ` reading
(B_round1 table, E_round1 S5) and found no other issue. Nothing needs a refutation.

This file also carries the **shared φ/Φ API** (§ "Missing preliminaries" below). The other
blueprints of §§1–3 (Sandwich, RemReadings, PropLimits, PropSmallM, PropExpost, PropLaplace,
RemCertaintyEquiv, PropOrders, PropExtreme, PropNoise) cite it by lemma name.

Conventions: `φ_λ = curvedTransform lam`, `w_j = (M.law a).weights j`, `x_j = M.reward j`.
"✓" means the lemma was compiled sorry-free in scratch
(`/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpA/PhiAPI.lean`, 2026-12-08, run with
`lake env lean`). Its full text is in the appendix of this file, so it survives a scratch cleanup.

---

## Missing preliminaries: the shared φ/Φ API

Proposed home: a new file `CurvedContracts/Prelims.lean`, namespace `CurvedContracts`, with
`public import CurvedContracts.Definition` and `public import LinearContractTheory.Prelims`. It
also needs these Mathlib imports, which `Definition.lean` does not have:
- `Mathlib.Analysis.SpecialFunctions.Integrals.Basic`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`,
  `Mathlib.Analysis.SpecialFunctions.Exponential`;
- `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`,
  `Mathlib.Analysis.Calculus.ParametricIntervalIntegral`;
- `Mathlib.Analysis.Convex.Deriv`, `Mathlib.Analysis.Convex.Jensen`,
  `Mathlib.Analysis.Convex.SpecificFunctions.Basic`;
- `Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas`, `Mathlib.Algebra.QuadraticDiscriminant`.

The scratch file compiles with exactly these imports on top of `CurvedContracts.Definition`.

The proving agents should not import `CurvedContracts.DefinitionTests`, because it imports
`Results.PortLemma2`. Its basic lemmas (`curvedTransform_of_ne`, `payment_curvedWage`,
`ALG_le_CUR`, …) should **move** to `Prelims` (the names below), and DefinitionTests then reuses
them. Watch the name clashes: DefinitionTests declares its copies in
`CurvedContracts.DefinitionTests`, which shadows `CurvedContracts.*` inside that namespace, so
moving them is safe.

**The `λ = 0` branch.** Everything goes through **one** identity, `curvedTransform_eq_integral`
(`φ_λ(y) = ∫_0^y e^{λs} ds` for *every* `λ` and `y`). It is proved by the fundamental theorem of
calculus from `hasDerivAt_curvedTransform` (`φ_λ' = e^{λ·}`, whose two cases are trivial). After
it, every `λ`-derivative is a parametric interval integral with no case split on `λ`. Monotonicity
in `λ` uses a second identity instead, `φ_λ(y) = y · φ_{λy}(1)`, so everything is a function of
the single variable `u = λy`.

### A. `φ_λ` itself

| Lemma (proposed signature) | Proof / Mathlib | Status |
|---|---|---|
| `curvedTransform_zero_left (y) : curvedTransform 0 y = y` | `simp [curvedTransform]` | ✓ (DefinitionTests) |
| `curvedTransform_of_ne {lam} (h : lam ≠ 0) (y) : curvedTransform lam y = (exp (lam*y) - 1)/lam` | `simp [curvedTransform, h]` | ✓ |
| `curvedTransform_zero_right (lam) : curvedTransform lam 0 = 0` | cases | ✓ |
| `hasDerivAt_curvedTransform (lam y) : HasDerivAt (curvedTransform lam) (exp (lam*y)) y` | `λ=0`: `hasDerivAt_id`; else `((hasDerivAt_id' y).const_mul lam).exp.sub_const 1 \|>.div_const lam`, then `field_simp` | ✓ |
| `deriv_curvedTransform (lam) : deriv (curvedTransform lam) = fun y => exp (lam*y)` | `.deriv` | ✓ |
| `continuous_curvedTransform (lam) : Continuous (curvedTransform lam)` | from `HasDerivAt` | ✓ |
| `curvedTransform_eq_integral (lam y) : curvedTransform lam y = ∫ s in (0:ℝ)..y, exp (lam*s)` | `intervalIntegral.integral_eq_sub_of_hasDerivAt` + `curvedTransform_zero_right` | ✓ |
| `curvedTransform_add (lam y s) : curvedTransform lam (y+s) = curvedTransform lam s + exp (lam*s) * curvedTransform lam y` | cases; `Real.exp_add`, `field_simp`, `ring` | ✓ |
| `curvedTransform_mul (lam y) {k} (hk : k ≠ 0) : curvedTransform lam (k*y) = k * curvedTransform (k*lam) y` | cases; `field_simp` | ✓ |
| `curvedTransform_eq_mul_one (lam y) : curvedTransform lam y = y * curvedTransform (lam*y) 1` | `curvedTransform_mul` with `k = y` (`y = 0` separately) | ✓ |
| `strictMono_curvedTransform (lam) : StrictMono (curvedTransform lam)` | DefinitionTests `curvedTransform_strictMono` (or `strictMono_of_deriv_pos`) | ✓ (DT) |
| `curvedTransform_pos {lam y} (hy : 0 < y) : 0 < curvedTransform lam y`, `curvedTransform_nonneg (hy : 0 ≤ y)` | from strict mono | ✓ (DT) |
| `curvedTransform_lt_inv_abs {lam} (hl : lam < 0) (y) : curvedTransform lam y < 1/|lam|` | `(1 − e^{λy})/|λ|`, `Real.exp_pos` | easy |
| `convexOn_curvedTransform {lam} (h : 0 ≤ lam) : ConvexOn ℝ univ (curvedTransform lam)` | `MonotoneOn.convexOn_of_deriv convex_univ` + `deriv_curvedTransform`; `e^{λ·}` monotone | easy |
| `concaveOn_curvedTransform {lam} (h : lam ≤ 0) : ConcaveOn ℝ univ (curvedTransform lam)` | `AntitoneOn.concaveOn_of_deriv` | easy |
| `strictConvexOn_curvedTransform (h : 0 < lam)`, `strictConcaveOn_curvedTransform (h : lam < 0)` (on `univ`) | `StrictMono.strictConvexOn_univ_of_deriv` / `StrictAnti.strictConcaveOn_univ_of_deriv` | easy |

### B. `φ_λ(y)` as a function of `λ`

| Lemma | Proof / Mathlib | Status |
|---|---|---|
| `strictMono_curvedTransform_one : StrictMono fun u => curvedTransform u 1` | `strictConvexOn_exp.secant_strict_mono` (base point 0) for `u, v ≠ 0`; `Real.add_one_lt_exp` for the comparisons with `φ_0(1) = 1` | ✓ |
| `one_lt_curvedTransform_one {u} (hu : 0 < u) : 1 < curvedTransform u 1`, `curvedTransform_one_lt_one (hu : u < 0)` | special cases (`φ_0(1) = 1`) | ✓ (inside the proof above) |
| `strictMono_curvedTransform_lam {y} (hy : 0 < y) : StrictMono fun l => curvedTransform l y` | `curvedTransform_eq_mul_one` + the above | ✓ |
| `monotone_curvedTransform_lam {y} (hy : 0 ≤ y) : Monotone fun l => curvedTransform l y` | `y = 0`: constant | easy |
| `le_curvedTransform {lam y} (hl : 0 ≤ lam) (hy : 0 ≤ y) : y ≤ curvedTransform lam y`; `curvedTransform_le (hl : lam ≤ 0) (hy : 0 ≤ y) : curvedTransform lam y ≤ y` | monotone in `λ` + `φ_0 = id` | easy |
| `hasDerivAt_integral_pow_mul_exp (k : ℕ) (y lam) : HasDerivAt (fun l => ∫ s in (0:ℝ)..y, s^k * exp (l*s)) (∫ s in (0:ℝ)..y, s^(k+1) * exp (lam*s)) lam` | `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, ball of radius 1, constant bound `|y|^(k+1) e^{(|λ|+1)|y|}` | ✓ |
| `iteratedDeriv_curvedTransform_lam (k) (y) : iteratedDeriv k (fun l => curvedTransform l y) = fun lam => ∫ s in (0:ℝ)..y, s^k * exp (lam*s)` | induction, `iteratedDeriv_succ`, `HasDerivAt.deriv` | ✓ |
| `hasDerivAt_curvedTransform_lam (y lam) : HasDerivAt (fun l => curvedTransform l y) (∫ s in (0:ℝ)..y, s * exp (lam*s)) lam` | `k = 0` | ✓ |
| `hasDerivAt_curvedTransform_lam_zero (y) : HasDerivAt (fun l => curvedTransform l y) (y^2/2) 0` | `integral_id` | ✓ |
| `continuous_curvedTransform_lam (y) : Continuous fun l => curvedTransform l y` | from the above | easy |
| `hasSum_curvedTransform (lam y) : HasSum (fun k : ℕ => y^(k+1) / (k+1)! * lam^k) (curvedTransform lam y)` | `NormedSpace.expSeries_div_hasSum_exp`, `Real.exp_eq_exp_ℝ`, `hasSum_nat_add_iff' 1`, `HasSum.div_const`; `λ = 0`: `hasSum_ite_eq` | ✓ |
| `deriv_deriv_curvedTransform (lam) : deriv (deriv (curvedTransform lam)) = fun y => lam * exp (lam*y)` | `deriv_curvedTransform`, chain rule | easy |
| `strictAnti_curvedTransform_ratio {y y'} (hy : 0 < y) (hyy' : y < y') : StrictAnti fun l => curvedTransform l y / curvedTransform l y'` | `prop_phi_h` part 1 | medium |
| `tendsto_curvedTransform_ratio_atBot (hy : 0 < y) (hyy' : y < y') : Tendsto (fun l => curvedTransform l y / curvedTransform l y') atBot (𝓝 1)`; `…_atTop … (𝓝 0)` | `prop_phi_h` parts 2 and 4 | easy |
| `exists_curvedTransform_ratio (hy : 0 < y) (hyy' : y < y') (hr0 : 0 < r) (hr1 : r < 1) : ∃ lam, curvedTransform lam y / curvedTransform lam y' = r` | IVT (`mem_range_of_exists_le_of_exists_ge`) + the limits + continuity | easy |

### C. Expected transfer `Φ_a(λ)` and the `mgf`

`variable [Fintype O] (M : Model A O)`. The first group is moved from DefinitionTests (all ✓ there):
`payment_curvedWage` (`M.payment (curvedWage M α lam) a = α * expTransfer M lam a`),
`agentUtility_curvedWage`, `profit_curvedWage`, `expTransfer_zero` (`Φ_a(0) = R_a`),
`expTransfer_nonneg`, `expTransfer_eq_mgf` (`λ ≠ 0`), `mgf_zero`, `mgf_pos`, `moment_one`,
`certaintyEquiv_zero`, `expTransfer_eq_curvedTransform_certaintyEquiv`, `expTransfer_eq_zero_iff`,
`limitedLiability_curvedWage`, `monotone_curvedWage`, `mem_curvatureSet_iff`, `curvedWage_zero`.
"Curved on `M` = linear on `transformedModel M λ`" is
`linearWage (transformedModel M lam) α = curvedWage M α lam := rfl` (agent side and principal
side differ, because `transformedModel` also changes the principal's reward. Use it only for the
agent side: `M.BestResponse (curvedWage M α lam) a ↔ (transformedModel M lam).BestResponse
(linearWage _ α) a` is `Iff.rfl`).

New:

| Lemma | Proof | Status |
|---|---|---|
| `expectedUtility_curvedTransform {X} [Fintype X] {lam} (h : lam ≠ 0) (u : X → ℝ) (p : StdSimplex ℝ X) : expectedUtility (fun x => curvedTransform lam (u x)) p = (expectedUtility (fun x => exp (lam * u x)) p - 1) / lam` | copy of `expTransfer_eq_mgf`'s proof (`total_of_fintype`) | easy |
| `expectedUtility_exp_pos (u) (p) : 0 < expectedUtility (fun x => exp (u x)) p` | copy of `mgf_pos` | easy |
| *(helper def)* `transferDeriv (M) (k : ℕ) (lam) (a) : ℝ := M.payment (fun j => ∫ s in (0:ℝ)..M.reward j, s^k * exp (lam*s)) a` (`Φ_a^{(k)}(λ)`) | definition | — |
| `transferDeriv_zero : transferDeriv M 0 lam a = expTransfer M lam a` | `curvedTransform_eq_integral` | easy |
| `hasDerivAt_transferDeriv (k lam a) : HasDerivAt (fun l => transferDeriv M k l a) (transferDeriv M (k+1) lam a) lam` | `HasDerivAt.fun_sum` + `const_mul` | ✓ (as `hasDerivAt_payment_integral`) |
| `iteratedDeriv_expTransfer (k a) : iteratedDeriv k (fun l => expTransfer M l a) = fun lam => transferDeriv M k lam a` | induction | ✓ |
| `hasDerivAt_expTransfer (lam a) : HasDerivAt (fun l => expTransfer M l a) (transferDeriv M 1 lam a) lam`; `deriv_expTransfer` | `k = 0` | ✓ (via the above) |
| `hasDerivAt_expTransfer_zero (a) : HasDerivAt (fun l => expTransfer M l a) (moment M 2 a / 2) 0` | `integral_id` | ✓ |
| `transferDeriv_nonneg (hr : ∀ j, 0 ≤ M.reward j) (k lam a) : 0 ≤ transferDeriv M k lam a` | `intervalIntegral.integral_nonneg` | easy |
| `transferDeriv_pos (hr) (hR : 0 < expReward M a) (k lam) : 0 < transferDeriv M k lam a` | some `j` has `w_j > 0`, `x_j > 0` (else `R_a = 0`); `intervalIntegral.intervalIntegral_pos_of_pos_on`; `Finset.sum_pos'` | easy |
| `expTransfer_pos (hr) (hR : 0 < expReward M a) (lam) : 0 < expTransfer M lam a` | `k = 0` | easy |
| `strictMono_expTransfer (hr) (hR : 0 < expReward M a) : StrictMono fun l => expTransfer M l a`; `monotone_expTransfer (hr)` | `strictMono_of_deriv_pos` / `monotone_of_deriv_nonneg` | easy |
| `convexOn_expTransfer (hr) (a) : ConvexOn ℝ univ fun l => expTransfer M l a` | `MonotoneOn.convexOn_of_deriv` (derivative `transferDeriv 1` is monotone because its derivative `transferDeriv 2 ≥ 0`) | easy |
| `hasSum_expTransfer (lam a) : HasSum (fun k : ℕ => moment M (k+1) a / (k+1)! * lam^k) (expTransfer M lam a)` | `hasSum_sum` + `HasSum.mul_left` on `hasSum_curvedTransform`, then `Finset.sum_mul`/`sum_div` | easy (core ✓) |
| **layer cake** `payment_integral_eq_setIntegral_survival (hr : ∀ j, 0 ≤ M.reward j) {h : ℝ → ℝ} (hh : Continuous h) (a) : M.payment (fun j => ∫ s in (0:ℝ)..M.reward j, h s) a = ∫ s in Set.Ioi (0:ℝ), h s * survival M a s` | `survival` as `∑ j, w_j * (Iio x_j).indicator 1` (`Finset.sum_filter`); `MeasureTheory.integral_finsetSum`; `integral_const_mul`; `setIntegral_indicator measurableSet_Iio`; `Set.Ioi_inter_Iio`; `integral_Ioc_eq_integral_Ioo`; `intervalIntegral.integral_of_le` | ✓ |
| `integrableOn_mul_survival (hh : Continuous h) (a) : IntegrableOn (fun s => h s * survival M a s) (Set.Ioi 0)` | the integrability half of the layer-cake proof (`MeasureTheory.integrable_finsetSum`, `integrable_indicator_iff`, `Continuous.integrableOn_Icc`, `mono_set`) | easy (✓ inside) |
| **Cauchy–Schwarz** `sq_le_mul_of_quadratic_nonneg {a b c : ℝ} (h : ∀ t, 0 ≤ a*(t*t) + 2*b*t + c) : b^2 ≤ a*c` | `discrim_le_zero`, then `nlinarith` | ✓ (inside the next) |
| `transferDeriv_sq_le (hr) (lam a) : transferDeriv M 1 lam a ^ 2 ≤ transferDeriv M 0 lam a * transferDeriv M 2 lam a` | quadratic = `∑ w_j ∫_0^{x_j} (s+t)² e^{λs} ≥ 0` | ✓ (as `sq_deriv_le_mul`) |
| **generic log-convexity** `convexOn_log_of_sq_deriv_le {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hpos : ∀ x, 0 < f x) (hcs : ∀ x, f' x ^ 2 ≤ f x * f'' x) : ConvexOn ℝ univ (fun x => Real.log (f x)) ∧ Monotone (fun x => f' x / f x)` | `HasDerivAt.div` gives `(f'/f)' = (f'' f − f'²)/f² ≥ 0`, so `monotone_of_deriv_nonneg`; `HasDerivAt.log` gives `(log f)' = f'/f`, so `MonotoneOn.convexOn_of_deriv convex_univ` | medium |
| `hasDerivAt_mgfDeriv (k lam a) : HasDerivAt (fun l => M.payment (fun j => M.reward j ^ k * exp (l * M.reward j)) a) (M.payment (fun j => M.reward j ^ (k+1) * exp (lam * M.reward j)) a) lam` (`k = 0` is `mgf`) | `HasDerivAt.fun_sum` | easy |
| `convexOn_log_mgf (a) : ConvexOn ℝ univ fun l => Real.log (mgf M l a)` | generic lemma; the quadratic is `∑ w_j (x_j + t)² e^{λx_j} ≥ 0` | easy given the generic lemma |
| `exp_mul_expReward_le_mgf (lam a) : exp (lam * expReward M a) ≤ mgf M lam a` (Jensen) | `convexOn_exp.map_sum_le` with weights `w_j` | easy |

### D. Support extremes (`x̄_a, p̄_a, x̲_a, p̲_a`): RemCertaintyEquiv and PropExtreme

| Lemma | Proof |
|---|---|
| `support_nonempty (a) : {j \| 0 < (M.law a).weights j}.Nonempty` | `total_of_fintype` (as in `mgf_pos`) |
| `exists_topReward (a) : ∃ j, 0 < w_j ∧ M.reward j = topReward M a`; same for `bottomReward` | `Set.Nonempty.csSup_mem` (image of a finite nonempty set; `Set.toFinite`) |
| `reward_le_topReward {a j} (hj : (M.law a).weights j ≠ 0) : M.reward j ≤ topReward M a`; `bottomReward_le_reward` | `le_csSup (Set.Finite.bddAbove _)`, using `w ≥ 0` |
| `topProb_pos (a) : 0 < topProb M a`; `bottomProb_pos`; `topProb_le_one`; `bottomProb_le_one` | `Finset.single_le_sum` at the `j` from `exists_topReward` |
| `topProb_mul_exp_le_mgf (lam a) : topProb M a * exp (lam * topReward M a) ≤ mgf M lam a`; same for bottom | split `∑ j` by `Finset.sum_filter`; the dropped terms are `≥ 0` |
| `mgf_le_exp_topReward {lam} (hl : 0 ≤ lam) (a) : mgf M lam a ≤ exp (lam * topReward M a)`; `mgf_le_exp_bottomReward (hl : lam ≤ 0)` | termwise (zero-weight terms vanish) + `∑ w = 1` |
| `tendsto_mgf_mul_exp_topReward (a) : Tendsto (fun l => mgf M l a * exp (-(l * topReward M a))) atTop (𝓝 (topProb M a))` | `= ∑_j w_j e^{λ(x_j − x̄)}`; `tendsto_finsetSum`; each term is `w_j` (if `x_j = x̄`), `0` (if `w_j = 0`), or `→ 0` (`x_j < x̄`, `Real.tendsto_exp_atBot` ∘ `tendsto_id.atTop_mul_const`); then `Finset.sum_filter` |
| `tendsto_mgf_mul_exp_bottomReward (a) : Tendsto (fun l => mgf M l a * exp (-(l * bottomReward M a))) atBot (𝓝 (bottomProb M a))` | symmetric |

### E. Rescalings of the expected transfer: PropNoise and PropBreaks(e)

| Lemma | Proof |
|---|---|
| `bestResponse_curvedWage_iff_of_expTransfer_eq {O'} [Fintype O'] {M' : Model A O'} {lam m d : ℝ} (hm : 0 < m) (hc : ∀ b, M'.cost b = M.cost b) (h : ∀ b, expTransfer M' lam b = m * expTransfer M lam b + d) (α : ℝ) (a : A) : M'.BestResponse (curvedWage M' (α / m) lam) a ↔ M.BestResponse (curvedWage M α lam) a` | `Model.BestResponse`, `agentUtility_curvedWage`, `(α/m)(mΦ+d) = αΦ + αd/m`, the constant cancels in each inequality |
| `mem_curvatureSet_iff_of_expTransfer_eq` (same hypotheses) : `lam ∈ curvatureSet M' a ↔ lam ∈ curvatureSet M a` | `α ↦ α/m` is a bijection of `[0, ∞)` |

PropBreaks(e) (another writer) applies it with `M' = shiftedModel M s`, `m = e^{λs}`,
`d = φ_λ(s)` (`curvedTransform_add`), and `α e^{−λs} = α / e^{λs}` (`Real.exp_neg`).

---

## Claims

### `prop_phi_a`: integral form

```lean
def prop_phi_a : Prop :=
  ∀ lam y : ℝ, 0 ≤ y → curvedTransform lam y = ∫ s in (0 : ℝ)..y, Real.exp (lam * s)
```
For every `λ` and every `y ≥ 0`, `φ_λ(y) = ∫_0^y e^{λs} ds`. **True.**
Proof: `fun lam y _ => curvedTransform_eq_integral lam y` ✓. The underlying lemma holds for every
`y`: FTC with antiderivative `φ_λ` itself, and `φ_λ(0) = 0`.
Difficulty: trivial once the API exists.

### `prop_phi_b`: normalisation and monotonicity

```lean
def prop_phi_b : Prop :=
  ∀ lam : ℝ, curvedTransform lam 0 = 0 ∧ HasDerivAt (curvedTransform lam) 1 0 ∧
    ∀ y : ℝ, 0 ≤ y →
      HasDerivAt (curvedTransform lam) (Real.exp (lam * y)) y ∧ 0 < Real.exp (lam * y)
```
**True.** The conjuncts are `curvedTransform_zero_right`, `hasDerivAt_curvedTransform lam 0`
rewritten with `mul_zero, Real.exp_zero`, then `hasDerivAt_curvedTransform lam y` and
`Real.exp_pos _`. Easy.

### `prop_phi_b_contract`: consequences for contracts

```lean
def prop_phi_b_contract : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α lam : ℝ, 0 ≤ α →
      Model.LimitedLiability (curvedWage M α lam) ∧
      (∀ j, M.reward j = 0 → curvedWage M α lam j = 0) ∧
      (0 < α → ∀ j j', M.reward j < M.reward j' → curvedWage M α lam j < curvedWage M α lam j')
```
**True.**
1. `limitedLiability_curvedWage M lam hα hM.1` (DT ✓).
2. `curvedWage`, then rewrite `x_j = 0`, then `curvedTransform_zero_right`, `mul_zero`.
3. `mul_lt_mul_of_pos_left (strictMono_curvedTransform lam h) hα`.

Easy. The only part of `IsSetting` used is nonnegative rewards.

### `prop_phi_c`: curvature, convexity, ODE

```lean
def prop_phi_c : Prop :=
  ∀ lam : ℝ,
    (∀ y : ℝ, 0 ≤ y → HasDerivAt (deriv (curvedTransform lam)) (lam * Real.exp (lam * y)) y) ∧
    (ConvexOn ℝ (Set.Ici 0) (curvedTransform lam) ↔ 0 ≤ lam) ∧
    (ConcaveOn ℝ (Set.Ici 0) (curvedTransform lam) ↔ lam ≤ 0) ∧
    (∀ y : ℝ, 0 ≤ y →
      deriv (deriv (curvedTransform lam)) y / deriv (curvedTransform lam) y = lam) ∧
    ∀ t : ℝ → ℝ,
      (Differentiable ℝ t ∧ Differentiable ℝ (deriv t) ∧
          (∀ y, deriv (deriv t) y = lam * deriv t y) ∧ t 0 = 0) ↔
        ∃ α : ℝ, t = fun y => α * curvedTransform lam y
```
**True.** The `α ∈ ℝ` reading of the ODE is deliberate (B_round1, E_round1 S5).

1. Rewrite `deriv_curvedTransform`. Then `((hasDerivAt_id' y).const_mul lam).exp` has derivative
   `exp (lam*y) * (lam*1)`; `ring`.
2. (⇐) `0 ≤ λ`: `(convexOn_curvedTransform h).subset (Set.subset_univ _) (convex_Ici 0)`.
   (⇒) by contradiction: `λ < 0` gives `strictConcaveOn_curvedTransform`. Take the points `0, 2`
   and weights `1/2, 1/2`. Strict concavity gives `φ(1) > (φ(0)+φ(2))/2` and convexity gives `≤`.
   Both points lie in `Ici 0`.
3. Symmetric, using `concaveOn_curvedTransform` and `strictConvexOn_curvedTransform` for `λ > 0`.
   At `λ = 0` both sides hold, since `φ_0 = id` is linear and the monotone-derivative lemma covers
   it.
4. By 1, `deriv (deriv φ) y = lam * exp(lam*y)`. `deriv φ y = exp(lam*y) ≠ 0`, so the quotient is
   `lam` (`mul_div_cancel_right₀`, `Real.exp_ne_zero`).
5. ODE.
   - (⇐) `t = α φ_λ`: `Differentiable` from `hasDerivAt_curvedTransform`, and
     `deriv t = fun y => α * exp(lam*y)` (`deriv_const_mul`). That is differentiable, with
     derivative `α λ e^{λy} = λ · deriv t y`. Finally `t 0 = α · 0 = 0`.
   - (⇒) Let `u = deriv t`, with `u' = λu`. Put `v y = u y * exp (-(lam*y))`. It has
     `deriv v = u' e^{−λy} − λ u e^{−λy} = 0`, so `is_const_of_deriv_eq_zero` makes `v`
     constant, and `u y = u 0 · e^{λy}`. Set `α := deriv t 0`. Then `w := t − α φ_λ` is
     differentiable with `deriv w = u − α e^{λ·} = 0`, so `w` is constant
     (`is_const_of_deriv_eq_zero`) and equal to `w 0 = 0`. Conclude `t = α φ_λ` (`funext`).

Difficulty: medium, mostly because of the ODE uniqueness. Risk: `deriv` of a non-differentiable
function is junk `0`, but every function here is differentiable, so the risk is only bookkeeping.

### `prop_phi_d`: monotone and convex in `λ`

```lean
def prop_phi_d : Prop :=
  ∀ y : ℝ, 0 < y →
    (∀ (k : ℕ) (lam : ℝ),
      iteratedDeriv k (fun l => curvedTransform l y) lam =
          ∫ s in (0 : ℝ)..y, s ^ k * Real.exp (lam * s) ∧
        0 < iteratedDeriv k (fun l => curvedTransform l y) lam) ∧
    StrictMono (fun l => curvedTransform l y) ∧
    ConvexOn ℝ Set.univ (fun l => curvedTransform l y) ∧
    Tendsto (fun l => curvedTransform l y) atBot (𝓝 0) ∧
    Tendsto (fun l => curvedTransform l y) atTop atTop
```
**True.**
1. `congrFun (iteratedDeriv_curvedTransform_lam k y) lam` ✓. For positivity, use
   `intervalIntegral.intervalIntegral_pos_of_pos_on` (continuous integrand,
   `0 < s^k e^{λs}` on `Ioo 0 y`, `0 < y`).
2. `strictMono_curvedTransform_lam hy` ✓.
3. Use `MonotoneOn.convexOn_of_deriv convex_univ`, because the derivative
   `λ ↦ ∫_0^y s e^{λs}` is monotone: its own derivative `∫ s² e^{λs} > 0` gives
   `strictMono_of_deriv_pos`. Alternatively `convexOn_univ_of_deriv2_nonneg` with
   `iteratedDeriv_eq_iterate`.
4. `atBot`. For `l < 0`, `φ_l(y) = (exp(l*y) − 1) * l⁻¹`; `Tendsto.congr'` on
   `eventually_lt_atBot 0`. `Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hy)` gives
   `exp(l*y) → 0`; with `tendsto_inv_atBot_zero` the limit is `(0 − 1)·0 = 0`. Alternatively
   squeeze `0 < φ_l(y) < 1/|l|` (`curvedTransform_lt_inv_abs`).
5. `atTop`. For `l > 0`, `φ_l(y) ≥ y + l y²/2`, from `Real.quadratic_le_exp_of_nonneg` applied
   to `x = l y` and divided by `l`. Then `tendsto_atTop_mono'` against
   `tendsto_id.atTop_mul_const` (plus a constant).

Difficulty: easy given the API (the hard part, the parametric derivative, is ✓).

### `prop_phi_e`: cap

```lean
def prop_phi_e : Prop :=
  ∀ lam y : ℝ, lam < 0 → 0 ≤ y →
    curvedTransform lam y < 1 / |lam| ∧ ∀ α : ℝ, 0 ≤ α → α * curvedTransform lam y ≤ α / |lam|
```
**True.** `|λ| = −λ`, so `φ = (1 − e^{λy})/|λ| < 1/|λ|` (`div_lt_div_of_pos_right`,
`Real.exp_pos`). The second part is `mul_le_mul_of_nonneg_left` of the first, `.le`, rewritten
with `mul_one_div`. The hypothesis `y ≥ 0` is not needed. Easy.

### `prop_phi_f`: translation

```lean
def prop_phi_f : Prop :=
  ∀ lam y s : ℝ, 0 ≤ y →
    curvedTransform lam (y + s) = curvedTransform lam s + Real.exp (lam * s) * curvedTransform lam y
```
**True.** `fun lam y s _ => curvedTransform_add lam y s` ✓. It holds for all `y`. Easy.

### `prop_phi_g`: scaling

```lean
def prop_phi_g : Prop :=
  ∀ lam y k : ℝ, 0 ≤ y → 0 < k → curvedTransform lam (k * y) = k * curvedTransform (k * lam) y
```
**True.** `curvedTransform_mul lam y hk.ne'` ✓. It holds for every `y` and every `k ≠ 0`. Easy.

### `prop_phi_h`: total positivity of the ratio

```lean
def prop_phi_h : Prop :=
  ∀ y y' : ℝ, 0 < y → y < y' →
    StrictAnti (fun l => curvedTransform l y / curvedTransform l y') ∧
    Tendsto (fun l => curvedTransform l y / curvedTransform l y') atBot (𝓝 1) ∧
    curvedTransform 0 y / curvedTransform 0 y' = y / y' ∧
    Tendsto (fun l => curvedTransform l y / curvedTransform l y') atTop (𝓝 0)
```
**True.** Let `r(l) = φ_l(y)/φ_l(y')`, `E(s) = e^{ls}`, `D(z) = ∫_0^z s E(s) ds`, `P(z) = ∫_0^z E`.

1. **StrictAnti** (main route, reusing the API). Prove `strictAnti_of_deriv_neg`
   (needs no differentiability hypothesis). By `HasDerivAt.div` with
   `hasDerivAt_curvedTransform_lam`, `r'(l) = (D(y)P(y') − P(y)D(y'))/P(y')²`. Key inequality:
   `D(y) P(y') < P(y) D(y')`.
   - (i) `D(y) < y P(y)`: `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`
     with `s E ≤ y E` on `(0, y]` and strict at `c = 0`.
   - (ii) `integral_add_adjacent_intervals` gives `P(y') = P(y) + I₀` and `D(y') = D(y) + I₁`,
     with `I₀ = ∫_y^{y'} E > 0` and `I₁ = ∫_y^{y'} s E ≥ y I₀` (`intervalIntegral.integral_mono_on`).
   - (iii) `D(y) I₀ < y P(y) I₀ ≤ P(y) I₁`, then add `D(y)P(y)` to both sides.

   Alternative route without derivatives: for `l ≠ 0`, `r(l) = S(e^{l y'})` with `q = y/y' ∈ (0,1)`
   and `S(v) = (v^q − 1)/(v − 1)`, the secant slope of the strictly concave `v ↦ v^q`
   (`Real.strictConcaveOn_rpow`) at `1`. Use `StrictConcaveOn.slope_anti_adjacent`, and Bernoulli
   (`rpow_one_add_lt_one_add_mul_self`) for the comparison with `r(0) = q`. `e^{ly} = (e^{ly'})^q`
   is `Real.rpow_def_of_pos`. More case analysis, so it is not recommended.
2. `atBot`: for `l < 0`, `r(l) = (1 − e^{ly})/(1 − e^{ly'})`, by `curvedTransform_of_ne` and
   `div_div_div_cancel_right₀`. `Tendsto.div` with limits `1` and `1 ≠ 0`.
3. `λ = 0`: `curvedTransform_zero_left`, `rfl`.
4. `atTop`: for `l > 0`, `r(l) = (e^{−l(y'−y)} − e^{−ly'})/(1 − e^{−ly'})` (multiply numerator and
   denominator by `e^{−ly'}`). The limit is `(0 − 0)/(1 − 0) = 0`.

Difficulty: medium (the integral inequality; about 60 lines).

## Dependencies

- Other Stage C claims: none. This file is the base. Downstream: `prop_phi_h` and its lemmas are
  used by `prop_small_m_b/c` (PropSmallM). `prop_phi_c` (4) is used by `rem_readings_cara`. The
  API (not the verdicts) is used by every other §1–3 file.
- Stage B / Prelims: none.
- DefinitionTests: `curvedTransform_*`, `limitedLiability_curvedWage` (to be moved).
- atlas: none.

## Difficulty summary

`a` trivial, `b` easy, `b_contract` easy, `c` medium, `d` easy (API ✓), `e` easy, `f` trivial ✓,
`g` trivial ✓, `h` medium.

---

## Appendix: the compiled scratch file (sorry-free, Mathlib v4.36)

These are the shared φ/Φ API lemmas, compiled with no errors and no warnings in about 2 s of
elaboration. Namespace `CurvedContracts.ScratchA`; rename it to `CurvedContracts` in `Prelims`.

```lean
import CurvedContracts.Definition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.QuadraticDiscriminant

open Filter Topology

namespace CurvedContracts.ScratchA

theorem curvedTransform_zero_left (y : ℝ) : curvedTransform 0 y = y := by
  simp [curvedTransform]

theorem curvedTransform_of_ne {lam : ℝ} (h : lam ≠ 0) (y : ℝ) :
    curvedTransform lam y = (Real.exp (lam * y) - 1) / lam := by
  simp [curvedTransform, h]

theorem curvedTransform_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

theorem hasDerivAt_curvedTransform (lam y : ℝ) :
    HasDerivAt (curvedTransform lam) (Real.exp (lam * y)) y := by
  rcases eq_or_ne lam 0 with rfl | h
  · have : curvedTransform 0 = id := funext curvedTransform_zero_left
    simpa [this] using hasDerivAt_id y
  · have hf : curvedTransform lam = fun y => (Real.exp (lam * y) - 1) / lam :=
      funext (curvedTransform_of_ne h)
    rw [hf]
    have := (((hasDerivAt_id' y).const_mul lam).exp.sub_const 1).div_const lam
    convert this using 1
    field_simp

theorem deriv_curvedTransform (lam : ℝ) :
    deriv (curvedTransform lam) = fun y => Real.exp (lam * y) :=
  funext fun y => (hasDerivAt_curvedTransform lam y).deriv

theorem continuous_curvedTransform (lam : ℝ) : Continuous (curvedTransform lam) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_curvedTransform lam y).continuousAt

theorem curvedTransform_eq_integral (lam y : ℝ) :
    curvedTransform lam y = ∫ s in (0 : ℝ)..y, Real.exp (lam * s) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_curvedTransform lam s)
      ((by fun_prop : Continuous fun s => Real.exp (lam * s)).intervalIntegrable _ _),
    curvedTransform_zero_right, sub_zero]

theorem curvedTransform_add (lam y s : ℝ) :
    curvedTransform lam (y + s) =
      curvedTransform lam s + Real.exp (lam * s) * curvedTransform lam y := by
  rcases eq_or_ne lam 0 with rfl | h
  · simp [curvedTransform_zero_left, add_comm]
  · simp only [curvedTransform_of_ne h, mul_add, Real.exp_add]
    field_simp
    ring

theorem curvedTransform_mul (lam y : ℝ) {k : ℝ} (hk : k ≠ 0) :
    curvedTransform lam (k * y) = k * curvedTransform (k * lam) y := by
  rcases eq_or_ne lam 0 with rfl | h
  · simp [curvedTransform_zero_left]
  · rw [curvedTransform_of_ne h, curvedTransform_of_ne (mul_ne_zero hk h)]
    field_simp

theorem curvedTransform_eq_mul_one (lam y : ℝ) :
    curvedTransform lam y = y * curvedTransform (lam * y) 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [curvedTransform_zero_right]
  · have := curvedTransform_mul lam 1 hy
    rw [mul_one] at this
    rw [this, mul_comm y lam]

theorem strictMono_curvedTransform_one : StrictMono fun u => curvedTransform u 1 := by
  have key : ∀ u : ℝ, u ≠ 0 → curvedTransform u 1 = (Real.exp u - Real.exp 0) / (u - 0) := by
    intro u hu; rw [curvedTransform_of_ne hu, mul_one, Real.exp_zero, sub_zero]
  have lt1 : ∀ u : ℝ, u < 0 → curvedTransform u 1 < 1 := by
    intro u hu
    rw [curvedTransform_of_ne hu.ne, mul_one, div_lt_one_of_neg hu]
    linarith [Real.add_one_lt_exp hu.ne]
  have gt1 : ∀ u : ℝ, 0 < u → 1 < curvedTransform u 1 := by
    intro u hu
    rw [curvedTransform_of_ne hu.ne', mul_one, one_lt_div hu]
    linarith [Real.add_one_lt_exp hu.ne']
  intro u v huv
  simp only
  rcases lt_trichotomy u 0 with hu | rfl | hu <;> rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [key u hu.ne, key v hv.ne]
    exact strictConvexOn_exp.secant_strict_mono (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) hu.ne hv.ne huv
  · simpa [curvedTransform_zero_left] using lt1 u hu
  · exact (lt1 u hu).trans (gt1 v hv)
  · exact absurd huv (by linarith)
  · exact absurd huv (lt_irrefl _)
  · simpa [curvedTransform_zero_left] using gt1 v hv
  · exact absurd huv (by linarith)
  · exact absurd huv (by linarith)
  · rw [key u hu.ne', key v hv.ne']
    exact strictConvexOn_exp.secant_strict_mono (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) hu.ne' hv.ne' huv

theorem strictMono_curvedTransform_lam {y : ℝ} (hy : 0 < y) :
    StrictMono fun l => curvedTransform l y := by
  intro l l' hll'
  simp only [curvedTransform_eq_mul_one _ y]
  exact mul_lt_mul_of_pos_left
    (strictMono_curvedTransform_one (mul_lt_mul_of_pos_right hll' hy)) hy

theorem hasDerivAt_integral_pow_mul_exp (k : ℕ) (y lam : ℝ) :
    HasDerivAt (fun l => ∫ s in (0 : ℝ)..y, s ^ k * Real.exp (l * s))
      (∫ s in (0 : ℝ)..y, s ^ (k + 1) * Real.exp (lam * s)) lam := by
  have hF : ∀ l s : ℝ, HasDerivAt (fun l => s ^ k * Real.exp (l * s))
      (s ^ (k + 1) * Real.exp (l * s)) l := by
    intro l s
    have := ((hasDerivAt_id' l).mul_const s).exp.const_mul (s ^ k)
    convert this using 1
    ring
  set B : ℝ := |y| ^ (k + 1) * Real.exp ((|lam| + 1) * |y|)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => B) (Metric.ball_mem_nhds lam one_pos)
    (Eventually.of_forall fun l => (by fun_prop : Continuous fun s : ℝ =>
      s ^ k * Real.exp (l * s)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun s : ℝ => s ^ k * Real.exp (lam * s)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ =>
      s ^ (k + 1) * Real.exp (lam * s)).aestronglyMeasurable)
    ?_ intervalIntegrable_const (Eventually.of_forall fun s _ l _ => hF l s)).2
  refine Eventually.of_forall fun s hs l hl => ?_
  have hs' : |s| ≤ |y| := by
    rcases Set.uIoc_subset_uIcc hs |> Set.mem_uIcc.1 with h | h <;>
      [exact abs_le_abs_of_nonneg h.1 h.2 |>.trans le_rfl; skip]
    · exact abs_le_abs_of_nonpos h.2 h.1
  have hl' : |l| ≤ |lam| + 1 := by
    have := Metric.mem_ball.1 hl
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub l lam]
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have hls : l * s ≤ (|lam| + 1) * |y| :=
    calc l * s ≤ |l * s| := le_abs_self _
      _ = |l| * |s| := abs_mul _ _
      _ ≤ (|lam| + 1) * |y| := by gcongr
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs' _) (Real.exp_le_exp.2 hls)
    (Real.exp_pos _).le (by positivity)

theorem iteratedDeriv_curvedTransform_lam (k : ℕ) (y : ℝ) :
    iteratedDeriv k (fun l => curvedTransform l y) =
      fun lam => ∫ s in (0 : ℝ)..y, s ^ k * Real.exp (lam * s) := by
  induction k with
  | zero => funext lam; simp [curvedTransform_eq_integral]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun lam => (hasDerivAt_integral_pow_mul_exp k y lam).deriv

theorem hasDerivAt_curvedTransform_lam (y lam : ℝ) :
    HasDerivAt (fun l => curvedTransform l y)
      (∫ s in (0 : ℝ)..y, s * Real.exp (lam * s)) lam := by
  have := hasDerivAt_integral_pow_mul_exp 0 y lam
  simp only [pow_zero, one_mul, zero_add, pow_one] at this
  simpa [← curvedTransform_eq_integral] using this

theorem hasDerivAt_curvedTransform_lam_zero (y : ℝ) :
    HasDerivAt (fun l => curvedTransform l y) (y ^ 2 / 2) 0 := by
  simpa [integral_id] using hasDerivAt_curvedTransform_lam y 0

theorem hasSum_curvedTransform (lam y : ℝ) :
    HasSum (fun k : ℕ => y ^ (k + 1) / (k + 1).factorial * lam ^ k)
      (curvedTransform lam y) := by
  rcases eq_or_ne lam 0 with rfl | h
  · rw [curvedTransform_zero_left]
    convert hasSum_ite_eq 0 y using 1
    funext k; rcases k with _ | k <;> simp
  · have hexp : HasSum (fun n : ℕ => (lam * y) ^ n / n.factorial) (Real.exp (lam * y)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    have h1 := ((hasSum_nat_add_iff' 1).2 hexp).div_const lam
    rw [curvedTransform_of_ne h]
    convert h1 using 1
    · funext k
      field_simp
      ring
    · simp

section Transfer
open Domains.Economics.HiddenAction MathlibExt.Economics.ExpectedUtility LinearContractTheory
variable {A O : Type*} [Fintype O] (M : Model A O)

theorem hasDerivAt_payment_integral (k : ℕ) (lam : ℝ) (a : A) :
    HasDerivAt
      (fun l => M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, s ^ k * Real.exp (l * s)) a)
      (M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, s ^ (k + 1) * Real.exp (lam * s)) a)
      lam := by
  simp only [Model.payment, expectedUtility]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_integral_pow_mul_exp k _ lam).const_mul _

theorem iteratedDeriv_expTransfer (k : ℕ) (a : A) :
    iteratedDeriv k (fun l => expTransfer M l a) = fun lam =>
      M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, s ^ k * Real.exp (lam * s)) a := by
  induction k with
  | zero => funext lam; simp [expTransfer, curvedTransform_eq_integral]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun lam => (hasDerivAt_payment_integral M k lam a).deriv

theorem hasDerivAt_expTransfer_zero (a : A) :
    HasDerivAt (fun l => expTransfer M l a) (moment M 2 a / 2) 0 := by
  have h := (hasDerivAt_payment_integral M 0 0 a)
  simp only [pow_zero, one_mul, zero_add, pow_one, zero_mul, Real.exp_zero, mul_one,
    integral_id] at h
  have he : (fun l => M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, Real.exp (l * s)) a) =
      fun l => expTransfer M l a := by
    funext l; simp [expTransfer, curvedTransform_eq_integral]
  rw [he] at h
  convert h using 1
  simp only [moment, Model.payment, expectedUtility, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem payment_integral_eq_setIntegral_survival (hr : ∀ j, 0 ≤ M.reward j) {h : ℝ → ℝ}
    (hh : Continuous h) (a : A) :
    M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, h s) a =
      ∫ s in Set.Ioi (0 : ℝ), h s * survival M a s := by
  have hS : ∀ s, h s * survival M a s =
      ∑ j, (M.law a).weights j * (Set.Iio (M.reward j)).indicator h s := by
    intro s
    rw [survival, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : s < M.reward j <;> simp [Set.indicator, hs, mul_comm]
  simp_rw [hS]
  rw [MeasureTheory.integral_finsetSum]
  · simp only [Model.payment, expectedUtility]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      Set.Ioi_inter_Iio, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hr j)]
  · intro j _
    refine MeasureTheory.Integrable.const_mul ?_ _
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Iio, MeasureTheory.IntegrableOn,
      MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
    exact (hh.integrableOn_Icc (a := 0) (b := M.reward j)).mono_set
      (fun s hs => ⟨le_of_lt hs.2, le_of_lt hs.1⟩)

theorem sq_deriv_le_mul (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) (a : A) :
    (M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, s ^ 1 * Real.exp (lam * s)) a) ^ 2 ≤
      M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, s ^ 0 * Real.exp (lam * s)) a *
        M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, s ^ 2 * Real.exp (lam * s)) a := by
  set P := fun k : ℕ => M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j,
    s ^ k * Real.exp (lam * s)) a
  have hq : ∀ t : ℝ, 0 ≤ P 0 * (t * t) + 2 * P 1 * t + P 2 := by
    intro t
    have hj : ∀ j, 0 ≤ (t * t) * (∫ s in (0 : ℝ)..M.reward j, s ^ 0 * Real.exp (lam * s)) +
        (2 * t) * (∫ s in (0 : ℝ)..M.reward j, s ^ 1 * Real.exp (lam * s)) +
        ∫ s in (0 : ℝ)..M.reward j, s ^ 2 * Real.exp (lam * s) := by
      intro j
      have hi : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ => s ^ k * Real.exp (lam * s))
          MeasureTheory.volume 0 (M.reward j) := fun k =>
        (by fun_prop : Continuous fun s : ℝ => s ^ k * Real.exp (lam * s)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hi 0).const_mul _) ((hi 1).const_mul _),
        ← intervalIntegral.integral_add (((hi 0).const_mul _).add ((hi 1).const_mul _)) (hi 2)]
      refine intervalIntegral.integral_nonneg (hr j) fun s _ => ?_
      have : (t * t) * (s ^ 0 * Real.exp (lam * s)) + (2 * t) * (s ^ 1 * Real.exp (lam * s)) +
          s ^ 2 * Real.exp (lam * s) = (s + t) ^ 2 * Real.exp (lam * s) := by ring
      rw [this]; positivity
    have : P 0 * (t * t) + 2 * P 1 * t + P 2 = ∑ j, (M.law a).weights j *
        ((t * t) * (∫ s in (0 : ℝ)..M.reward j, s ^ 0 * Real.exp (lam * s)) +
        (2 * t) * (∫ s in (0 : ℝ)..M.reward j, s ^ 1 * Real.exp (lam * s)) +
        ∫ s in (0 : ℝ)..M.reward j, s ^ 2 * Real.exp (lam * s)) := by
      simp only [P, Model.payment, expectedUtility]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact Finset.sum_nonneg fun j _ => mul_nonneg ((M.law a).nonneg j) (hj j)
  have := discrim_le_zero hq
  simp only [discrim] at this
  change P 1 ^ 2 ≤ P 0 * P 2
  nlinarith

end Transfer
end CurvedContracts.ScratchA
```
