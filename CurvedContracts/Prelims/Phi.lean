/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The transformation `φ_λ` (shared API)

`φ_λ(y) = curvedTransform lam y = (e^{λy} − 1)/λ`, `φ_0(y) = y` (main.tex §1, Definition 1).

* **`φ_λ` itself** (`blueprint/curved/PropPhi.md` §A): the two branches, `φ_λ' = e^{λ·}`, the
  integral form `φ_λ(y) = ∫_0^y e^{λs} ds` for every `λ` and `y`, translation, scaling,
  `φ_λ(y) = y φ_{λy}(1)`, strict monotonicity and positivity, the cap `φ_λ < 1/|λ|` for `λ < 0`,
  convexity and concavity in `y`, the exponential-sum identities (`φ_λ(n y)`).
* **`φ_λ(y)` as a function of `λ`** (§B and `Sec4Reduction.md` P1–P14): strict monotonicity,
  the `λ`-derivatives `∫_0^y s^k e^{λs} ds` (all orders, including at `λ = 0`), analyticity
  (`dslope`), the power series, convexity (jointly with `e^u`), the limits at `±∞`, the strictly
  decreasing ratio `φ_λ(y)/φ_λ(y')` with its limits, and a second-order Taylor bound at `λ = 0`.
* **Parts of main.tex Prop 2** proved as lemmas (the verdicts live in `Results/PropPhi.lean`).

Proofs are ported from the blueprint scratch files (`bpA/PhiAPI.lean`, `bpB/Analytic.lean`,
`bpC/Prelims.lean`, `bpE/Scratch1.lean`) and `DefinitionTests.lean`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace CurvedContracts

/-! ## `φ_λ` itself -/

/-- `φ_0 = id`. -/
theorem curvedTransform_zero_left (y : ℝ) : curvedTransform 0 y = y := by
  simp [curvedTransform]

/-- `φ_λ(y) = (e^{λy} − 1)/λ` for `λ ≠ 0`. -/
theorem curvedTransform_of_ne {lam : ℝ} (h : lam ≠ 0) (y : ℝ) :
    curvedTransform lam y = (Real.exp (lam * y) - 1) / lam := by
  simp [curvedTransform, h]

/-- `φ_λ(0) = 0`. -/
theorem curvedTransform_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

/-- `φ_λ'(y) = e^{λy}` for every `λ` and `y`. -/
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

/-- `deriv φ_λ = e^{λ·}`. -/
theorem deriv_curvedTransform (lam : ℝ) :
    deriv (curvedTransform lam) = fun y => Real.exp (lam * y) :=
  funext fun y => (hasDerivAt_curvedTransform lam y).deriv

/-- `φ_λ` is differentiable. -/
theorem differentiable_curvedTransform (lam : ℝ) : Differentiable ℝ (curvedTransform lam) :=
  fun y => (hasDerivAt_curvedTransform lam y).differentiableAt

/-- `φ_λ` is continuous (in `y`). -/
theorem continuous_curvedTransform (lam : ℝ) : Continuous (curvedTransform lam) :=
  (differentiable_curvedTransform lam).continuous

/-- `φ_λ'' = λ e^{λ·}`, pointwise: `deriv φ_λ` has derivative `λ e^{λy}` at `y`. -/
theorem hasDerivAt_deriv_curvedTransform (lam y : ℝ) :
    HasDerivAt (deriv (curvedTransform lam)) (lam * Real.exp (lam * y)) y := by
  rw [deriv_curvedTransform]
  have := ((hasDerivAt_id' y).const_mul lam).exp
  convert this using 1
  ring

/-- `deriv (deriv φ_λ) = λ e^{λ·}`. -/
theorem deriv_deriv_curvedTransform (lam : ℝ) :
    deriv (deriv (curvedTransform lam)) = fun y => lam * Real.exp (lam * y) :=
  funext fun y => (hasDerivAt_deriv_curvedTransform lam y).deriv

/-- **Integral form** (Prop 2(a), for every `y`): `φ_λ(y) = ∫_0^y e^{λs} ds`. -/
theorem curvedTransform_eq_integral (lam y : ℝ) :
    curvedTransform lam y = ∫ s in (0 : ℝ)..y, Real.exp (lam * s) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_curvedTransform lam s)
      ((by fun_prop : Continuous fun s => Real.exp (lam * s)).intervalIntegrable _ _),
    curvedTransform_zero_right, sub_zero]

/-- **Translation** (Prop 2(f), for every `y`): `φ_λ(y + s) = φ_λ(s) + e^{λs} φ_λ(y)`. -/
theorem curvedTransform_add (lam y s : ℝ) :
    curvedTransform lam (y + s) =
      curvedTransform lam s + Real.exp (lam * s) * curvedTransform lam y := by
  rcases eq_or_ne lam 0 with rfl | h
  · simp [curvedTransform_zero_left, add_comm]
  · simp only [curvedTransform_of_ne h, mul_add, Real.exp_add]
    field_simp
    ring

/-- Translation, other order (bpE's form): `φ_λ(x + y) = φ_λ(x) + e^{λx} φ_λ(y)`. -/
theorem curvedTransform_add' (lam x y : ℝ) :
    curvedTransform lam (x + y) =
      curvedTransform lam x + Real.exp (lam * x) * curvedTransform lam y := by
  rw [add_comm, curvedTransform_add]

/-- **Scaling** (Prop 2(g), for every `y` and `k ≠ 0`): `φ_λ(k y) = k φ_{kλ}(y)`. -/
theorem curvedTransform_mul (lam y : ℝ) {k : ℝ} (hk : k ≠ 0) :
    curvedTransform lam (k * y) = k * curvedTransform (k * lam) y := by
  rcases eq_or_ne lam 0 with rfl | h
  · simp [curvedTransform_zero_left]
  · rw [curvedTransform_of_ne h, curvedTransform_of_ne (mul_ne_zero hk h)]
    field_simp

/-- Scaling, bpE's argument order: `φ_λ(k x) = k φ_{kλ}(x)` for `k ≠ 0`. -/
theorem curvedTransform_mul_left (lam : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    curvedTransform lam (k * x) = k * curvedTransform (k * lam) x :=
  curvedTransform_mul lam x hk

/-- `φ_λ(y) = y φ_{λy}(1)`: everything is a function of `λ y`. -/
theorem curvedTransform_eq_mul_one (lam y : ℝ) :
    curvedTransform lam y = y * curvedTransform (lam * y) 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [curvedTransform_zero_right]
  · have := curvedTransform_mul lam 1 hy
    rw [mul_one] at this
    rw [this, mul_comm y lam]

/-- `φ_λ(y)/y = φ_{λy}(1)` for `y ≠ 0`. -/
theorem curvedTransform_div_self (lam : ℝ) {y : ℝ} (hy : y ≠ 0) :
    curvedTransform lam y / y = curvedTransform (lam * y) 1 := by
  rw [curvedTransform_eq_mul_one lam y, mul_div_cancel_left₀ _ hy]

/-- Reflection: `φ_λ(−y) = −φ_{−λ}(y)`. -/
theorem curvedTransform_neg_right (lam y : ℝ) :
    curvedTransform lam (-y) = -curvedTransform (-lam) y := by
  rcases eq_or_ne lam 0 with rfl | h
  · simp [curvedTransform_zero_left]
  · rw [curvedTransform_of_ne h, curvedTransform_of_ne (neg_ne_zero.2 h)]
    rw [show lam * -y = -lam * y by ring, div_neg, neg_neg]

/-- `φ_λ` is strictly increasing on `ℝ`, for every `λ`. -/
theorem strictMono_curvedTransform (lam : ℝ) : StrictMono (curvedTransform lam) := by
  intro y y' hyy'
  rcases lt_trichotomy lam 0 with h | h | h
  · rw [curvedTransform_of_ne h.ne, curvedTransform_of_ne h.ne, div_lt_div_right_of_neg h]
    have : Real.exp (lam * y') < Real.exp (lam * y) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left hyy' h)
    linarith
  · subst h; simpa [curvedTransform_zero_left] using hyy'
  · rw [curvedTransform_of_ne h.ne', curvedTransform_of_ne h.ne', div_lt_div_iff_of_pos_right h]
    have : Real.exp (lam * y) < Real.exp (lam * y') :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hyy' h)
    linarith

/-- `φ_λ` is strictly increasing (DefinitionTests' name). -/
theorem curvedTransform_strictMono (lam : ℝ) : StrictMono (curvedTransform lam) :=
  strictMono_curvedTransform lam

/-- `φ_λ` is monotone. -/
theorem monotone_curvedTransform (lam : ℝ) : Monotone (curvedTransform lam) :=
  (strictMono_curvedTransform lam).monotone

/-- `φ_λ(y) > 0` for `y > 0`. -/
theorem curvedTransform_pos {lam y : ℝ} (hy : 0 < y) : 0 < curvedTransform lam y := by
  simpa [curvedTransform_zero_right] using strictMono_curvedTransform lam hy

/-- `φ_λ(y) ≥ 0` for `y ≥ 0`. -/
theorem curvedTransform_nonneg {lam y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  simpa [curvedTransform_zero_right] using (strictMono_curvedTransform lam).monotone hy

/-- `φ_λ(y) < 0` for `y < 0`. -/
theorem curvedTransform_neg {lam y : ℝ} (hy : y < 0) : curvedTransform lam y < 0 := by
  simpa [curvedTransform_zero_right] using strictMono_curvedTransform lam hy

/-- `φ_λ(y) = 0 ↔ y = 0`. -/
theorem curvedTransform_eq_zero_iff {lam y : ℝ} : curvedTransform lam y = 0 ↔ y = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy y 0 with hy | hy | hy
    · exact absurd h (curvedTransform_neg hy).ne
    · exact hy
    · exact absurd h (curvedTransform_pos hy).ne'
  · rintro rfl; exact curvedTransform_zero_right lam

/-- `φ_{log b}(n) = (bⁿ − 1)/log b`, for concrete curvatures. -/
theorem curvedTransform_log_natCast {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (n : ℕ) :
    curvedTransform (Real.log b) n = (b ^ n - 1) / Real.log b := by
  rw [curvedTransform_of_ne (Real.log_ne_zero_of_pos_of_ne_one hb hb1), mul_comm,
    Real.exp_nat_mul, Real.exp_log hb]

/-- `φ_{log b}(1), φ_{log b}(2), φ_{log b}(3)` in closed form. -/
theorem phi_log (b : ℝ) (hb : 0 < b) (hb1 : b ≠ 1) :
    curvedTransform (Real.log b) 1 = (b - 1) / Real.log b ∧
      curvedTransform (Real.log b) 2 = (b ^ 2 - 1) / Real.log b ∧
      curvedTransform (Real.log b) 3 = (b ^ 3 - 1) / Real.log b := by
  have h1 := curvedTransform_log_natCast hb hb1 1
  have h2 := curvedTransform_log_natCast hb hb1 2
  have h3 := curvedTransform_log_natCast hb hb1 3
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Cap** (Prop 2(e)): `φ_λ(y) < 1/|λ|` for `λ < 0` (every `y`). -/
theorem curvedTransform_lt_inv_abs {lam : ℝ} (hl : lam < 0) (y : ℝ) :
    curvedTransform lam y < 1 / |lam| := by
  rw [curvedTransform_of_ne hl.ne, abs_of_neg hl, div_lt_iff_of_neg hl]
  have hne := hl.ne
  have h1 : 1 / -lam * lam = -1 := by field_simp
  rw [h1]
  linarith [Real.exp_pos (lam * y)]

/-- The cap in the form `φ_λ(y) ≤ 1/(−λ)` for `λ < 0`. -/
theorem curvedTransform_neg_le {lam : ℝ} (hl : lam < 0) (y : ℝ) :
    curvedTransform lam y ≤ 1 / (-lam) := by
  simpa [abs_of_neg hl] using (curvedTransform_lt_inv_abs hl y).le

/-- `y ≤ φ_λ(y)` for `λ ≥ 0` (every `y`). -/
theorem le_curvedTransform_of_nonneg {lam : ℝ} (hl : 0 ≤ lam) (y : ℝ) :
    y ≤ curvedTransform lam y := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [curvedTransform_zero_left]
  · rw [curvedTransform_of_ne hl.ne', le_div_iff₀ hl]
    linarith [Real.add_one_le_exp (lam * y)]

/-- `φ_λ(y) ≤ y` for `λ ≤ 0` (every `y`). -/
theorem curvedTransform_le_self_of_nonpos {lam : ℝ} (hl : lam ≤ 0) (y : ℝ) :
    curvedTransform lam y ≤ y := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [curvedTransform_zero_left]
  · rw [curvedTransform_of_ne hl.ne, div_le_iff_of_neg hl]
    linarith [Real.add_one_le_exp (lam * y)]

/-- `φ_λ(y) < y` for `λ < 0` and `y ≠ 0`. -/
theorem curvedTransform_lt_self {lam y : ℝ} (hl : lam < 0) (hy : y ≠ 0) :
    curvedTransform lam y < y := by
  rw [curvedTransform_of_ne hl.ne, div_lt_iff_of_neg hl]
  linarith [Real.add_one_lt_exp (mul_ne_zero hl.ne hy)]

/-- `y < φ_λ(y)` for `λ > 0` and `y ≠ 0`. -/
theorem lt_curvedTransform_self {lam y : ℝ} (hl : 0 < lam) (hy : y ≠ 0) :
    y < curvedTransform lam y := by
  rw [curvedTransform_of_ne hl.ne', lt_div_iff₀ hl]
  linarith [Real.add_one_lt_exp (mul_ne_zero hl.ne' hy)]

/-- **P-PHI-LB**: `λ y²/2 ≤ φ_λ(y)` for `λ > 0`, `y ≥ 0`. -/
theorem curvedTransform_ge_sq {lam y : ℝ} (hl : 0 < lam) (hy : 0 ≤ y) :
    lam * y ^ 2 / 2 ≤ curvedTransform lam y := by
  rw [curvedTransform_of_ne hl.ne', le_div_iff₀ hl]
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hl.le hy)
  nlinarith [mul_nonneg hl.le hy]

/-- **P-RATIO**: `φ_λ(a) ≤ e^{−λ(b−a)} φ_λ(b)` for `a ≤ b` (every `λ`). -/
theorem curvedTransform_le_exp_mul {lam a b : ℝ} (hab : a ≤ b) :
    curvedTransform lam a ≤ Real.exp (-(lam * (b - a))) * curvedTransform lam b := by
  have h := curvedTransform_add' lam (b - a) a
  rw [sub_add_cancel] at h
  rw [h, mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have := curvedTransform_nonneg (lam := lam) (sub_nonneg.2 hab)
  have := Real.exp_pos (-(lam * (b - a)))
  nlinarith

/-- `φ_λ` is convex for `λ ≥ 0`. -/
theorem convexOn_curvedTransform {lam : ℝ} (h : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (curvedTransform lam) := by
  refine Monotone.convexOn_univ_of_deriv (differentiable_curvedTransform lam) ?_
  rw [deriv_curvedTransform]
  exact fun y y' hyy' => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hyy' h)

/-- `φ_λ` is concave for `λ ≤ 0`. -/
theorem concaveOn_curvedTransform {lam : ℝ} (h : lam ≤ 0) :
    ConcaveOn ℝ Set.univ (curvedTransform lam) := by
  refine Antitone.concaveOn_univ_of_deriv (differentiable_curvedTransform lam) ?_
  rw [deriv_curvedTransform]
  exact fun y y' hyy' => Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hyy' h)

/-- `φ_λ` is strictly convex for `λ > 0`. -/
theorem strictConvexOn_curvedTransform {lam : ℝ} (h : 0 < lam) :
    StrictConvexOn ℝ Set.univ (curvedTransform lam) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_curvedTransform lam) ?_
  rw [deriv_curvedTransform]
  exact fun y y' hyy' => Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hyy' h)

/-- `φ_λ` is strictly concave for `λ < 0`. -/
theorem strictConcaveOn_curvedTransform {lam : ℝ} (h : lam < 0) :
    StrictConcaveOn ℝ Set.univ (curvedTransform lam) := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv (continuous_curvedTransform lam) ?_
  rw [deriv_curvedTransform]
  exact fun y y' hyy' => Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left hyy' h)

/-! ### Exponential-sum identities -/

/-- `φ_λ(2y) = φ_λ(y)(1 + e^{λy})`. -/
theorem curvedTransform_two_mul (lam y : ℝ) :
    curvedTransform lam (2 * y) = curvedTransform lam y * (1 + Real.exp (lam * y)) := by
  rw [two_mul, curvedTransform_add]
  ring

/-- `φ_λ(3y) = φ_λ(y)(1 + e^{λy} + e^{2λy})`. -/
theorem curvedTransform_three_mul (lam y : ℝ) :
    curvedTransform lam (3 * y) =
      curvedTransform lam y * (1 + Real.exp (lam * y) + Real.exp (lam * y) ^ 2) := by
  rw [show 3 * y = 2 * y + y by ring, curvedTransform_add', curvedTransform_two_mul,
    show lam * (2 * y) = lam * y + lam * y by ring, Real.exp_add]
  ring

/-- `φ_λ(n y) = φ_λ(y) ∑_{i<n} e^{iλy}`. -/
theorem curvedTransform_natCast_mul (lam y : ℝ) (n : ℕ) :
    curvedTransform lam (n * y) =
      curvedTransform lam y * ∑ i ∈ Finset.range n, Real.exp (lam * y) ^ i := by
  induction n with
  | zero => simp [curvedTransform_zero_right]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, curvedTransform_add, ih, Finset.sum_range_succ',
      pow_zero]
    simp only [pow_succ, ← Finset.sum_mul]
    ring

/-! ## `φ_λ(y)` as a function of `λ` -/

/-- `u ↦ φ_u(1) = (e^u − 1)/u` is strictly increasing. -/
theorem strictMono_curvedTransform_one : StrictMono fun u => curvedTransform u 1 := by
  -- strictly convex `exp`: secant slopes from `0` increase; `φ_0(1) = 1 = exp' 0`.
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

/-- `1 < φ_u(1)` for `u > 0`. -/
theorem one_lt_curvedTransform_one {u : ℝ} (hu : 0 < u) : 1 < curvedTransform u 1 := by
  simpa [curvedTransform_zero_left] using strictMono_curvedTransform_one hu

/-- `φ_u(1) < 1` for `u < 0`. -/
theorem curvedTransform_one_lt_one {u : ℝ} (hu : u < 0) : curvedTransform u 1 < 1 := by
  simpa [curvedTransform_zero_left] using strictMono_curvedTransform_one hu

/-- **Strict monotonicity in `λ`** (Prop 2(d), `y > 0`): `λ ↦ φ_λ(y)` is strictly increasing. -/
theorem strictMono_curvedTransform_lam {y : ℝ} (hy : 0 < y) :
    StrictMono fun l => curvedTransform l y := by
  intro l l' hll'
  simp only [curvedTransform_eq_mul_one _ y]
  exact mul_lt_mul_of_pos_left
    (strictMono_curvedTransform_one (mul_lt_mul_of_pos_right hll' hy)) hy

/-- `λ ↦ φ_λ(y)` is strictly increasing for `y > 0` (P4's name). -/
theorem curvedTransform_strictMono_lam {y : ℝ} (hy : 0 < y) :
    StrictMono fun l => curvedTransform l y :=
  strictMono_curvedTransform_lam hy

/-- `λ ↦ φ_λ(y)` is strictly increasing for every `y ≠ 0` (also for `y < 0`). -/
theorem strictMono_curvedTransform_lam_of_ne {y : ℝ} (hy : y ≠ 0) :
    StrictMono fun l => curvedTransform l y := by
  rcases hy.lt_or_gt with hy | hy
  · intro l l' hll'
    simp only [curvedTransform_eq_mul_one _ y]
    exact mul_lt_mul_of_neg_left
      (strictMono_curvedTransform_one (mul_lt_mul_of_neg_right hll' hy)) hy
  · exact strictMono_curvedTransform_lam hy

/-- `λ ↦ φ_λ(y)` is monotone for `y ≥ 0`. -/
theorem monotone_curvedTransform_lam {y : ℝ} (hy : 0 ≤ y) :
    Monotone fun l => curvedTransform l y := by
  rcases hy.eq_or_lt with rfl | hy
  · intro l l' _; simp [curvedTransform_zero_right]
  · exact (strictMono_curvedTransform_lam hy).monotone

/-- `λ ↦ φ_λ(y)` is monotone for `y ≥ 0` (P5's name). -/
theorem curvedTransform_monotone_lam {y : ℝ} (hy : 0 ≤ y) :
    Monotone fun l => curvedTransform l y :=
  monotone_curvedTransform_lam hy

/-- `y ≤ φ_λ(y)` for `λ ≥ 0`, `y ≥ 0`. -/
theorem le_curvedTransform {lam y : ℝ} (hl : 0 ≤ lam) (hy : 0 ≤ y) :
    y ≤ curvedTransform lam y := by
  simpa [curvedTransform_zero_left] using monotone_curvedTransform_lam hy hl

/-- `φ_λ(y) ≤ y` for `λ ≤ 0`, `y ≥ 0`. -/
theorem curvedTransform_le {lam y : ℝ} (hl : lam ≤ 0) (hy : 0 ≤ y) :
    curvedTransform lam y ≤ y := by
  simpa [curvedTransform_zero_left] using monotone_curvedTransform_lam hy hl

/-- `λ`-derivative of the moment integrals: `∂_λ ∫_0^y s^k e^{λs} ds = ∫_0^y s^{k+1} e^{λs} ds`. -/
theorem hasDerivAt_integral_pow_mul_exp (k : ℕ) (y lam : ℝ) :
    HasDerivAt (fun l => ∫ s in (0 : ℝ)..y, s ^ k * Real.exp (l * s))
      (∫ s in (0 : ℝ)..y, s ^ (k + 1) * Real.exp (lam * s)) lam := by
  have hF : ∀ l s : ℝ, HasDerivAt (fun l => s ^ k * Real.exp (l * s))
      (s ^ (k + 1) * Real.exp (l * s)) l := by
    intro l s
    have := ((hasDerivAt_id' l).mul_const s).exp.const_mul (s ^ k)
    convert this using 1
    ring
  -- bound on `|λ' − λ| < 1`, `s ∈ [[0, y]]`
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

/-- **Iterated `λ`-derivatives** (Prop 2(d)): `∂^k_λ φ_λ(y) = ∫_0^y s^k e^{λs} ds`. -/
theorem iteratedDeriv_curvedTransform_lam (k : ℕ) (y : ℝ) :
    iteratedDeriv k (fun l => curvedTransform l y) =
      fun lam => ∫ s in (0 : ℝ)..y, s ^ k * Real.exp (lam * s) := by
  induction k with
  | zero => funext lam; simp [curvedTransform_eq_integral]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun lam => (hasDerivAt_integral_pow_mul_exp k y lam).deriv

/-- `∫_0^y s^k e^{λs} ds > 0` for `y > 0`. -/
theorem integral_pow_mul_exp_pos (k : ℕ) {y : ℝ} (hy : 0 < y) (lam : ℝ) :
    0 < ∫ s in (0 : ℝ)..y, s ^ k * Real.exp (lam * s) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun s : ℝ => s ^ k * Real.exp (lam * s)).intervalIntegrable _ _)
    (fun s hs => mul_pos (pow_pos hs.1 k) (Real.exp_pos _)) hy

/-- Every `λ`-derivative of `φ_λ(y)` is positive for `y > 0` (Prop 2(d)). -/
theorem iteratedDeriv_curvedTransform_lam_pos (k : ℕ) {y : ℝ} (hy : 0 < y) (lam : ℝ) :
    0 < iteratedDeriv k (fun l => curvedTransform l y) lam := by
  rw [iteratedDeriv_curvedTransform_lam]
  exact integral_pow_mul_exp_pos k hy lam

/-- The `k`-th `λ`-derivative of `φ_λ(y)` at `λ = 0` is `y^{k+1}/(k+1)`. -/
theorem iteratedDeriv_curvedTransform_lam_zero (k : ℕ) (y : ℝ) :
    iteratedDeriv k (fun l => curvedTransform l y) 0 = y ^ (k + 1) / (k + 1) := by
  rw [iteratedDeriv_curvedTransform_lam]
  simp [integral_pow]

/-- `∂_λ φ_λ(y) = ∫_0^y s e^{λs} ds`. -/
theorem hasDerivAt_curvedTransform_lam (y lam : ℝ) :
    HasDerivAt (fun l => curvedTransform l y)
      (∫ s in (0 : ℝ)..y, s * Real.exp (lam * s)) lam := by
  have := hasDerivAt_integral_pow_mul_exp 0 y lam
  simp only [pow_zero, one_mul, zero_add, pow_one] at this
  simpa [← curvedTransform_eq_integral] using this

/-- `deriv_λ φ_λ(y) = ∫_0^y s e^{λs} ds`. -/
theorem deriv_curvedTransform_lam (y : ℝ) :
    deriv (fun l => curvedTransform l y) =
      fun lam => ∫ s in (0 : ℝ)..y, s * Real.exp (lam * s) :=
  funext fun lam => (hasDerivAt_curvedTransform_lam y lam).deriv

/-- `∂_λ φ_λ(y)` at `λ = 0` is `y²/2`. -/
theorem hasDerivAt_curvedTransform_lam_zero (y : ℝ) :
    HasDerivAt (fun l => curvedTransform l y) (y ^ 2 / 2) 0 := by
  simpa [integral_id] using hasDerivAt_curvedTransform_lam y 0

/-- `λ ↦ φ_λ(y)` is differentiable. -/
theorem differentiable_curvedTransform_lam (y : ℝ) :
    Differentiable ℝ fun l => curvedTransform l y :=
  fun lam => (hasDerivAt_curvedTransform_lam y lam).differentiableAt

/-- **Continuity in `λ`**: `λ ↦ φ_λ(y)` is continuous. -/
theorem continuous_curvedTransform_lam (y : ℝ) : Continuous fun l => curvedTransform l y :=
  (differentiable_curvedTransform_lam y).continuous

/-- `φ_λ(y) → y` as `λ → 0`. -/
theorem tendsto_curvedTransform_zero (y : ℝ) :
    Tendsto (fun l => curvedTransform l y) (𝓝 0) (𝓝 y) := by
  simpa [curvedTransform_zero_left] using (continuous_curvedTransform_lam y).tendsto 0

/-- `φ_λ(y)` as a function of `λ` is the `dslope` of `t ↦ e^{t y}` at `0`. -/
theorem curvedTransform_eq_dslope (lam y : ℝ) :
    curvedTransform lam y = dslope (fun t => Real.exp (t * y)) 0 lam := by
  by_cases h : lam = 0
  · subst h
    rw [dslope_same]
    have : HasDerivAt (fun t => Real.exp (t * y)) (Real.exp (0 * y) * y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).exp
    rw [this.deriv]; simp [curvedTransform]
  · rw [dslope_of_ne _ h, slope_def_field]
    simp [curvedTransform, h]

/-- **Analyticity in `λ`**: `λ ↦ φ_λ(y)` is analytic at every point. -/
theorem analyticAt_curvedTransform (y l₀ : ℝ) :
    AnalyticAt ℝ (fun l => curvedTransform l y) l₀ := by
  have : (fun l => curvedTransform l y) = dslope (fun t => Real.exp (t * y)) 0 := by
    funext l; exact curvedTransform_eq_dslope l y
  rw [this]
  exact AnalyticAt.dslope (by fun_prop) 0

/-- `λ ↦ φ_λ(y)` is analytic on `ℝ`. -/
theorem analyticOnNhd_curvedTransform_lam (y : ℝ) :
    AnalyticOnNhd ℝ (fun l => curvedTransform l y) Set.univ :=
  fun l₀ _ => analyticAt_curvedTransform y l₀

/-- The power series `φ_λ(y) = ∑_k y^{k+1} λ^k/(k+1)!`. -/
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

/-- `λ ↦ φ_λ(y)` is strictly convex on `ℝ`, for `y > 0`. -/
theorem strictConvexOn_curvedTransform_lam {y : ℝ} (hy : 0 < y) :
    StrictConvexOn ℝ Set.univ (fun l => curvedTransform l y) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_curvedTransform_lam y) ?_
  rw [deriv_curvedTransform_lam]
  refine strictMono_of_deriv_pos fun lam => ?_
  have h := hasDerivAt_integral_pow_mul_exp 1 y lam
  simp only [pow_one] at h
  rw [h.deriv]
  exact integral_pow_mul_exp_pos 2 hy lam

/-! ### Limits in `λ` -/

/-- `φ_λ(y) → 0` as `λ → −∞`, for `y > 0` (Prop 2(d)). -/
theorem tendsto_curvedTransform_atBot {y : ℝ} (hy : 0 < y) :
    Tendsto (fun l => curvedTransform l y) atBot (𝓝 0) := by
  have h1 : Tendsto (fun l : ℝ => Real.exp (l * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hy)
  have h2 : Tendsto (fun l : ℝ => (Real.exp (l * y) - 1) * l⁻¹) atBot (𝓝 ((0 - 1) * 0)) :=
    (h1.sub_const 1).mul tendsto_inv_atBot_zero
  rw [show ((0 : ℝ) - 1) * 0 = 0 by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with l hl
  rw [curvedTransform_of_ne hl.ne, div_eq_mul_inv]

/-- `φ_λ(y) → ∞` as `λ → +∞`, for `y > 0` (Prop 2(d)). -/
theorem tendsto_curvedTransform_atTop {y : ℝ} (hy : 0 < y) :
    Tendsto (fun l => curvedTransform l y) atTop atTop := by
  have h : Tendsto (fun l : ℝ => l * (y ^ 2 / 2)) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [← mul_div_assoc]
  exact curvedTransform_ge_sq hl hy.le

/-! ### Convexity in `λ` -/

/-- `e^u φ_λ(y) = ∫_0^y e^{u + λs} ds`. -/
theorem exp_mul_curvedTransform_eq_integral (u lam y : ℝ) :
    Real.exp u * curvedTransform lam y = ∫ s in (0 : ℝ)..y, Real.exp (u + lam * s) := by
  rw [curvedTransform_eq_integral, ← intervalIntegral.integral_const_mul]
  simp only [Real.exp_add]

/-- **P9**: `(u, λ) ↦ e^u φ_λ(y)` is jointly convex on `ℝ × ℝ`, for `y ≥ 0`. -/
theorem convexOn_exp_mul_curvedTransform {y : ℝ} (hy : 0 ≤ y) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => Real.exp p.1 * curvedTransform p.2 y) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  have hi : ∀ c d : ℝ, IntervalIntegrable (fun s : ℝ => Real.exp (c + d * s))
      MeasureTheory.volume 0 y := fun c d =>
    (by fun_prop : Continuous fun s : ℝ => Real.exp (c + d * s)).intervalIntegrable _ _
  simp only [smul_eq_mul, exp_mul_curvedTransform_eq_integral, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _)]
  refine intervalIntegral.integral_mono_on hy (hi _ _)
    (((hi _ _).const_mul _).add ((hi _ _).const_mul _)) fun s _ => ?_
  have := convexOn_exp.2 (Set.mem_univ (p.1 + p.2 * s)) (Set.mem_univ (q.1 + q.2 * s)) ha hb hab
  simp only [smul_eq_mul] at this
  convert this using 2
  ring

/-- **P10**: `λ ↦ φ_λ(y)` is convex on `ℝ`, for `y ≥ 0` (Prop 2(d)). -/
theorem convexOn_curvedTransform_lam {y : ℝ} (hy : 0 ≤ y) :
    ConvexOn ℝ Set.univ (fun l => curvedTransform l y) := by
  have := (convexOn_exp_mul_curvedTransform hy).comp_linearMap (LinearMap.inr ℝ ℝ ℝ)
  simpa [Function.comp_def] using this

/-! ### The ratio `φ_λ(y)/φ_λ(y')` (Prop 2(h)) -/

/-- Key inequality for the ratio: `∂_λφ_λ(y) · φ_λ(y') < φ_λ(y) · ∂_λφ_λ(y')` for `0 < y < y'`. -/
theorem integral_mul_exp_mul_curvedTransform_lt {lam y y' : ℝ} (hy : 0 < y) (hyy' : y < y') :
    (∫ s in (0 : ℝ)..y, s * Real.exp (lam * s)) * curvedTransform lam y' <
      curvedTransform lam y * ∫ s in (0 : ℝ)..y', s * Real.exp (lam * s) := by
  have hE : Continuous fun s : ℝ => Real.exp (lam * s) := by fun_prop
  have hsE : Continuous fun s : ℝ => s * Real.exp (lam * s) := by fun_prop
  have hyE : Continuous fun s : ℝ => y * Real.exp (lam * s) := by fun_prop
  -- (a) `y φ(y) − D(y) = ∫_0^y (y − s) e^{λs} > 0`
  have ha : 0 < y * curvedTransform lam y - ∫ s in (0 : ℝ)..y, s * Real.exp (lam * s) := by
    have h1 : ∫ s in (0 : ℝ)..y, (y - s) * Real.exp (lam * s) =
        y * curvedTransform lam y - ∫ s in (0 : ℝ)..y, s * Real.exp (lam * s) := by
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub (hyE.intervalIntegrable _ _)
          (hsE.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        curvedTransform_eq_integral]
    rw [← h1]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun s : ℝ => (y - s) * Real.exp (lam * s)).intervalIntegrable _ _)
      (fun s hs => mul_pos (sub_pos.2 hs.2) (Real.exp_pos _)) hy
  -- (b) `D(y') − D(y) − y (φ(y') − φ(y)) = ∫_y^{y'} (s − y) e^{λs} ≥ 0`
  have hb : 0 ≤ (∫ s in (0 : ℝ)..y', s * Real.exp (lam * s)) -
      (∫ s in (0 : ℝ)..y, s * Real.exp (lam * s)) -
      y * (curvedTransform lam y' - curvedTransform lam y) := by
    have h1 : ∫ s in y..y', (s - y) * Real.exp (lam * s) =
        (∫ s in (0 : ℝ)..y', s * Real.exp (lam * s)) -
          (∫ s in (0 : ℝ)..y, s * Real.exp (lam * s)) -
          y * (curvedTransform lam y' - curvedTransform lam y) := by
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub (hsE.intervalIntegrable _ _)
          (hyE.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        curvedTransform_eq_integral, curvedTransform_eq_integral,
        intervalIntegral.integral_interval_sub_left (hsE.intervalIntegrable _ _)
          (hsE.intervalIntegrable _ _),
        intervalIntegral.integral_interval_sub_left (hE.intervalIntegrable _ _)
          (hE.intervalIntegrable _ _)]
    rw [← h1]
    exact intervalIntegral.integral_nonneg hyy'.le fun s hs =>
      mul_nonneg (sub_nonneg.2 hs.1) (Real.exp_pos _).le
  have hc : 0 < curvedTransform lam y' - curvedTransform lam y :=
    sub_pos.2 (strictMono_curvedTransform lam hyy')
  have hd : 0 < curvedTransform lam y := curvedTransform_pos hy
  nlinarith [mul_nonneg hd.le hb, mul_pos hc ha]

/-- **Prop 2(h)**: for `0 < y < y'`, `λ ↦ φ_λ(y)/φ_λ(y')` is strictly decreasing. -/
theorem strictAnti_curvedTransform_ratio {y y' : ℝ} (hy : 0 < y) (hyy' : y < y') :
    StrictAnti fun l => curvedTransform l y / curvedTransform l y' := by
  have hy' : 0 < y' := hy.trans hyy'
  refine strictAnti_of_deriv_neg fun lam => ?_
  have hd := (hasDerivAt_curvedTransform_lam y lam).fun_div
    (hasDerivAt_curvedTransform_lam y' lam) (curvedTransform_pos hy').ne'
  rw [hd.deriv]
  refine div_neg_of_neg_of_pos ?_ (pow_pos (curvedTransform_pos hy') 2)
  have := integral_mul_exp_mul_curvedTransform_lt (lam := lam) hy hyy'
  linarith

/-- The ratio `φ_λ(y)/φ_λ(y')` is continuous in `λ` (`y' ≠ 0`). -/
theorem continuous_curvedTransform_ratio (y : ℝ) {y' : ℝ} (hy' : y' ≠ 0) :
    Continuous fun l => curvedTransform l y / curvedTransform l y' :=
  (continuous_curvedTransform_lam y).div (continuous_curvedTransform_lam y')
    fun _ => curvedTransform_eq_zero_iff.not.2 hy'

/-- **Prop 2(h)**: `φ_λ(y)/φ_λ(y') → 1` as `λ → −∞`, for `0 < y < y'`. -/
theorem tendsto_curvedTransform_ratio_atBot {y y' : ℝ} (hy : 0 < y) (hyy' : y < y') :
    Tendsto (fun l => curvedTransform l y / curvedTransform l y') atBot (𝓝 1) := by
  have hy' : 0 < y' := hy.trans hyy'
  have h1 : Tendsto (fun l : ℝ => Real.exp (l * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hy)
  have h2 : Tendsto (fun l : ℝ => Real.exp (l * y')) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hy')
  have h : Tendsto (fun l : ℝ => (Real.exp (l * y) - 1) / (Real.exp (l * y') - 1)) atBot
      (𝓝 ((0 - 1) / (0 - 1))) := (h1.sub_const 1).div (h2.sub_const 1) (by norm_num)
  rw [show ((0 : ℝ) - 1) / (0 - 1) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with l hl
  rw [curvedTransform_of_ne hl.ne, curvedTransform_of_ne hl.ne, div_div_div_cancel_right₀ hl.ne]

/-- **Prop 2(h)**: `φ_λ(y)/φ_λ(y') → 0` as `λ → +∞`, for `0 < y < y'`. -/
theorem tendsto_curvedTransform_ratio_atTop {y y' : ℝ} (hy : 0 < y) (hyy' : y < y') :
    Tendsto (fun l => curvedTransform l y / curvedTransform l y') atTop (𝓝 0) := by
  have hy' : 0 < y' := hy.trans hyy'
  have hup : Tendsto (fun l : ℝ => Real.exp (-(l * (y' - y)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (sub_pos.2 hyy')))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun l => ?_)
    (fun l => ?_)
  · exact (div_pos (curvedTransform_pos hy) (curvedTransform_pos hy')).le
  · simp only
    rw [div_le_iff₀ (curvedTransform_pos hy')]
    exact curvedTransform_le_exp_mul hyy'.le

/-- The ratio `φ_λ(y)/φ_λ(y')` at `λ = 0` is `y/y'`. -/
theorem curvedTransform_ratio_zero (y y' : ℝ) :
    curvedTransform 0 y / curvedTransform 0 y' = y / y' := by
  rw [curvedTransform_zero_left, curvedTransform_zero_left]

/-- IVT for the ratio: every `r ∈ (0, 1)` is `φ_λ(y)/φ_λ(y')` for some `λ` (`0 < y < y'`). -/
theorem exists_curvedTransform_ratio {y y' r : ℝ} (hy : 0 < y) (hyy' : y < y') (hr0 : 0 < r)
    (hr1 : r < 1) : ∃ lam, curvedTransform lam y / curvedTransform lam y' = r := by
  have hy' : 0 < y' := hy.trans hyy'
  obtain ⟨l₁, hl₁⟩ :=
    ((tendsto_curvedTransform_ratio_atTop hy hyy').eventually (gt_mem_nhds hr0)).exists
  obtain ⟨l₂, hl₂⟩ :=
    ((tendsto_curvedTransform_ratio_atBot hy hyy').eventually (lt_mem_nhds hr1)).exists
  exact mem_range_of_exists_le_of_exists_ge (continuous_curvedTransform_ratio y hy'.ne')
    ⟨l₁, hl₁.le⟩ ⟨l₂, hl₂.le⟩

/-- **P-KER** (TP₂ kernel): `φ_{λ'}(a) φ_λ(b) ≤ φ_λ(a) φ_{λ'}(b)` for `0 ≤ a < b`, `λ ≤ λ'`. -/
theorem curvedTransform_kernel {a b lam lam' : ℝ} (ha : 0 ≤ a) (hab : a < b) (hl : lam ≤ lam') :
    curvedTransform lam' a * curvedTransform lam b ≤
      curvedTransform lam a * curvedTransform lam' b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [curvedTransform_zero_right]
  · have hb : 0 < b := ha.trans hab
    have := (strictAnti_curvedTransform_ratio ha hab).antitone hl
    rwa [div_le_div_iff₀ (curvedTransform_pos hb) (curvedTransform_pos hb)] at this

/-- **P-KER**, strict: `φ_{λ'}(a) φ_λ(b) < φ_λ(a) φ_{λ'}(b)` for `0 < a < b`, `λ < λ'`. -/
theorem curvedTransform_kernel_lt {a b lam lam' : ℝ} (ha : 0 < a) (hab : a < b)
    (hl : lam < lam') :
    curvedTransform lam' a * curvedTransform lam b <
      curvedTransform lam a * curvedTransform lam' b := by
  have hb : 0 < b := ha.trans hab
  have := strictAnti_curvedTransform_ratio ha hab hl
  simp only at this
  rwa [div_lt_div_iff₀ (curvedTransform_pos hb) (curvedTransform_pos hb)] at this

/-! ### Behaviour near `λ = 0` -/

/-- **P14** (integral Taylor remainder): `φ_λ(y) − y = λ ∫_0^y (y − s) e^{λs} ds` (every `y`). -/
theorem curvedTransform_sub_self_eq (lam y : ℝ) :
    curvedTransform lam y - y = lam * ∫ s in (0 : ℝ)..y, (y - s) * Real.exp (lam * s) := by
  have hG : ∀ s, HasDerivAt (fun s => (y - s) * Real.exp (lam * s) + curvedTransform lam s)
      (lam * ((y - s) * Real.exp (lam * s))) s := by
    intro s
    have h1 := ((hasDerivAt_id' s).const_sub y).mul ((hasDerivAt_id' s).const_mul lam).exp
    have h2 := h1.add (hasDerivAt_curvedTransform lam s)
    convert h2 using 1
    ring
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hG s) ((by fun_prop : Continuous fun s : ℝ =>
      lam * ((y - s) * Real.exp (lam * s))).intervalIntegrable _ _)]
  simp [curvedTransform_zero_right]

/-- **P13** (second-order Taylor at `λ = 0`): `φ_λ(y) − y − (λ/2) y² = O(λ²)` as `λ → 0`. -/
theorem curvedTransform_sub_taylor_isBigO (y : ℝ) :
    (fun l => curvedTransform l y - y - l / 2 * y ^ 2) =O[𝓝 0] (fun l => l ^ 2) := by
  have hrepr : ∀ l : ℝ, curvedTransform l y - y - l / 2 * y ^ 2 =
      ∫ s in (0 : ℝ)..y, (Real.exp (l * s) - 1 - l * s) := by
    intro l
    have h1 : IntervalIntegrable (fun s : ℝ => Real.exp (l * s)) MeasureTheory.volume 0 y :=
      (by fun_prop : Continuous fun s : ℝ => Real.exp (l * s)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun s : ℝ => l * s) MeasureTheory.volume 0 y :=
      (by fun_prop : Continuous fun s : ℝ => l * s).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (h1.sub intervalIntegrable_const) h2,
      intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      ← curvedTransform_eq_integral]
    simp only [sub_zero, smul_eq_mul, mul_one]
    ring
  have hc : Tendsto (fun l : ℝ => |l| * |y|) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun l : ℝ => |l| * |y|).tendsto' 0 0 (by simp)
  refine Asymptotics.IsBigO.of_bound (|y| ^ 3) ?_
  filter_upwards [hc.eventually (ge_mem_nhds zero_lt_one)] with l hl
  rw [hrepr]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) y, ‖Real.exp (l * s) - 1 - l * s‖ ≤ l ^ 2 * y ^ 2 := by
    intro s hs
    have hs' : |s| ≤ |y| := by
      rcases Set.uIoc_subset_uIcc hs |> Set.mem_uIcc.1 with h | h
      · exact abs_le_abs_of_nonneg h.1 h.2
      · exact abs_le_abs_of_nonpos h.2 h.1
    have hls : |l * s| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hs' (abs_nonneg l)).trans hl
    rw [Real.norm_eq_abs]
    refine (Real.abs_exp_sub_one_sub_id_le hls).trans ?_
    rw [mul_pow]
    have : s ^ 2 ≤ y ^ 2 := sq_le_sq.2 hs'
    exact mul_le_mul_of_nonneg_left this (sq_nonneg l)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans (le_of_eq ?_)
  rw [sub_zero, Real.norm_eq_abs, abs_pow, sq_abs, ← sq_abs y]
  ring

/-! ### Parts of main.tex Prop 2 -/

/-- `φ_λ'(0) = 1` (Prop 2(b)). -/
theorem hasDerivAt_curvedTransform_zero (lam : ℝ) : HasDerivAt (curvedTransform lam) 1 0 := by
  simpa using hasDerivAt_curvedTransform lam 0

/-- `φ_λ''/φ_λ' ≡ λ` (Prop 2(c)). -/
theorem deriv_deriv_div_deriv_curvedTransform (lam y : ℝ) :
    deriv (deriv (curvedTransform lam)) y / deriv (curvedTransform lam) y = lam := by
  rw [deriv_deriv_curvedTransform, deriv_curvedTransform]
  exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)

/-- Prop 2(c): `φ_λ` is convex on `[0, ∞)` iff `λ ≥ 0`. -/
theorem convexOn_Ici_curvedTransform_iff (lam : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (curvedTransform lam) ↔ 0 ≤ lam := by
  refine ⟨fun h => ?_, fun h =>
    (convexOn_curvedTransform h).subset (Set.subset_univ _) (convex_Ici 0)⟩
  by_contra hl
  rw [not_le] at hl
  have h1 := h.2 (show (0 : ℝ) ∈ Set.Ici 0 by norm_num) (show (2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := (strictConcaveOn_curvedTransform hl).2 (Set.mem_univ 0) (Set.mem_univ 2)
    (by norm_num : (0 : ℝ) ≠ 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Prop 2(c): `φ_λ` is concave on `[0, ∞)` iff `λ ≤ 0`. -/
theorem concaveOn_Ici_curvedTransform_iff (lam : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (curvedTransform lam) ↔ lam ≤ 0 := by
  refine ⟨fun h => ?_, fun h =>
    (concaveOn_curvedTransform h).subset (Set.subset_univ _) (convex_Ici 0)⟩
  by_contra hl
  rw [not_le] at hl
  have h1 := h.2 (show (0 : ℝ) ∈ Set.Ici 0 by norm_num) (show (2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := (strictConvexOn_curvedTransform hl).2 (Set.mem_univ 0) (Set.mem_univ 2)
    (by norm_num : (0 : ℝ) ≠ 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Prop 2(c), ODE: the solutions of `t'' = λ t'`, `t(0) = 0` are exactly the `α φ_λ`, `α ∈ ℝ`. -/
theorem ode_iff_eq_mul_curvedTransform (lam : ℝ) (t : ℝ → ℝ) :
    (Differentiable ℝ t ∧ Differentiable ℝ (deriv t) ∧
        (∀ y, deriv (deriv t) y = lam * deriv t y) ∧ t 0 = 0) ↔
      ∃ α : ℝ, t = fun y => α * curvedTransform lam y := by
  constructor
  · rintro ⟨ht, hu, hode, h0⟩
    -- `u = t'` satisfies `u' = λ u`, so `u e^{−λ·}` is constant.
    have hv : ∀ y, HasDerivAt (fun y => deriv t y * Real.exp (-(lam * y))) 0 y := by
      intro y
      have := (hu y).hasDerivAt.mul ((hasDerivAt_id' y).const_mul lam).neg.exp
      convert this using 1
      rw [hode y]
      ring
    have hconst := is_const_of_deriv_eq_zero (fun y => (hv y).differentiableAt)
      (fun y => (hv y).deriv)
    have hu_eq : ∀ y, deriv t y = deriv t 0 * Real.exp (lam * y) := by
      intro y
      have := hconst y 0
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
      rw [← this, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    -- then `t − α φ_λ` has zero derivative and vanishes at `0`.
    refine ⟨deriv t 0, funext fun y => ?_⟩
    have hw : ∀ y, HasDerivAt (fun y => t y - deriv t 0 * curvedTransform lam y) 0 y := by
      intro y
      have := (ht y).hasDerivAt.sub ((hasDerivAt_curvedTransform lam y).const_mul (deriv t 0))
      convert this using 1
      rw [← hu_eq y, sub_self]
    have hw' := is_const_of_deriv_eq_zero (fun y => (hw y).differentiableAt)
      (fun y => (hw y).deriv) y 0
    simp only [h0, curvedTransform_zero_right, mul_zero, sub_zero] at hw'
    linarith
  · rintro ⟨α, rfl⟩
    have hd : deriv (fun y => α * curvedTransform lam y) = fun y => α * Real.exp (lam * y) :=
      funext fun y => ((hasDerivAt_curvedTransform lam y).const_mul α).deriv
    refine ⟨(differentiable_curvedTransform lam).const_mul α, ?_, fun y => ?_, ?_⟩
    · rw [hd]; fun_prop
    · rw [hd, (((hasDerivAt_id' y).const_mul lam).exp.const_mul α).deriv]
      ring
    · simp [curvedTransform_zero_right]

end CurvedContracts
