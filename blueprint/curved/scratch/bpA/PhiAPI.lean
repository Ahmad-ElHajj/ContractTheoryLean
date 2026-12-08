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

theorem deriv_curvedTransform (lam : ℝ) :
    deriv (curvedTransform lam) = fun y => Real.exp (lam * y) :=
  funext fun y => (hasDerivAt_curvedTransform lam y).deriv

theorem continuous_curvedTransform (lam : ℝ) : Continuous (curvedTransform lam) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_curvedTransform lam y).continuousAt

/-- Prop 2(a), for every `y` (not only `y ≥ 0`). -/
theorem curvedTransform_eq_integral (lam y : ℝ) :
    curvedTransform lam y = ∫ s in (0 : ℝ)..y, Real.exp (lam * s) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_curvedTransform lam s)
      ((by fun_prop : Continuous fun s => Real.exp (lam * s)).intervalIntegrable _ _),
    curvedTransform_zero_right, sub_zero]

/-- Prop 2(f), for every `y`. -/
theorem curvedTransform_add (lam y s : ℝ) :
    curvedTransform lam (y + s) =
      curvedTransform lam s + Real.exp (lam * s) * curvedTransform lam y := by
  rcases eq_or_ne lam 0 with rfl | h
  · simp [curvedTransform_zero_left, add_comm]
  · simp only [curvedTransform_of_ne h, mul_add, Real.exp_add]
    field_simp
    ring

/-- Prop 2(g), for every `y` and `k ≠ 0`. -/
theorem curvedTransform_mul (lam y : ℝ) {k : ℝ} (hk : k ≠ 0) :
    curvedTransform lam (k * y) = k * curvedTransform (k * lam) y := by
  rcases eq_or_ne lam 0 with rfl | h
  · simp [curvedTransform_zero_left]
  · rw [curvedTransform_of_ne h, curvedTransform_of_ne (mul_ne_zero hk h)]
    field_simp

/-- `φ_λ(y) = y φ_{λy}(1)`: everything is a function of `λ y`. -/
theorem curvedTransform_eq_mul_one (lam y : ℝ) :
    curvedTransform lam y = y * curvedTransform (lam * y) 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [curvedTransform_zero_right]
  · have := curvedTransform_mul lam 1 hy
    rw [mul_one] at this
    rw [this, mul_comm y lam]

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

/-- Prop 2(d), strict monotonicity in `λ` (`y > 0`). -/
theorem strictMono_curvedTransform_lam {y : ℝ} (hy : 0 < y) :
    StrictMono fun l => curvedTransform l y := by
  intro l l' hll'
  simp only [curvedTransform_eq_mul_one _ y]
  exact mul_lt_mul_of_pos_left
    (strictMono_curvedTransform_one (mul_lt_mul_of_pos_right hll' hy)) hy

/-- The `λ`-derivatives `∫_0^y s^k e^{λs} ds` (parametric integral). -/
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

/-- Layer cake for a finite law: `E[∫_0^X h] = ∫_0^∞ h(s) Pr[X > s] ds`. -/
theorem payment_integral_eq_setIntegral_survival (hr : ∀ j, 0 ≤ M.reward j) {h : ℝ → ℝ}
    (hh : Continuous h) (a : A) :
    M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, h s) a =
      ∫ s in Set.Ioi (0 : ℝ), h s * survival M a s := by
  have hterm : ∀ j : O, (fun s => (M.law a).weights j * (Set.Iio (M.reward j)).indicator h s) =
      fun s => (M.law a).weights j * (Set.Iio (M.reward j)).indicator h s := fun _ => rfl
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

/-- Cauchy–Schwarz by the discriminant: `(Φ')² ≤ Φ Φ''` (rewards `≥ 0`). -/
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

-- Mathlib names quoted in the blueprints.
#check @intervalIntegral.intervalIntegral_pos_of_pos_on
#check @intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
#check @MonotoneOn.convexOn_of_deriv
#check @AntitoneOn.concaveOn_of_deriv
#check @convexOn_univ_of_deriv2_nonneg
#check @StrictMono.strictConvexOn_univ_of_deriv
#check @StrictAnti.strictConcaveOn_univ_of_deriv
#check @is_const_of_deriv_eq_zero
#check @strictAnti_of_deriv_neg
#check @strictMono_of_deriv_pos
#check @monotone_of_deriv_nonneg
#check @Asymptotics.isEquivalent_of_tendsto_one
#check @discrim_le_zero
#check @ConvexOn.map_sum_le
#check @ConcaveOn.le_map_sum
#check @ConvexOn.secant_mono
#check @Real.sSup_smul_of_nonneg
#check @Continuous.deriv_integral
#check @MeasureTheory.integral_finsetSum
#check @MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
#check @exists_eq_ciSup_of_finite
#check @exists_eq_ciInf_of_finite
#check @mem_range_of_exists_le_of_exists_ge
#check @Real.tendsto_exp_atBot
#check @Real.tendsto_exp_neg_atTop_nhds_zero
#check @Real.tendsto_exp_atTop
#check @tendsto_inv_atBot_zero
#check @Filter.Tendsto.atTop_mul_const
#check @tendsto_finsetSum
#check @Real.quadratic_le_exp_of_nonneg
#check @Real.add_one_lt_exp
#check @intervalIntegral.integral_comp_mul_left
#check @integral_exp
#check @MeasureTheory.integral_Ioc_eq_integral_Ioo
#check @intervalIntegral.integral_of_le
#check @MeasureTheory.setIntegral_indicator
#check @ConvexOn.monotoneOn_deriv
#check @Filter.EventuallyEq.deriv_eq
#check @Asymptotics.IsEquivalent
#check @StrictConcaveOn.slope_anti_adjacent
#check @Real.inner_le_Lp_mul_Lq_of_nonneg
#check @Finset.sum_mul_sq_le_sq_mul_sq

end CurvedContracts.ScratchA
