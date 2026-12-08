/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Prelims.Phi
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Lemma7
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The expected transfer `Φ_a(λ)`, the `mgf` and the support extremes (shared API)

`Φ_a(λ) = expTransfer M lam a = E_{j∼F_a}[φ_λ(x_j)]`, `M_a(λ) = mgf M lam a = E_{j∼F_a}[e^{λx_j}]`.

* **`Φ` and the `mgf`** (`blueprint/curved/PropPhi.md` §C, `Sec4Reduction.md` F1–F7):
  `Φ_a = (M_a − 1)/λ`, `M_a > 0`, `Φ = φ_λ(κ)`; the `λ`-derivatives
  `Φ_a^{(k)}(λ) = transferDeriv M k lam a = E[∫_0^{x} s^k e^{λs} ds]`, `Φ_a'(0) = μ_{a,2}/2`;
  positivity, (strict) monotonicity and convexity in `λ`; the comparison with `R_a` by the sign
  of `λ`; analyticity, continuity, the power series; deterministic technologies.
* **Layer cake** `E[∫_m^{x} h] = ∫_{(m, ∞)} h(s) S_a(s) ds`, and its consequences for first-order
  dominance (`expTransfer_le_of_rewardDominates`, strict version).
* **Log-convexity**: Cauchy–Schwarz `(Φ')² ≤ Φ Φ''`, the generic `convexOn_log_of_sq_deriv_le`,
  applied to `Φ` and to the `mgf`; Jensen `e^{λ R_a} ≤ M_a(λ)`.
* **Support extremes** (`PropPhi.md` §D): `x̄_a, p̄_a, x̲_a, p̲_a`, and the limits of
  `M_a(λ) e^{−λ x̄_a}` as `λ → ±∞`.
* **Rescaling** (`PropPhi.md` §E): affine changes `Φ' = m Φ + d` of the transfers leave best
  responses (and `Λ_a`) unchanged.
* **Top limits** (bpC, bpE): `λ e^{−λ x_ℓ} Φ_b(λ) → F_{b,ℓ}` and `ρ_{ki}(λ) → F_{k,top}/F_{i,top}`;
  TP₂ orders `Φ` and the top masses (Binet–Cauchy).

`expTransfer_zero` (`Φ_a(0) = R_a`), `expTransfer_nonneg`, `payment_curvedWage` and
`agentUtility_curvedWage` are public in `CurvedContracts.Prelims.Reduction`. This file does not
import it and does not restate them publicly (the two files must be importable together); it
proves the copies it needs as private lemmas with primed names.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology

namespace CurvedContracts

variable {A O : Type*}

/-! ## Expectations of `φ_λ` and of exponentials -/

/-- `E_p[φ_λ(u)] = (E_p[e^{λu}] − 1)/λ` for `λ ≠ 0`. -/
theorem expectedUtility_curvedTransform {X : Type*} [Fintype X] {lam : ℝ} (h : lam ≠ 0)
    (u : X → ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (fun x => curvedTransform lam (u x)) p =
      (expectedUtility (fun x => Real.exp (lam * u x)) p - 1) / lam := by
  have h1 := p.total_of_fintype
  simp only [expectedUtility, curvedTransform_of_ne h]
  rw [eq_div_iff h, Finset.sum_mul]
  calc ∑ x, p.weights x * ((Real.exp (lam * u x) - 1) / lam) * lam
      = ∑ x, (p.weights x * Real.exp (lam * u x) - p.weights x) :=
        Finset.sum_congr rfl fun _ _ => by field_simp
    _ = _ := by rw [Finset.sum_sub_distrib, h1]

/-- Some outcome has positive probability. -/
theorem exists_weights_pos {X : Type*} [Fintype X] (p : StdSimplex ℝ X) :
    ∃ x, 0 < p.weights x := by
  by_contra! h
  have h1 := p.total_of_fintype
  have : ∑ x, p.weights x ≤ 0 := Finset.sum_nonpos fun x _ => h x
  linarith

/-- `E_p[e^{u}] > 0`. -/
theorem expectedUtility_exp_pos {X : Type*} [Fintype X] (u : X → ℝ) (p : StdSimplex ℝ X) :
    0 < expectedUtility (fun x => Real.exp (u x)) p := by
  obtain ⟨x, hx⟩ := exists_weights_pos p
  exact Finset.sum_pos' (fun i _ => mul_nonneg (p.nonneg i) (Real.exp_pos _).le)
    ⟨x, Finset.mem_univ x, mul_pos hx (Real.exp_pos _)⟩

/-! ## The expected transfer `Φ_a(λ)` and the `mgf` -/

section Transfer

variable [Fintype O] (M : Model A O)

/-- The curved contract pays `α Φ_a(λ)` (private copy; public in `Prelims.Reduction`). -/
private theorem payment_curvedWage' (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a := by
  simp only [Model.payment, expectedUtility, curvedWage, expTransfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem agentUtility_curvedWage' (α lam : ℝ) (a : A) :
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage']

/-- `Φ_a(0) = R_a` (private copy; public in `Prelims.Reduction`). -/
private theorem expTransfer_zero' (a : A) : expTransfer M 0 a = expReward M a := by
  simp [expTransfer, expReward, curvedTransform_zero_left]

/-- `Φ_a` as a finite sum. -/
theorem expTransfer_eq_sum (lam : ℝ) (a : A) :
    expTransfer M lam a = ∑ j, (M.law a).weights j * curvedTransform lam (M.reward j) := rfl

/-- `M_a` as a finite sum. -/
theorem mgf_eq_sum (lam : ℝ) (a : A) :
    mgf M lam a = ∑ j, (M.law a).weights j * Real.exp (lam * M.reward j) := rfl

/-- main.tex §1: `Φ_a(λ) = (M_a(λ) − 1)/λ` for `λ ≠ 0`. -/
theorem expTransfer_eq_mgf {lam : ℝ} (h : lam ≠ 0) (a : A) :
    expTransfer M lam a = (mgf M lam a - 1) / lam :=
  expectedUtility_curvedTransform h M.reward (M.law a)

/-- `M_a(0) = 1`. -/
theorem mgf_zero (a : A) : mgf M 0 a = 1 := by
  simpa [mgf] using M.payment_const 1 a

/-- `M_a(λ) > 0`. -/
theorem mgf_pos (lam : ℝ) (a : A) : 0 < mgf M lam a :=
  expectedUtility_exp_pos (fun j => lam * M.reward j) (M.law a)

/-- `μ_{a,0} = 1`. -/
theorem moment_zero (a : A) : moment M 0 a = 1 := by
  simpa [moment] using M.payment_const 1 a

/-- `μ_{a,1} = R_a`. -/
theorem moment_one (a : A) : moment M 1 a = expReward M a := by
  simp [moment, expReward]

/-- `κ_a(0) = R_a`. -/
theorem certaintyEquiv_zero (a : A) : certaintyEquiv M 0 a = expReward M a := by
  simp [certaintyEquiv]

/-- Remark 8: `Φ_a(λ) = φ_λ(κ_a(λ))`. -/
theorem expTransfer_eq_curvedTransform_certaintyEquiv (lam : ℝ) (a : A) :
    expTransfer M lam a = curvedTransform lam (certaintyEquiv M lam a) := by
  by_cases h : lam = 0
  · subst h; rw [certaintyEquiv_zero, curvedTransform_zero_left, expTransfer_zero']
  · simp only [certaintyEquiv, h, ↓reduceIte]
    rw [expTransfer_eq_mgf M h, curvedTransform_of_ne h, mul_div_cancel₀ _ h,
      Real.exp_log (mgf_pos M lam a)]

/-! ### `λ`-derivatives -/

/-- `Φ_a^{(k)}(λ) = E_{j∼F_a}[∫_0^{x_j} s^k e^{λs} ds]`: the `k`-th `λ`-derivative of `Φ_a`
(`iteratedDeriv_expTransfer`). -/
noncomputable def transferDeriv (k : ℕ) (lam : ℝ) (a : A) : ℝ :=
  M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, s ^ k * Real.exp (lam * s)) a

/-- `Φ_a^{(0)} = Φ_a`. -/
theorem transferDeriv_zero (lam : ℝ) (a : A) : transferDeriv M 0 lam a = expTransfer M lam a := by
  simp [transferDeriv, expTransfer, curvedTransform_eq_integral]

/-- `(Φ_a^{(k)})' = Φ_a^{(k+1)}`. -/
theorem hasDerivAt_transferDeriv (k : ℕ) (lam : ℝ) (a : A) :
    HasDerivAt (fun l => transferDeriv M k l a) (transferDeriv M (k + 1) lam a) lam := by
  simp only [transferDeriv, Model.payment, expectedUtility]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_integral_pow_mul_exp k _ lam).const_mul _

/-- `Φ_a^{(k)}` is differentiable in `λ`. -/
theorem differentiable_transferDeriv (k : ℕ) (a : A) :
    Differentiable ℝ fun l => transferDeriv M k l a :=
  fun lam => (hasDerivAt_transferDeriv M k lam a).differentiableAt

/-- `deriv Φ_a^{(k)} = Φ_a^{(k+1)}`. -/
theorem deriv_transferDeriv (k : ℕ) (a : A) :
    deriv (fun l => transferDeriv M k l a) = fun lam => transferDeriv M (k + 1) lam a :=
  funext fun lam => (hasDerivAt_transferDeriv M k lam a).deriv

/-- The iterated `λ`-derivatives of `Φ_a` (Prop 7(a)): `∂^k_λ Φ_a = Φ_a^{(k)}`. -/
theorem iteratedDeriv_expTransfer (k : ℕ) (a : A) :
    iteratedDeriv k (fun l => expTransfer M l a) = fun lam => transferDeriv M k lam a := by
  induction k with
  | zero => funext lam; simp [transferDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact deriv_transferDeriv M k a

/-- `Φ_a'(λ) = Φ_a^{(1)}(λ)`. -/
theorem hasDerivAt_expTransfer (lam : ℝ) (a : A) :
    HasDerivAt (fun l => expTransfer M l a) (transferDeriv M 1 lam a) lam := by
  have h := hasDerivAt_transferDeriv M 0 lam a
  simp only [transferDeriv_zero] at h
  exact h

/-- `deriv Φ_a = Φ_a^{(1)}`. -/
theorem deriv_expTransfer (a : A) :
    deriv (fun l => expTransfer M l a) = fun lam => transferDeriv M 1 lam a :=
  funext fun lam => (hasDerivAt_expTransfer M lam a).deriv

/-- `Φ_a^{(k)}(0) = μ_{a,k+1}/(k+1)`. -/
theorem transferDeriv_zero_lam (k : ℕ) (a : A) :
    transferDeriv M k 0 a = moment M (k + 1) a / (k + 1) := by
  simp only [transferDeriv, moment, Model.payment, expectedUtility, zero_mul, Real.exp_zero,
    mul_one, integral_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **P-D0**: `Φ_a'(0) = μ_{a,2}/2`. -/
theorem hasDerivAt_expTransfer_zero (a : A) :
    HasDerivAt (fun l => expTransfer M l a) (moment M 2 a / 2) 0 := by
  have h := hasDerivAt_expTransfer M 0 a
  rw [transferDeriv_zero_lam] at h
  convert h using 2
  norm_num

/-- `Φ_a^{(k)}(λ) ≥ 0` for nonnegative rewards. -/
theorem transferDeriv_nonneg (hr : ∀ j, 0 ≤ M.reward j) (k : ℕ) (lam : ℝ) (a : A) :
    0 ≤ transferDeriv M k lam a :=
  Finset.sum_nonneg fun j _ => mul_nonneg ((M.law a).nonneg j)
    (intervalIntegral.integral_nonneg (hr j) fun _ hs =>
      mul_nonneg (pow_nonneg hs.1 k) (Real.exp_pos _).le)

/-- If `R_a > 0`, some outcome has positive probability and positive reward. -/
theorem exists_weights_pos_reward_pos {a : A} (hR : 0 < expReward M a) :
    ∃ j, 0 < (M.law a).weights j ∧ 0 < M.reward j := by
  by_contra! h
  have : expReward M a ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    rcases ((M.law a).weights_nonneg j).lt_or_eq with hw | hw
    · exact mul_nonpos_of_nonneg_of_nonpos hw.le (h j hw)
    · rw [← hw, zero_mul]
  linarith

/-- `Φ_a^{(k)}(λ) > 0` for nonnegative rewards and `R_a > 0`. -/
theorem transferDeriv_pos (hr : ∀ j, 0 ≤ M.reward j) {a : A} (hR : 0 < expReward M a) (k : ℕ)
    (lam : ℝ) : 0 < transferDeriv M k lam a := by
  obtain ⟨j, hw, hx⟩ := exists_weights_pos_reward_pos M hR
  exact Finset.sum_pos' (fun i _ => mul_nonneg ((M.law a).nonneg i)
      (intervalIntegral.integral_nonneg (hr i) fun _ hs =>
        mul_nonneg (pow_nonneg hs.1 k) (Real.exp_pos _).le))
    ⟨j, Finset.mem_univ j, mul_pos hw (integral_pow_mul_exp_pos k hx lam)⟩

/-! ### Positivity, monotonicity and convexity in `λ` (F1–F4) -/

/-- **F1**: `Φ_a(λ) > 0` for nonnegative rewards and `R_a > 0`. -/
theorem expTransfer_pos (hr : ∀ j, 0 ≤ M.reward j) {a : A} (hR : 0 < expReward M a) (lam : ℝ) :
    0 < expTransfer M lam a := by
  rw [← transferDeriv_zero]; exact transferDeriv_pos M hr hR 0 lam

/-- `λ ↦ Φ_a(λ)` is differentiable. -/
theorem differentiable_expTransfer_lam (a : A) : Differentiable ℝ fun l => expTransfer M l a :=
  fun lam => (hasDerivAt_expTransfer M lam a).differentiableAt

/-- **F3**: `λ ↦ Φ_a(λ)` is strictly increasing for nonnegative rewards and `R_a > 0`. -/
theorem strictMono_expTransfer (hr : ∀ j, 0 ≤ M.reward j) {a : A} (hR : 0 < expReward M a) :
    StrictMono fun l => expTransfer M l a :=
  strictMono_of_deriv_pos fun lam => by
    rw [deriv_expTransfer]; exact transferDeriv_pos M hr hR 1 lam

/-- **F3** (Sec4Reduction's name). -/
theorem expTransfer_strictMono_lam (hr : ∀ j, 0 ≤ M.reward j) {a : A} (hR : 0 < expReward M a) :
    StrictMono fun l => expTransfer M l a :=
  strictMono_expTransfer M hr hR

/-- **F4**: `λ ↦ Φ_a(λ)` is monotone for nonnegative rewards. -/
theorem monotone_expTransfer (hr : ∀ j, 0 ≤ M.reward j) (a : A) :
    Monotone fun l => expTransfer M l a :=
  monotone_of_deriv_nonneg (differentiable_expTransfer_lam M a) fun lam => by
    rw [deriv_expTransfer]; exact transferDeriv_nonneg M hr 1 lam a

/-- **F4** (Sec4Reduction's name). -/
theorem expTransfer_monotone_lam (hr : ∀ j, 0 ≤ M.reward j) (a : A) :
    Monotone fun l => expTransfer M l a :=
  monotone_expTransfer M hr a

/-- `λ ↦ Φ_a^{(1)}(λ)` is monotone for nonnegative rewards. -/
theorem monotone_transferDeriv_one (hr : ∀ j, 0 ≤ M.reward j) (a : A) :
    Monotone fun l => transferDeriv M 1 l a :=
  monotone_of_deriv_nonneg (differentiable_transferDeriv M 1 a) fun lam => by
    rw [deriv_transferDeriv]; exact transferDeriv_nonneg M hr 2 lam a

/-- `λ ↦ Φ_a(λ)` is convex for nonnegative rewards. -/
theorem convexOn_expTransfer (hr : ∀ j, 0 ≤ M.reward j) (a : A) :
    ConvexOn ℝ Set.univ fun l => expTransfer M l a := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (differentiable_expTransfer_lam M a).continuous.continuousOn
    (differentiable_expTransfer_lam M a).differentiableOn ?_
  rw [deriv_expTransfer]
  exact (monotone_transferDeriv_one M hr a).monotoneOn _

/-- `λ ↦ Φ_a(λ)` is strictly convex for nonnegative rewards and `R_a > 0`. -/
theorem strictConvexOn_expTransfer (hr : ∀ j, 0 ≤ M.reward j) {a : A}
    (hR : 0 < expReward M a) : StrictConvexOn ℝ Set.univ fun l => expTransfer M l a := by
  refine StrictMono.strictConvexOn_univ_of_deriv
    (differentiable_expTransfer_lam M a).continuous ?_
  rw [deriv_expTransfer]
  exact strictMono_of_deriv_pos fun lam => by
    rw [deriv_transferDeriv]; exact transferDeriv_pos M hr hR 2 lam

/-- The power series `Φ_a(λ) = ∑_k μ_{a,k+1} λ^k/(k+1)!`. -/
theorem hasSum_expTransfer (lam : ℝ) (a : A) :
    HasSum (fun k : ℕ => moment M (k + 1) a / (k + 1).factorial * lam ^ k)
      (expTransfer M lam a) := by
  have h := hasSum_sum (s := Finset.univ) fun j _ =>
    (hasSum_curvedTransform lam (M.reward j)).mul_left ((M.law a).weights j)
  rw [expTransfer_eq_sum]
  convert h using 1
  funext k
  simp only [moment, Model.payment, expectedUtility, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Comparison with `R_a` (F5) -/

/-- **F5**: `R_a ≤ Φ_a(λ)` for `λ ≥ 0` (any rewards). -/
theorem expReward_le_expTransfer {lam : ℝ} (hl : 0 ≤ lam) (a : A) :
    expReward M a ≤ expTransfer M lam a :=
  payment_mono M (fun j => le_curvedTransform_of_nonneg hl (M.reward j)) a

/-- `Φ_a(λ) ≤ R_a` for `λ ≤ 0` (any rewards). -/
theorem expTransfer_le_expReward {lam : ℝ} (hl : lam ≤ 0) (a : A) :
    expTransfer M lam a ≤ expReward M a :=
  payment_mono M (fun j => curvedTransform_le_self_of_nonpos hl (M.reward j)) a

/-- **F5**, strict: `Φ_a(λ) < R_a` for `λ < 0` and `R_a > 0` (any rewards). -/
theorem expTransfer_lt_expReward {lam : ℝ} (hl : lam < 0) {a : A} (hR : 0 < expReward M a) :
    expTransfer M lam a < expReward M a := by
  obtain ⟨j, hw, hx⟩ := exists_weights_pos_reward_pos M hR
  exact Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (curvedTransform_le_self_of_nonpos hl.le _)
      ((M.law a).nonneg i))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (curvedTransform_lt_self hl hx.ne') hw⟩

/-- `R_a < Φ_a(λ)` for `λ > 0` and `R_a > 0` (any rewards). -/
theorem expReward_lt_expTransfer {lam : ℝ} (hl : 0 < lam) {a : A} (hR : 0 < expReward M a) :
    expReward M a < expTransfer M lam a := by
  obtain ⟨j, hw, hx⟩ := exists_weights_pos_reward_pos M hR
  exact Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (le_curvedTransform_of_nonneg hl.le _)
      ((M.law a).nonneg i))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (lt_curvedTransform_self hl hx.ne') hw⟩

/-! ### Analyticity and continuity in `λ` (F6) -/

/-- **F6**: `λ ↦ Φ_a(λ)` is analytic at every point. -/
theorem analyticAt_expTransfer (a : A) (l₀ : ℝ) :
    AnalyticAt ℝ (fun l => expTransfer M l a) l₀ := by
  simp only [expTransfer, Model.payment, expectedUtility]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (analyticAt_curvedTransform _ _)

/-- `λ ↦ Φ_a(λ)` is analytic on `ℝ`. -/
theorem analyticOnNhd_expTransfer (a : A) :
    AnalyticOnNhd ℝ (fun l => expTransfer M l a) Set.univ :=
  fun l₀ _ => analyticAt_expTransfer M a l₀

/-- **F6**: `λ ↦ Φ_a(λ)` is continuous. -/
theorem continuous_expTransfer_lam (a : A) : Continuous fun l => expTransfer M l a :=
  (differentiable_expTransfer_lam M a).continuous

/-- `λ ↦ Φ_a(λ)` is continuous (bpC's name). -/
theorem continuous_expTransfer (a : A) : Continuous fun l => expTransfer M l a :=
  continuous_expTransfer_lam M a

/-- `Φ_a(λ) → R_a` as `λ → 0`. -/
theorem tendsto_expTransfer_zero (a : A) :
    Tendsto (fun l => expTransfer M l a) (𝓝 0) (𝓝 (expReward M a)) := by
  simpa [expTransfer_zero'] using (continuous_expTransfer_lam M a).tendsto 0

/-- `λ ↦ M_a(λ)` is continuous. -/
theorem continuous_mgf_lam (a : A) : Continuous fun l => mgf M l a := by
  simp only [mgf, Model.payment, expectedUtility]
  fun_prop

/-! ### Deterministic technologies (F7) -/

variable {M}

/-- **F7**: under a deterministic technology, `E_a[f(x)] = f(y_a)`. -/
theorem payment_comp_reward_of_isDeterministic {y : A → ℝ} (h : IsDeterministic M y)
    (f : ℝ → ℝ) (a : A) : M.payment (fun j => f (M.reward j)) a = f (y a) := by
  have : ∀ j, (M.law a).weights j * f (M.reward j) = (M.law a).weights j * f (y a) := by
    intro j
    by_cases hj : (M.law a).weights j = 0
    · rw [hj, zero_mul, zero_mul]
    · rw [h a j hj]
  simp only [Model.payment, expectedUtility, this, ← Finset.sum_mul,
    (M.law a).total_of_fintype, one_mul]

/-- **F7**: `Φ_a(λ) = φ_λ(y_a)` under a deterministic technology. -/
theorem expTransfer_of_isDeterministic {y : A → ℝ} (h : IsDeterministic M y) (lam : ℝ) (a : A) :
    expTransfer M lam a = curvedTransform lam (y a) :=
  payment_comp_reward_of_isDeterministic h _ a

/-- `R_a = y_a` under a deterministic technology. -/
theorem expReward_of_isDeterministic {y : A → ℝ} (h : IsDeterministic M y) (a : A) :
    expReward M a = y a :=
  payment_comp_reward_of_isDeterministic h id a

/-- `M_a(λ) = e^{λ y_a}` under a deterministic technology. -/
theorem mgf_of_isDeterministic {y : A → ℝ} (h : IsDeterministic M y) (lam : ℝ) (a : A) :
    mgf M lam a = Real.exp (lam * y a) :=
  payment_comp_reward_of_isDeterministic h (fun x => Real.exp (lam * x)) a

/-- **F7**: the deterministic rewards are nonnegative if the rewards are. -/
theorem nonneg_of_isDeterministic {y : A → ℝ} (h : IsDeterministic M y)
    (hr : ∀ j, 0 ≤ M.reward j) (a : A) : 0 ≤ y a := by
  obtain ⟨j, hj⟩ := exists_weights_pos (M.law a)
  rw [← h a j hj.ne']; exact hr j

end Transfer

/-! ## Survival functions -/

section Survival

variable [Fintype O] (M : Model A O)

/-- `S_a(s) ≥ 0`. -/
theorem survival_nonneg (a : A) (s : ℝ) : 0 ≤ survival M a s :=
  Finset.sum_nonneg fun j _ => (M.law a).weights_nonneg j

/-- `S_a(s) ≤ 1`. -/
theorem survival_le_one (a : A) (s : ℝ) : survival M a s ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun j _ _ => (M.law a).weights_nonneg j).trans_eq (M.law a).total_of_fintype

/-- `S_a` is antitone. -/
theorem antitone_survival (a : A) : Antitone (survival M a) := fun _ _ hst =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ h => hst.trans_lt h)
    fun j _ _ => (M.law a).weights_nonneg j

/-- `S_a(s) = 1` below every reward. -/
theorem survival_eq_one_of_lt {s : ℝ} (hs : ∀ j, s < M.reward j) (a : A) :
    survival M a s = 1 := by
  rw [survival, Finset.filter_true_of_mem fun j _ => hs j]
  exact (M.law a).total_of_fintype

/-- `S_a(s) = 0` above every reward. -/
theorem survival_eq_zero_of_le {s : ℝ} (hs : ∀ j, M.reward j ≤ s) (a : A) :
    survival M a s = 0 := by
  rw [survival, Finset.filter_false_of_mem fun j _ => not_lt.2 (hs j), Finset.sum_empty]

/-- `S_a(s) = 1` for `s < 0`, with nonnegative rewards. -/
theorem survival_of_neg (hr : ∀ j, 0 ≤ M.reward j) (a : A) {s : ℝ} (hs : s < 0) :
    survival M a s = 1 :=
  survival_eq_one_of_lt M (fun j => hs.trans_le (hr j)) a

end Survival

/-! ## Layer cake and first-order dominance -/

section LayerCake

variable [Fintype O] (M : Model A O)

/-- `h(s) S_a(s)` as a finite sum of indicators. -/
private theorem mul_survival_eq_sum (h : ℝ → ℝ) (a : A) (s : ℝ) :
    h s * survival M a s =
      ∑ j, (M.law a).weights j * (Set.Iio (M.reward j)).indicator h s := by
  rw [survival, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : s < M.reward j <;> simp [Set.indicator, hs, mul_comm]

private theorem integrableOn_indicator_term {h : ℝ → ℝ} (hh : Continuous h) (m c w : ℝ) :
    MeasureTheory.IntegrableOn (fun s => w * (Set.Iio c).indicator h s) (Set.Ioi m) := by
  refine MeasureTheory.Integrable.const_mul ?_ _
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Iio, MeasureTheory.IntegrableOn,
    MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
  exact (hh.integrableOn_Icc (a := m) (b := c)).mono_set
    (fun s hs => ⟨le_of_lt hs.2, le_of_lt hs.1⟩)

/-- `s ↦ h(s) S_a(s)` is integrable on `(m, ∞)` for continuous `h` (any `m`, any rewards). -/
theorem integrableOn_mul_survival_Ioi {h : ℝ → ℝ} (hh : Continuous h) (a : A) (m : ℝ) :
    MeasureTheory.IntegrableOn (fun s => h s * survival M a s) (Set.Ioi m) := by
  have e : (fun s => h s * survival M a s) =
      fun s => ∑ j, (M.law a).weights j * (Set.Iio (M.reward j)).indicator h s :=
    funext (mul_survival_eq_sum M h a)
  rw [e]
  exact MeasureTheory.integrable_finsetSum _ fun j _ =>
    integrableOn_indicator_term hh m (M.reward j) ((M.law a).weights j)

/-- `s ↦ h(s) S_a(s)` is integrable on `(0, ∞)` for continuous `h`. -/
theorem integrableOn_mul_survival {h : ℝ → ℝ} (hh : Continuous h) (a : A) :
    MeasureTheory.IntegrableOn (fun s => h s * survival M a s) (Set.Ioi 0) :=
  integrableOn_mul_survival_Ioi M hh a 0

/-- **Layer cake** with base point `m` below every reward:
`E_a[∫_m^{x} h] = ∫_{(m, ∞)} h(s) S_a(s) ds`. -/
theorem payment_integral_eq_setIntegral_survival_of_le {m : ℝ} (hm : ∀ j, m ≤ M.reward j)
    {h : ℝ → ℝ} (hh : Continuous h) (a : A) :
    M.payment (fun j => ∫ s in m..M.reward j, h s) a =
      ∫ s in Set.Ioi m, h s * survival M a s := by
  simp_rw [mul_survival_eq_sum M h a]
  rw [MeasureTheory.integral_finsetSum _ fun j _ =>
    integrableOn_indicator_term hh m (M.reward j) ((M.law a).weights j)]
  simp only [Model.payment, expectedUtility]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Iio,
    Set.Ioi_inter_Iio, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hm j)]

/-- **Layer cake** (nonnegative rewards): `E_a[∫_0^{x} h] = ∫_{(0, ∞)} h(s) S_a(s) ds`. -/
theorem payment_integral_eq_setIntegral_survival (hr : ∀ j, 0 ≤ M.reward j) {h : ℝ → ℝ}
    (hh : Continuous h) (a : A) :
    M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, h s) a =
      ∫ s in Set.Ioi (0 : ℝ), h s * survival M a s :=
  payment_integral_eq_setIntegral_survival_of_le M hr hh a

/-- `φ_λ(x) − φ_λ(m) = ∫_m^x e^{λs} ds`. -/
private theorem curvedTransform_sub_eq_integral (lam m x : ℝ) :
    curvedTransform lam x - curvedTransform lam m = ∫ s in m..x, Real.exp (lam * s) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_curvedTransform lam s)
    ((by fun_prop : Continuous fun s => Real.exp (lam * s)).intervalIntegrable _ _)).symm

/-- `Φ_a(λ) = φ_λ(m) + ∫_{(m, ∞)} e^{λs} S_a(s) ds` for `m` below every reward. -/
theorem expTransfer_eq_add_setIntegral_survival {m : ℝ} (hm : ∀ j, m ≤ M.reward j) (lam : ℝ)
    (a : A) : expTransfer M lam a =
      curvedTransform lam m + ∫ s in Set.Ioi m, Real.exp (lam * s) * survival M a s := by
  rw [← payment_integral_eq_setIntegral_survival_of_le M hm (by fun_prop) a]
  simp_rw [← curvedTransform_sub_eq_integral]
  simp only [expTransfer, Model.payment, expectedUtility, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, (M.law a).total_of_fintype, one_mul]
  ring

/-- `Φ_a(λ) = ∫_{(0, ∞)} e^{λs} S_a(s) ds` for nonnegative rewards. -/
theorem expTransfer_eq_setIntegral_survival (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) (a : A) :
    expTransfer M lam a = ∫ s in Set.Ioi (0 : ℝ), Real.exp (lam * s) * survival M a s := by
  rw [expTransfer_eq_add_setIntegral_survival M hr, curvedTransform_zero_right, zero_add]

/-- `Φ_a^{(k)}(λ) = ∫_{(0, ∞)} s^k e^{λs} S_a(s) ds` for nonnegative rewards. -/
theorem transferDeriv_eq_setIntegral_survival (hr : ∀ j, 0 ≤ M.reward j) (k : ℕ) (lam : ℝ)
    (a : A) : transferDeriv M k lam a =
      ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (lam * s) * survival M a s :=
  payment_integral_eq_setIntegral_survival M hr (by fun_prop) a

variable {M}

/-- First-order dominance compares `E[∫_m^{x} h]` for `h ≥ 0` on `(m, ∞)`, `m` below every
reward. -/
theorem payment_integral_mono_of_rewardDominates_of_le {m : ℝ} (hm : ∀ j, m ≤ M.reward j)
    {i k : A} (hd : RewardDominates M i k) {h : ℝ → ℝ} (hh : Continuous h)
    (h0 : ∀ s, m < s → 0 ≤ h s) :
    M.payment (fun j => ∫ s in m..M.reward j, h s) k ≤
      M.payment (fun j => ∫ s in m..M.reward j, h s) i := by
  rw [payment_integral_eq_setIntegral_survival_of_le M hm hh,
    payment_integral_eq_setIntegral_survival_of_le M hm hh]
  exact MeasureTheory.setIntegral_mono_on (integrableOn_mul_survival_Ioi M hh k m)
    (integrableOn_mul_survival_Ioi M hh i m) measurableSet_Ioi
    fun s hs => mul_le_mul_of_nonneg_left (hd s) (h0 s hs)

/-- First-order dominance compares `E[∫_0^{x} h]` for `h ≥ 0` on `(0, ∞)` (nonnegative
rewards; PropOrders' key lemma). -/
theorem payment_integral_mono_of_rewardDominates (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (hd : RewardDominates M i k) {h : ℝ → ℝ} (hh : Continuous h)
    (h0 : ∀ s, 0 < s → 0 ≤ h s) :
    M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, h s) k ≤
      M.payment (fun j => ∫ s in (0 : ℝ)..M.reward j, h s) i :=
  payment_integral_mono_of_rewardDominates_of_le hr hd hh h0

/-- `Φ^{(n)}` is monotone under first-order dominance (nonnegative rewards). -/
theorem transferDeriv_le_of_rewardDominates (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (hd : RewardDominates M i k) (n : ℕ) (lam : ℝ) :
    transferDeriv M n lam k ≤ transferDeriv M n lam i :=
  payment_integral_mono_of_rewardDominates hr hd (by fun_prop)
    fun s hs => mul_nonneg (pow_nonneg hs.le n) (Real.exp_pos _).le

private theorem exists_le_reward : ∃ m, ∀ j, m ≤ M.reward j := by
  obtain ⟨m, hm⟩ := Finite.bddBelow_range M.reward
  exact ⟨m, fun j => hm ⟨j, rfl⟩⟩

/-- **O3**: first-order dominance orders the expected transfers, `Φ_k(λ) ≤ Φ_i(λ)` (any
rewards). -/
theorem expTransfer_le_of_rewardDominates {i k : A} (h : RewardDominates M i k) (lam : ℝ) :
    expTransfer M lam k ≤ expTransfer M lam i := by
  obtain ⟨m, hm⟩ := exists_le_reward (M := M)
  rw [expTransfer_eq_add_setIntegral_survival M hm, expTransfer_eq_add_setIntegral_survival M hm]
  refine (add_le_add_iff_left _).2 (MeasureTheory.setIntegral_mono_on
    (integrableOn_mul_survival_Ioi M (h := fun s => Real.exp (lam * s)) (by fun_prop) k m)
    (integrableOn_mul_survival_Ioi M (h := fun s => Real.exp (lam * s)) (by fun_prop) i m)
    measurableSet_Ioi fun s _ => mul_le_mul_of_nonneg_left (h s) (Real.exp_pos _).le)

/-- **O3**, strict: first-order dominance with different reward laws gives `Φ_k(λ) < Φ_i(λ)`
(any rewards). -/
theorem expTransfer_lt_of_rewardDominates {i k : A} (h : RewardDominates M i k)
    (hne : RewardLawsDiffer M i k) (lam : ℝ) : expTransfer M lam k < expTransfer M lam i := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hlt : survival M k s₀ < survival M i s₀ := lt_of_le_of_ne (h s₀) (Ne.symm hs₀)
  obtain ⟨m₀, hm₀⟩ := exists_le_reward (M := M)
  set m := min m₀ (s₀ - 1) with hmdef
  have hm : ∀ j, m ≤ M.reward j := fun j => (min_le_left _ _).trans (hm₀ j)
  have hms : m < s₀ := (min_le_right _ _).trans_lt (by linarith)
  -- the survival functions are constant just to the right of `s₀`
  have hev : ∀ᶠ s in 𝓝[>] s₀, ∀ j, s₀ < M.reward j → s < M.reward j := by
    rw [eventually_all]
    intro j
    by_cases hj : s₀ < M.reward j
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hj)).mono
        fun s hs _ => hs
    · exact Eventually.of_forall fun _ h' => absurd h' hj
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hconst : ∀ b, ∀ s ∈ Set.Ioo s₀ u, survival M b s = survival M b s₀ := by
    intro b s hs
    simp only [survival]
    refine Finset.sum_congr (Finset.filter_congr fun j _ => ⟨fun hsj => hs.1.trans hsj,
      fun hj => hsub hs j hj⟩) fun _ _ => rfl
  rw [expTransfer_eq_add_setIntegral_survival M hm, expTransfer_eq_add_setIntegral_survival M hm]
  refine (add_lt_add_iff_left _).2 ?_
  have hik := integrableOn_mul_survival_Ioi M (h := fun s => Real.exp (lam * s))
    (by fun_prop) k m
  have hii := integrableOn_mul_survival_Ioi M (h := fun s => Real.exp (lam * s))
    (by fun_prop) i m
  rw [← sub_pos, ← MeasureTheory.integral_sub hii hik,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun s => sub_nonneg.2
        (mul_le_mul_of_nonneg_left (h s) (Real.exp_pos _).le)) (hii.sub hik)]
  calc (0 : ENNReal) < MeasureTheory.volume (Set.Ioo s₀ u) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hu)
    _ ≤ _ := MeasureTheory.measure_mono fun s hs => by
        refine ⟨?_, hms.trans hs.1⟩
        rw [Function.mem_support, hconst i s hs, hconst k s hs, ← mul_sub]
        exact (mul_pos (Real.exp_pos _) (sub_pos.2 hlt)).ne'

end LayerCake

/-! ## Cauchy–Schwarz and log-convexity -/

/-- Cauchy–Schwarz by the discriminant: a nonnegative quadratic has `b² ≤ a c`. -/
theorem sq_le_mul_of_quadratic_nonneg {a b c : ℝ} (h : ∀ t, 0 ≤ a * (t * t) + 2 * b * t + c) :
    b ^ 2 ≤ a * c := by
  have := discrim_le_zero h
  simp only [discrim] at this
  nlinarith

/-- **Generic log-convexity**: if `f > 0` and `f'² ≤ f f''`, then `log f` is convex and `f'/f`
is monotone. -/
theorem convexOn_log_of_sq_deriv_le {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hpos : ∀ x, 0 < f x)
    (hcs : ∀ x, f' x ^ 2 ≤ f x * f'' x) :
    ConvexOn ℝ Set.univ (fun x => Real.log (f x)) ∧ Monotone (fun x => f' x / f x) := by
  have hg : ∀ x, HasDerivAt (fun y => f' y / f y) ((f'' x * f x - f' x * f' x) / f x ^ 2) x :=
    fun x => (hf' x).div (hf x) (hpos x).ne'
  have hmono : Monotone (fun x => f' x / f x) :=
    monotone_of_deriv_nonneg (fun x => (hg x).differentiableAt) fun x => by
      rw [(hg x).deriv]
      exact div_nonneg (by nlinarith [hcs x]) (sq_nonneg _)
  refine ⟨?_, hmono⟩
  have hl : ∀ x, HasDerivAt (fun y => Real.log (f y)) (f' x / f x) x :=
    fun x => (hf x).log (hpos x).ne'
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.2 fun x => (hl x).continuousAt).continuousOn
    (fun x _ => (hl x).differentiableAt.differentiableWithinAt) ?_
  have : deriv (fun y => Real.log (f y)) = fun x => f' x / f x := funext fun x => (hl x).deriv
  rw [this]
  exact hmono.monotoneOn _

section LogConvex

variable [Fintype O] (M : Model A O)

/-- **Cauchy–Schwarz** (nonnegative rewards): `(Φ_a')² ≤ Φ_a Φ_a''`, i.e.
`(Φ^{(1)})² ≤ Φ^{(0)} Φ^{(2)}`. -/
theorem transferDeriv_sq_le (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) (a : A) :
    transferDeriv M 1 lam a ^ 2 ≤ transferDeriv M 0 lam a * transferDeriv M 2 lam a := by
  refine sq_le_mul_of_quadratic_nonneg fun t => ?_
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
  have : transferDeriv M 0 lam a * (t * t) + 2 * transferDeriv M 1 lam a * t +
      transferDeriv M 2 lam a = ∑ j, (M.law a).weights j *
        ((t * t) * (∫ s in (0 : ℝ)..M.reward j, s ^ 0 * Real.exp (lam * s)) +
        (2 * t) * (∫ s in (0 : ℝ)..M.reward j, s ^ 1 * Real.exp (lam * s)) +
        ∫ s in (0 : ℝ)..M.reward j, s ^ 2 * Real.exp (lam * s)) := by
    simp only [transferDeriv, Model.payment, expectedUtility]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact Finset.sum_nonneg fun j _ => mul_nonneg ((M.law a).nonneg j) (hj j)

/-- `λ ↦ log Φ_a(λ)` is convex (nonnegative rewards, `R_a > 0`). -/
theorem convexOn_log_expTransfer (hr : ∀ j, 0 ≤ M.reward j) {a : A} (hR : 0 < expReward M a) :
    ConvexOn ℝ Set.univ fun l => Real.log (expTransfer M l a) :=
  (convexOn_log_of_sq_deriv_le (fun x => hasDerivAt_expTransfer M x a)
    (fun x => hasDerivAt_transferDeriv M 1 x a) (fun x => expTransfer_pos M hr hR x)
    fun x => transferDeriv_zero M x a ▸ transferDeriv_sq_le M hr x a).1

/-- The curvature elasticity `η_a = Φ_a'/Φ_a` is monotone (nonnegative rewards, `R_a > 0`). -/
theorem monotone_curvatureElasticity (hr : ∀ j, 0 ≤ M.reward j) {a : A}
    (hR : 0 < expReward M a) : Monotone fun l => curvatureElasticity M l a := by
  have h := (convexOn_log_of_sq_deriv_le (fun x => hasDerivAt_expTransfer M x a)
    (fun x => hasDerivAt_transferDeriv M 1 x a) (fun x => expTransfer_pos M hr hR x)
    fun x => transferDeriv_zero M x a ▸ transferDeriv_sq_le M hr x a).2
  simpa only [curvatureElasticity, deriv_expTransfer] using h

/-- `λ`-derivatives of the moment-weighted `mgf`:
`∂_λ E[x^k e^{λx}] = E[x^{k+1} e^{λx}]`. -/
theorem hasDerivAt_mgfDeriv (k : ℕ) (lam : ℝ) (a : A) :
    HasDerivAt (fun l => M.payment (fun j => M.reward j ^ k * Real.exp (l * M.reward j)) a)
      (M.payment (fun j => M.reward j ^ (k + 1) * Real.exp (lam * M.reward j)) a) lam := by
  simp only [Model.payment, expectedUtility]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have := (((hasDerivAt_id' lam).mul_const (M.reward j)).exp.const_mul
    (M.reward j ^ k)).const_mul ((M.law a).weights j)
  convert this using 1
  ring

/-- `M_a'(λ) = E[x e^{λx}]`. -/
theorem hasDerivAt_mgf (lam : ℝ) (a : A) :
    HasDerivAt (fun l => mgf M l a)
      (M.payment (fun j => M.reward j * Real.exp (lam * M.reward j)) a) lam := by
  have h := hasDerivAt_mgfDeriv M 0 lam a
  simp only [pow_zero, one_mul, zero_add, pow_one] at h
  exact h

private theorem mgf_sq_le (lam : ℝ) (a : A) :
    M.payment (fun j => M.reward j * Real.exp (lam * M.reward j)) a ^ 2 ≤
      mgf M lam a * M.payment (fun j => M.reward j ^ 2 * Real.exp (lam * M.reward j)) a := by
  refine sq_le_mul_of_quadratic_nonneg fun t => ?_
  have : mgf M lam a * (t * t) +
      2 * M.payment (fun j => M.reward j * Real.exp (lam * M.reward j)) a * t +
      M.payment (fun j => M.reward j ^ 2 * Real.exp (lam * M.reward j)) a =
      ∑ j, (M.law a).weights j * ((M.reward j + t) ^ 2 * Real.exp (lam * M.reward j)) := by
    simp only [mgf, Model.payment, expectedUtility]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact Finset.sum_nonneg fun j _ => mul_nonneg ((M.law a).nonneg j) (by positivity)

/-- `λ ↦ log M_a(λ)` is convex (any rewards). -/
theorem convexOn_log_mgf (a : A) : ConvexOn ℝ Set.univ fun l => Real.log (mgf M l a) := by
  have h1 := hasDerivAt_mgfDeriv M 1
  simp only [pow_one] at h1
  exact (convexOn_log_of_sq_deriv_le (fun x => hasDerivAt_mgf M x a)
    (fun x => h1 x a) (fun x => mgf_pos M x a)
    fun x => mgf_sq_le M x a).1

/-- **Jensen**: `e^{λ R_a} ≤ M_a(λ)`. -/
theorem exp_mul_expReward_le_mgf (lam : ℝ) (a : A) :
    Real.exp (lam * expReward M a) ≤ mgf M lam a := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun j => (M.law a).weights j)
    (p := fun j => lam * M.reward j) (fun j _ => (M.law a).nonneg j)
    (M.law a).total_of_fintype (fun j _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [mgf_eq_sum]
  convert h using 2
  simp only [expReward, Model.payment, expectedUtility, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `R_a ≤ κ_a(λ)` for `λ > 0` (the certainty equivalent of a risk lover). -/
theorem expReward_le_certaintyEquiv {lam : ℝ} (hl : 0 < lam) (a : A) :
    expReward M a ≤ certaintyEquiv M lam a := by
  simp only [certaintyEquiv, hl.ne', ↓reduceIte]
  rw [le_div_iff₀ hl, mul_comm, ← Real.log_exp (lam * _)]
  exact Real.log_le_log (Real.exp_pos _) (exp_mul_expReward_le_mgf M lam a)

/-- `κ_a(λ) ≤ R_a` for `λ < 0`. -/
theorem certaintyEquiv_le_expReward {lam : ℝ} (hl : lam < 0) (a : A) :
    certaintyEquiv M lam a ≤ expReward M a := by
  simp only [certaintyEquiv, hl.ne, ↓reduceIte]
  rw [div_le_iff_of_neg hl, mul_comm, ← Real.log_exp (lam * _)]
  exact Real.log_le_log (Real.exp_pos _) (exp_mul_expReward_le_mgf M lam a)

end LogConvex

/-! ## Support extremes (`x̄_a, p̄_a, x̲_a, p̲_a`) -/

section Support

variable [Fintype O] (M : Model A O)

/-- The support of `F_a` is nonempty. -/
theorem support_nonempty (a : A) : {j | 0 < (M.law a).weights j}.Nonempty :=
  exists_weights_pos (M.law a)

private theorem rewardImage_nonempty (a : A) :
    (M.reward '' {j | 0 < (M.law a).weights j}).Nonempty :=
  (support_nonempty M a).image _

private theorem rewardImage_finite (a : A) :
    (M.reward '' {j | 0 < (M.law a).weights j}).Finite :=
  Set.toFinite _

/-- `x̄_a` is attained in the support. -/
theorem exists_topReward (a : A) :
    ∃ j, 0 < (M.law a).weights j ∧ M.reward j = topReward M a :=
  (rewardImage_nonempty M a).csSup_mem (rewardImage_finite M a)

/-- `x̲_a` is attained in the support. -/
theorem exists_bottomReward (a : A) :
    ∃ j, 0 < (M.law a).weights j ∧ M.reward j = bottomReward M a :=
  (rewardImage_nonempty M a).csInf_mem (rewardImage_finite M a)

variable {M}

/-- Every reward in the support is at most `x̄_a`. -/
theorem reward_le_topReward {a : A} {j : O} (hj : (M.law a).weights j ≠ 0) :
    M.reward j ≤ topReward M a :=
  le_csSup (rewardImage_finite M a).bddAbove
    ⟨j, lt_of_le_of_ne ((M.law a).weights_nonneg j) (Ne.symm hj), rfl⟩

/-- Every reward in the support is at least `x̲_a`. -/
theorem bottomReward_le_reward {a : A} {j : O} (hj : (M.law a).weights j ≠ 0) :
    bottomReward M a ≤ M.reward j :=
  csInf_le (rewardImage_finite M a).bddBelow
    ⟨j, lt_of_le_of_ne ((M.law a).weights_nonneg j) (Ne.symm hj), rfl⟩

/-- `S_a(x̄_a) = 0`: no mass lies above the top of the support. -/
theorem survival_topReward (a : A) : survival M a (topReward M a) = 0 :=
  Finset.sum_eq_zero fun j hj => by
    by_contra hw
    exact absurd (reward_le_topReward hw) (not_le.2 (Finset.mem_filter.1 hj).2)

/-- `S_a(s) = 1` below the bottom of the support, `s < x̲_a`. -/
theorem survival_of_lt_bottomReward {a : A} {s : ℝ} (hs : s < bottomReward M a) :
    survival M a s = 1 := by
  rw [← (M.law a).total_of_fintype, survival,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => s < M.reward j)]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun j hj => ?_)).symm
  by_contra hw
  exact (Finset.mem_filter.1 hj).2 (hs.trans_le (bottomReward_le_reward hw))

variable (M)

/-- `x̲_a ≤ x̄_a`. -/
theorem bottomReward_le_topReward (a : A) : bottomReward M a ≤ topReward M a := by
  obtain ⟨j, hj, he⟩ := exists_topReward M a
  exact he ▸ bottomReward_le_reward hj.ne'

/-- `p̄_a > 0`. -/
theorem topProb_pos (a : A) : 0 < topProb M a := by
  obtain ⟨j, hj, he⟩ := exists_topReward M a
  exact hj.trans_le (Finset.single_le_sum (f := fun j => (M.law a).weights j)
    (fun i _ => (M.law a).weights_nonneg i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩))

/-- `p̲_a > 0`. -/
theorem bottomProb_pos (a : A) : 0 < bottomProb M a := by
  obtain ⟨j, hj, he⟩ := exists_bottomReward M a
  exact hj.trans_le (Finset.single_le_sum (f := fun j => (M.law a).weights j)
    (fun i _ => (M.law a).weights_nonneg i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩))

/-- `p̄_a ≤ 1`. -/
theorem topProb_le_one (a : A) : topProb M a ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ => (M.law a).weights_nonneg i).trans_eq (M.law a).total_of_fintype

/-- `p̲_a ≤ 1`. -/
theorem bottomProb_le_one (a : A) : bottomProb M a ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ => (M.law a).weights_nonneg i).trans_eq (M.law a).total_of_fintype

/-- `p̄_a e^{λ x̄_a} ≤ M_a(λ)`. -/
theorem topProb_mul_exp_le_mgf (lam : ℝ) (a : A) :
    topProb M a * Real.exp (lam * topReward M a) ≤ mgf M lam a := by
  calc topProb M a * Real.exp (lam * topReward M a)
      = ∑ j with M.reward j = topReward M a,
          (M.law a).weights j * Real.exp (lam * M.reward j) := by
        rw [topProb, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
    _ ≤ mgf M lam a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ => mul_nonneg ((M.law a).weights_nonneg j) (Real.exp_pos _).le

/-- `p̲_a e^{λ x̲_a} ≤ M_a(λ)`. -/
theorem bottomProb_mul_exp_le_mgf (lam : ℝ) (a : A) :
    bottomProb M a * Real.exp (lam * bottomReward M a) ≤ mgf M lam a := by
  calc bottomProb M a * Real.exp (lam * bottomReward M a)
      = ∑ j with M.reward j = bottomReward M a,
          (M.law a).weights j * Real.exp (lam * M.reward j) := by
        rw [bottomProb, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
    _ ≤ mgf M lam a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ => mul_nonneg ((M.law a).weights_nonneg j) (Real.exp_pos _).le

/-- `M_a(λ) ≤ e^{λ x̄_a}` for `λ ≥ 0`. -/
theorem mgf_le_exp_topReward {lam : ℝ} (hl : 0 ≤ lam) (a : A) :
    mgf M lam a ≤ Real.exp (lam * topReward M a) := by
  calc mgf M lam a ≤ ∑ j, (M.law a).weights j * Real.exp (lam * topReward M a) :=
        Finset.sum_le_sum fun j _ => by
          by_cases hj : (M.law a).weights j = 0
          · rw [hj, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_left (reward_le_topReward hj) hl))
              ((M.law a).weights_nonneg j)
    _ = Real.exp (lam * topReward M a) := by
        rw [← Finset.sum_mul, (M.law a).total_of_fintype, one_mul]

/-- `M_a(λ) ≤ e^{λ x̲_a}` for `λ ≤ 0`. -/
theorem mgf_le_exp_bottomReward {lam : ℝ} (hl : lam ≤ 0) (a : A) :
    mgf M lam a ≤ Real.exp (lam * bottomReward M a) := by
  calc mgf M lam a ≤ ∑ j, (M.law a).weights j * Real.exp (lam * bottomReward M a) :=
        Finset.sum_le_sum fun j _ => by
          by_cases hj : (M.law a).weights j = 0
          · rw [hj, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonpos_left (bottomReward_le_reward hj) hl))
              ((M.law a).weights_nonneg j)
    _ = Real.exp (lam * bottomReward M a) := by
        rw [← Finset.sum_mul, (M.law a).total_of_fintype, one_mul]

private theorem mgf_mul_exp_eq (lam c : ℝ) (a : A) :
    mgf M lam a * Real.exp (-(lam * c)) =
      ∑ j, (M.law a).weights j * Real.exp (lam * (M.reward j - c)) := by
  rw [mgf_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- `M_a(λ) e^{−λ x̄_a} → p̄_a` as `λ → +∞`. -/
theorem tendsto_mgf_mul_exp_topReward (a : A) :
    Tendsto (fun l => mgf M l a * Real.exp (-(l * topReward M a))) atTop (𝓝 (topProb M a)) := by
  simp_rw [mgf_mul_exp_eq]
  rw [topProb, Finset.sum_filter]
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases hw : (M.law a).weights j = 0
  · simp [hw]
  · by_cases he : M.reward j = topReward M a
    · simp [he]
    · have hlt : M.reward j - topReward M a < 0 :=
        sub_neg.2 (lt_of_le_of_ne (reward_le_topReward hw) he)
      simp only [he, ↓reduceIte]
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg hlt)).const_mul ((M.law a).weights j)

/-- `M_a(λ) e^{−λ x̲_a} → p̲_a` as `λ → −∞`. -/
theorem tendsto_mgf_mul_exp_bottomReward (a : A) :
    Tendsto (fun l => mgf M l a * Real.exp (-(l * bottomReward M a))) atBot
      (𝓝 (bottomProb M a)) := by
  simp_rw [mgf_mul_exp_eq]
  rw [bottomProb, Finset.sum_filter]
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases hw : (M.law a).weights j = 0
  · simp [hw]
  · by_cases he : M.reward j = bottomReward M a
    · simp [he]
    · have hlt : 0 < M.reward j - bottomReward M a :=
        sub_pos.2 (lt_of_le_of_ne (bottomReward_le_reward hw) (Ne.symm he))
      simp only [he, ↓reduceIte]
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.atBot_mul_const hlt)).const_mul ((M.law a).weights j)

end Support

/-! ## Rescaling the expected transfers -/

section Rescaling

variable [Fintype O] (M : Model A O)

/-- If `Φ'_b(λ) = m Φ_b(λ) + d` for every `b` (`m > 0`) and the costs agree, then `a` is a best
response to `(α/m, λ)` on `M'` iff it is one to `(α, λ)` on `M`. -/
theorem bestResponse_curvedWage_iff_of_expTransfer_eq {O' : Type*} [Fintype O'] {M' : Model A O'}
    {lam m d : ℝ} (hm : 0 < m) (hc : ∀ b, M'.cost b = M.cost b)
    (h : ∀ b, expTransfer M' lam b = m * expTransfer M lam b + d) (α : ℝ) (a : A) :
    M'.BestResponse (curvedWage M' (α / m) lam) a ↔ M.BestResponse (curvedWage M α lam) a := by
  have key : ∀ b, M'.agentUtility (curvedWage M' (α / m) lam) b =
      M.agentUtility (curvedWage M α lam) b + α / m * d := by
    intro b
    rw [agentUtility_curvedWage', agentUtility_curvedWage', h, hc]
    field_simp
    ring
  simp only [Model.BestResponse, key]
  exact forall_congr' fun b => add_le_add_iff_right _

/-- Under the hypotheses of `bestResponse_curvedWage_iff_of_expTransfer_eq`, `Λ_a` is unchanged:
`λ ∈ Λ_a(M') ↔ λ ∈ Λ_a(M)`. -/
theorem mem_curvatureSet_iff_of_expTransfer_eq {O' : Type*} [Fintype O'] {M' : Model A O'}
    {lam m d : ℝ} (hm : 0 < m) (hc : ∀ b, M'.cost b = M.cost b)
    (h : ∀ b, expTransfer M' lam b = m * expTransfer M lam b + d) (a : A) :
    lam ∈ curvatureSet M' a ↔ lam ∈ curvatureSet M a := by
  constructor
  · rintro ⟨β, hβ, hbr⟩
    refine ⟨β * m, mul_nonneg hβ hm.le, ?_⟩
    rw [← bestResponse_curvedWage_iff_of_expTransfer_eq M hm hc h, mul_div_cancel_right₀ β hm.ne']
    exact hbr
  · rintro ⟨α, hα, hbr⟩
    exact ⟨α / m, div_nonneg hα hm.le,
      (bestResponse_curvedWage_iff_of_expTransfer_eq M hm hc h α a).2 hbr⟩

end Rescaling

/-! ## Top limits -/

section TopLimit

/-- The scaled transfer `λ e^{−λ x_ℓ} Φ_b(λ)` tends to `F_{b,ℓ}` as `λ → +∞`, when `ℓ` is the
unique top outcome and `x_ℓ > 0` (bpE). -/
theorem tendsto_scaled_expTransfer [Fintype O] (M : Model A O) {ℓ : O}
    (hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ) (hℓpos : 0 < M.reward ℓ) (b : A) :
    Tendsto (fun l => l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b) atTop
      (𝓝 ((M.law b).weights ℓ)) := by
  classical
  have key : ∀ l : ℝ, 0 < l → l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b =
      ∑ j, (M.law b).weights j *
        (Real.exp (l * (M.reward j - M.reward ℓ)) - Real.exp (-(l * M.reward ℓ))) := by
    intro l hl
    simp only [expTransfer, Model.payment, expectedUtility, curvedTransform, hl.ne',
      ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show l * (M.reward j - M.reward ℓ) = l * M.reward j + -(l * M.reward ℓ) by ring,
      Real.exp_add]
    field_simp
  have hlim : Tendsto (fun l => ∑ j, (M.law b).weights j *
      (Real.exp (l * (M.reward j - M.reward ℓ)) - Real.exp (-(l * M.reward ℓ)))) atTop
      (𝓝 (∑ j, (M.law b).weights j * (if j = ℓ then 1 else 0))) := by
    refine tendsto_finsetSum _ fun j _ => (tendsto_const_nhds).mul ?_
    have h2 : Tendsto (fun l => Real.exp (-(l * M.reward ℓ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hℓpos))
    by_cases hj : j = ℓ
    · subst hj
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    · have hneg : M.reward j - M.reward ℓ < 0 := sub_neg.2 (hℓ j hj)
      have h1 : Tendsto (fun l => Real.exp (l * (M.reward j - M.reward ℓ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
      simpa [hj] using h1.sub h2
  have hsum : ∑ j, (M.law b).weights j * (if j = ℓ then (1 : ℝ) else 0) =
      (M.law b).weights ℓ := by simp
  rw [hsum] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (key l hl).symm

/-- **Top-limit approximation** (bpE). If `ℓ` is the unique top outcome (`x_ℓ > 0`), `a` puts
more mass on `ℓ` than every rival, and `V ≥ (c_a − c_b) F_{a,ℓ}/(F_{a,ℓ} − F_{b,ℓ})` for every rival
`b`, then for every `η > 0` some curved contract makes `a` a best response at expected payment
`V + η`. -/
theorem exists_bestResponse_curvedWage_payment_eq [Finite A] [Fintype O] {M : Model A O} {a : A}
    {ℓ : O} (hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ) (hℓpos : 0 < M.reward ℓ)
    (hapos : 0 < (M.law a).weights ℓ) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ b, b ≠ a → (M.cost a - M.cost b) * (M.law a).weights ℓ ≤
      V * ((M.law a).weights ℓ - (M.law b).weights ℓ))
    (hgap : ∀ b, b ≠ a → (M.law b).weights ℓ < (M.law a).weights ℓ)
    {η : ℝ} (hη : 0 < η) :
    ∃ α lam : ℝ, 0 < α ∧ M.BestResponse (curvedWage M α lam) a ∧
      α * expTransfer M lam a = V + η := by
  set ψ : A → ℝ → ℝ := fun b l => l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b with hψ
  have hlim : ∀ b, Tendsto (ψ b) atTop (𝓝 ((M.law b).weights ℓ)) :=
    fun b => tendsto_scaled_expTransfer M hℓ hℓpos b
  -- eventually: `(c_a − c_b) ψ_a < (V + η)(ψ_a − ψ_b)` for every rival, and `ψ_a > 0`
  have hev : ∀ᶠ l in atTop, 0 < l ∧ 0 < ψ a l ∧ ∀ b, b ≠ a →
      (M.cost a - M.cost b) * ψ a l < (V + η) * (ψ a l - ψ b l) := by
    have h1 := (hlim a).eventually (lt_mem_nhds hapos)
    have h2 : ∀ᶠ l in atTop, ∀ b, b ≠ a →
        (M.cost a - M.cost b) * ψ a l < (V + η) * (ψ a l - ψ b l) := by
      rw [eventually_all]
      intro b
      by_cases hb : b = a
      · exact Eventually.of_forall fun _ h => absurd hb h
      · have hcont : Tendsto (fun l => (V + η) * (ψ a l - ψ b l) - (M.cost a - M.cost b) * ψ a l)
            atTop (𝓝 ((V + η) * ((M.law a).weights ℓ - (M.law b).weights ℓ) -
              (M.cost a - M.cost b) * (M.law a).weights ℓ)) :=
          ((tendsto_const_nhds.mul ((hlim a).sub (hlim b))).sub
            (tendsto_const_nhds.mul (hlim a)))
        have hpos : 0 < (V + η) * ((M.law a).weights ℓ - (M.law b).weights ℓ) -
            (M.cost a - M.cost b) * (M.law a).weights ℓ := by
          have := hV b hb
          have := hgap b hb
          nlinarith
        filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with l hl
        intro _
        linarith
    filter_upwards [eventually_gt_atTop 0, h1, h2] with l hl0 hl1 hl2
    exact ⟨hl0, hl1, hl2⟩
  obtain ⟨l, hl0, hψa, hl⟩ := hev.exists
  have hs : 0 < l * Real.exp (-(l * M.reward ℓ)) := mul_pos hl0 (Real.exp_pos _)
  have hΦa : 0 < expTransfer M l a := by
    have : ψ a l = l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l a := rfl
    rw [this] at hψa
    exact pos_of_mul_pos_right hψa hs.le
  refine ⟨(V + η) / expTransfer M l a, l, div_pos (by linarith) hΦa, fun j => ?_, ?_⟩
  · rw [agentUtility_curvedWage', agentUtility_curvedWage']
    by_cases hj : j = a
    · rw [hj]
    · have h := hl j hj
      simp only [hψ] at h
      have h' : (M.cost a - M.cost j) * expTransfer M l a <
          (V + η) * (expTransfer M l a - expTransfer M l j) := by
        have e : ∀ u w : ℝ, l * Real.exp (-(l * M.reward ℓ)) * u -
            l * Real.exp (-(l * M.reward ℓ)) * w = l * Real.exp (-(l * M.reward ℓ)) * (u - w) :=
          fun u w => by ring
        rw [e] at h
        nlinarith
      have hpay : (V + η) / expTransfer M l a * expTransfer M l a = V + η := by field_simp
      have hj' : (V + η) / expTransfer M l a * expTransfer M l j ≤
          V + η - (M.cost a - M.cost j) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hΦa]
        nlinarith
      linarith
  · field_simp

/-- Under MLR of `F` over `G`, with `F` reaching the top outcome, `G` puts strictly less mass on
the top outcome unless the laws coincide (bpE). -/
theorem weights_top_lt [Fintype O] [LinearOrder O] {F G : StdSimplex ℝ O}
    (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
    (hpos : 0 < F.weights k) (hne : ∃ j, F.weights j ≠ G.weights j) :
    G.weights k < F.weights k := by
  have hle : G.weights k ≤ F.weights k := by
    have hs : ∑ j, F.weights j * G.weights k ≤ ∑ j, F.weights k * G.weights j :=
      Finset.sum_le_sum fun j _ => Lemma7.mul_le_of_isTop h hk j
    rw [← Finset.sum_mul, ← Finset.mul_sum, F.total_of_fintype, G.total_of_fintype] at hs
    linarith
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨j, hj⟩ := hne
  exact hj (Lemma7.eq_of_weights_top_eq h hk hpos heq j)

/-- **P-TOP**: with strictly increasing nonnegative rewards and at least two outcomes,
`ρ_{ki}(λ) = Φ_k(λ)/Φ_i(λ) → F_{k,top}/F_{i,top}` as `λ → +∞` (`F_{i,top} > 0`). -/
theorem tendsto_transferRatio_top {m : ℕ} {M : Model A (Fin (m + 1))}
    (hr : ∀ j, 0 ≤ M.reward j) (hx : StrictMono M.reward) (hm : 0 < m) {k i : A}
    (hi : 0 < (M.law i).weights (Fin.last m)) :
    Tendsto (fun lam => transferRatio M lam k i) atTop
      (𝓝 ((M.law k).weights (Fin.last m) / (M.law i).weights (Fin.last m))) := by
  have hℓ : ∀ j, j ≠ Fin.last m → M.reward j < M.reward (Fin.last m) :=
    fun j hj => hx (lt_of_le_of_ne (Fin.le_last j) hj)
  have h0 : (0 : Fin (m + 1)) ≠ Fin.last m := by
    rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
  have hℓpos : 0 < M.reward (Fin.last m) := (hr 0).trans_lt (hℓ 0 h0)
  refine ((tendsto_scaled_expTransfer M hℓ hℓpos k).div
    (tendsto_scaled_expTransfer M hℓ hℓpos i) hi.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact mul_div_mul_left _ _ (mul_pos hl (Real.exp_pos _)).ne'

end TopLimit

/-! ## TP₂ orders the expected transfers and the top masses -/

section TP2

/-- The Binet–Cauchy identity for `2 × 2` minors: `2[(∑ p g)(∑ q h) − (∑ p h)(∑ q g)]` is
`∑_{j, j'} (p_j q_{j'} − p_{j'} q_j)(g_j h_{j'} − g_{j'} h_j)`. -/
theorem binet_cauchy_two_eq {ι : Type*} [Fintype ι] (p q g h : ι → ℝ) :
    ∑ j, ∑ j', (p j * q j' - p j' * q j) * (g j * h j' - g j' * h j) =
      2 * ((∑ j, p j * g j) * (∑ j, q j * h j) - (∑ j, p j * h j) * (∑ j, q j * g j)) := by
  set F : ι → ι → ℝ := fun j j' => p j * g j * (q j' * h j') - p j * h j * (q j' * g j')
    with hFdef
  have hF : (∑ j, p j * g j) * (∑ j, q j * h j) - (∑ j, p j * h j) * (∑ j, q j * g j) =
      ∑ j, ∑ j', F j j' := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_sub_distrib]
  have hcomm : ∑ j, ∑ j', F j j' = ∑ j, ∑ j', F j' j := Finset.sum_comm
  rw [hF, two_mul]
  nth_rewrite 2 [hcomm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [hFdef]
  ring

private theorem binet_cauchy_term_nonneg {ι : Type*} [LinearOrder ι] (p q g h : ι → ℝ)
    (hpq : ∀ j j', j < j' → 0 ≤ p j * q j' - p j' * q j)
    (hgh : ∀ j j', j < j' → 0 ≤ g j * h j' - g j' * h j) (j j' : ι) :
    0 ≤ (p j * q j' - p j' * q j) * (g j * h j' - g j' * h j) := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact mul_nonneg (hpq j j' hlt) (hgh j j' hlt)
  · subst heq; simp
  · have h1 := hpq j' j hgt
    have h2 := hgh j' j hgt
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- **P-BC**: Binet–Cauchy for `2 × 2` minors, sign form: `(p, q)` TP₂ against `(g, h)` TP₂
gives `(∑ p g)(∑ q h) − (∑ p h)(∑ q g) ≥ 0`. -/
theorem binet_cauchy_two_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι] (p q g h : ι → ℝ)
    (hpq : ∀ j j', j < j' → 0 ≤ p j * q j' - p j' * q j)
    (hgh : ∀ j j', j < j' → 0 ≤ g j * h j' - g j' * h j) :
    0 ≤ (∑ j, p j * g j) * (∑ j, q j * h j) - (∑ j, p j * h j) * (∑ j, q j * g j) := by
  have := binet_cauchy_two_eq p q g h
  have hnn : 0 ≤ ∑ j, ∑ j', (p j * q j' - p j' * q j) * (g j * h j' - g j' * h j) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
      binet_cauchy_term_nonneg p q g h hpq hgh j j'
  linarith

/-- **P-BC-strict**: as `binet_cauchy_two_nonneg`, and strictly positive if some pair
`j₀ < j₀'` has both minors positive. -/
theorem binet_cauchy_two_pos {ι : Type*} [Fintype ι] [LinearOrder ι] (p q g h : ι → ℝ)
    (hpq : ∀ j j', j < j' → 0 ≤ p j * q j' - p j' * q j)
    (hgh : ∀ j j', j < j' → 0 ≤ g j * h j' - g j' * h j)
    (hpos : ∃ j₀ j₀', j₀ < j₀' ∧ 0 < p j₀ * q j₀' - p j₀' * q j₀ ∧
      0 < g j₀ * h j₀' - g j₀' * h j₀) :
    0 < (∑ j, p j * g j) * (∑ j, q j * h j) - (∑ j, p j * h j) * (∑ j, q j * g j) := by
  obtain ⟨j₀, j₀', -, h1, h2⟩ := hpos
  have := binet_cauchy_two_eq p q g h
  have hp : 0 < ∑ j, ∑ j', (p j * q j' - p j' * q j) * (g j * h j' - g j' * h j) :=
    Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun j' _ =>
        binet_cauchy_term_nonneg p q g h hpq hgh j j')
      ⟨j₀, Finset.mem_univ _, Finset.sum_pos' (fun j' _ =>
        binet_cauchy_term_nonneg p q g h hpq hgh j₀ j')
        ⟨j₀', Finset.mem_univ _, mul_pos h1 h2⟩⟩
  linarith

/-- TP₂ gives index-ordered MLR (`DefinitionTests.isTP2_iff`, forward direction). -/
private theorem likelihoodRatioMonotone_of_isTP2 [LinearOrder A] [LinearOrder O]
    {M : Model A O} (h : IsTP2 M) {a a' : A} (haa' : a < a') :
    LikelihoodRatioMonotone (M.law a').weights (M.law a).weights := by
  intro j j' hjj'
  have hr : StrictMono (![a, a'] : Fin 2 → A) := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using haa'
  have hs : StrictMono (![j, j'] : Fin 2 → O) := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using hjj'
  have := h (OrderEmbedding.ofStrictMono _ hr) (OrderEmbedding.ofStrictMono _ hs)
  rw [Matrix.det_fin_two] at this
  simp [lawMatrix] at this
  linarith

/-- **P-TP2-MONO**: under TP₂ with distinct rows and strictly increasing rewards,
`i ↦ Φ_i(λ)` is strictly increasing in the action index, for every `λ` (any reward signs). -/
theorem expTransfer_strictMono_of_isTP2 {n m : ℕ} {M : Model (Fin n) (Fin m)}
    (hx : StrictMono M.reward) (h2 : IsTP2 M) (hinj : Function.Injective M.law) (lam : ℝ) :
    StrictMono (fun i => expTransfer M lam i) := by
  intro k i hki
  have hlr := likelihoodRatioMonotone_of_isTP2 h2 hki
  set p : Fin m → ℝ := fun j => (M.law k).weights j
  set q : Fin m → ℝ := fun j => (M.law i).weights j
  set hφ : Fin m → ℝ := fun j => curvedTransform lam (M.reward j)
  have hpq : ∀ j j', j < j' → 0 ≤ p j * q j' - p j' * q j := fun j j' hjj' => by
    have := hlr j j' hjj'
    simp only [p, q]; linarith
  have hgh : ∀ j j', j < j' → 0 ≤ (fun _ => (1 : ℝ)) j * hφ j' - (fun _ => (1 : ℝ)) j' * hφ j :=
    fun j j' hjj' => by
      have := strictMono_curvedTransform lam (hx hjj')
      simp only [hφ]; linarith
  have hex : ∃ j₀ j₀', j₀ < j₀' ∧ 0 < p j₀ * q j₀' - p j₀' * q j₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∀ j j', p j * q j' = p j' * q j := by
      intro j j'
      rcases lt_trichotomy j j' with hlt | rfl | hlt
      · linarith [hno j j' hlt, hpq j j' hlt]
      · rfl
      · linarith [hno j' j hlt, hpq j' j hlt]
    have heq : ∀ j, (M.law k).weights j = (M.law i).weights j := by
      intro j
      have hs : ∑ j', p j * q j' = ∑ j', p j' * q j := Finset.sum_congr rfl fun j' _ => hzero j j'
      rw [← Finset.mul_sum, ← Finset.sum_mul] at hs
      simp only [p, q, (M.law i).total_of_fintype, (M.law k).total_of_fintype, mul_one,
        one_mul] at hs
      exact hs
    exact hki.ne (hinj (StdSimplex.ext (Finsupp.ext heq)))
  obtain ⟨j₀, j₀', hlt, hpos⟩ := hex
  have hbc := binet_cauchy_two_pos p q (fun _ => (1 : ℝ)) hφ hpq hgh
    ⟨j₀, j₀', hlt, hpos, by
      have := strictMono_curvedTransform lam (hx hlt)
      simp only [hφ]; linarith⟩
  simp only [p, q, hφ, mul_one, (M.law i).total_of_fintype, (M.law k).total_of_fintype,
    one_mul] at hbc
  simp only [expTransfer_eq_sum]
  linarith

/-- **P-TP2-TOP**: under TP₂ with distinct rows, `k < i` and `F_{i,top} > 0`, the lower action
puts strictly less mass on the top outcome: `F_{k,top} < F_{i,top}`. -/
theorem weights_last_lt_of_isTP2 {n m : ℕ} {M : Model (Fin n) (Fin (m + 1))} (h2 : IsTP2 M)
    (hinj : Function.Injective M.law) {k i : Fin n} (hki : k < i)
    (hpos : 0 < (M.law i).weights (Fin.last m)) :
    (M.law k).weights (Fin.last m) < (M.law i).weights (Fin.last m) := by
  have hlr := likelihoodRatioMonotone_of_isTP2 h2 hki
  have htop : IsTop (Fin.last m) := Fin.le_last
  have hle : (M.law k).weights (Fin.last m) ≤ (M.law i).weights (Fin.last m) := by
    have hs : ∑ j, (M.law i).weights j * (M.law k).weights (Fin.last m) ≤
        ∑ j, (M.law i).weights (Fin.last m) * (M.law k).weights j :=
      Finset.sum_le_sum fun j _ => Lemma7.mul_le_of_isTop hlr htop j
    rw [← Finset.sum_mul, ← Finset.mul_sum, (M.law i).total_of_fintype,
      (M.law k).total_of_fintype] at hs
    linarith
  refine lt_of_le_of_ne hle fun heq => hki.ne (hinj (StdSimplex.ext (Finsupp.ext fun j => ?_)))
  exact (Lemma7.eq_of_weights_top_eq hlr htop hpos heq j).symm

/-- **P-TP2-TOP**, the ratio form: with `θ = F_{k,top}/F_{i,top}`, `θ F_{i,j} ≤ F_{k,j}` for every
outcome `j` (TP₂, `k < i`, `F_{i,top} > 0`). -/
theorem weights_last_div_mul_le_of_isTP2 {n m : ℕ} {M : Model (Fin n) (Fin (m + 1))}
    (h2 : IsTP2 M) {k i : Fin n} (hki : k < i) (hpos : 0 < (M.law i).weights (Fin.last m))
    (j : Fin (m + 1)) :
    (M.law k).weights (Fin.last m) / (M.law i).weights (Fin.last m) * (M.law i).weights j ≤
      (M.law k).weights j := by
  have h := Lemma7.mul_le_of_isTop (likelihoodRatioMonotone_of_isTP2 h2 hki)
    (Fin.le_last : IsTop (Fin.last m)) j
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

end TP2

end CurvedContracts
