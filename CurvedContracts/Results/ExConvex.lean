/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction

/-!
# main.tex Example 35: a convex optimum at a finite curvature (§8)

Source: main.tex §8, Example 35.
Blueprint: `blueprint/curved/ExConvex.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `ex_convex_values`: not flagged (main.tex's claim).
* `ex_convex_curved`: not flagged (main.tex's claim).
* `ex_convex_optimum`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace ExConvex

/-! ### The instance (copied from `CurvedContracts.DefinitionTests`, which cannot be imported) -/

/-- The instance of main.tex Example 35: `y = (1, 2, 3)`, `c = (0, 0.3, 1.5)`, point masses. -/
noncomputable def convexModel : Model (Fin 3) (Fin 3) where
  law i := StdSimplex.single i
  cost := ![0, 3/10, 3/2]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![1, 2, 3]

theorem cost_convexModel : convexModel.cost = ![0, 3/10, 3/2] := rfl
theorem reward_convexModel : convexModel.reward = ![1, 2, 3] := rfl

theorem eq_convexModel {M : Model (Fin 3) (Fin 3)} (h : IsConvexExample M) :
    M = convexModel := by
  obtain ⟨hr, hl, hc⟩ := h
  cases M with
  | mk law cost cost_nonneg reward =>
    simp only at hr hl hc
    subst hr hc
    have : law = fun i => StdSimplex.single i := funext hl
    subst this
    rfl

theorem payment_convexModel (t : Fin 3 → ℝ) (i : Fin 3) : convexModel.payment t i = t i :=
  payment_eq_of_law_eq_single rfl t

theorem expReward_convexModel (i : Fin 3) : expReward convexModel i = ![1, 2, 3] i :=
  expReward_eq_of_law_eq_single rfl

theorem expTransfer_convexModel (lam : ℝ) (i : Fin 3) :
    expTransfer convexModel lam i = curvedTransform lam (![1, 2, 3] i) :=
  payment_eq_of_law_eq_single rfl _

theorem isSetting_convexModel : IsSetting convexModel := by
  refine ⟨fun j => by fin_cases j <;> norm_num [reward_convexModel],
    ⟨fun i j h => ?_, fun i j h => ?_⟩, ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩
  · simp only [expReward_convexModel] at h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  · simp only [expReward_convexModel] at h
    revert h
    fin_cases i <;> fin_cases j <;> norm_num [cost_convexModel]
  · simp only [expReward_convexModel, cost_convexModel]
    fin_cases a <;> norm_num
  · have := ha 1
    simp only [expReward_convexModel, cost_convexModel] at this
    fin_cases a <;> first | rfl | norm_num at this

theorem expReward_vals : expReward convexModel 0 = 1 ∧ expReward convexModel 1 = 2 ∧
    expReward convexModel 2 = 3 := by
  simp [expReward_convexModel]

theorem cost_vals : convexModel.cost 0 = 0 ∧ convexModel.cost 1 = 3/10 ∧
    convexModel.cost 2 = 3/2 := by
  simp [cost_convexModel]

/-- With `f = φ_λ(1)` and `u = e^λ`: `Φ = (f, f(1 + u), f(1 + u + u²))`. -/
theorem expTransfer_vals (lam : ℝ) :
    expTransfer convexModel lam 0 = curvedTransform lam 1 ∧
      expTransfer convexModel lam 1 = curvedTransform lam 1 * (1 + Real.exp lam) ∧
      expTransfer convexModel lam 2 =
        curvedTransform lam 1 * (1 + Real.exp lam + Real.exp lam ^ 2) := by
  have h2 := curvedTransform_two_mul lam 1
  have h3 := curvedTransform_three_mul lam 1
  simp only [mul_one] at h2 h3
  simp [expTransfer_convexModel, h2, h3]

/-! ### Best responses to a curved contract, with `β = α φ_λ(1)` and `u = e^λ` -/

theorem br0_iff (α lam : ℝ) :
    convexModel.BestResponse (curvedWage convexModel α lam) 0 ↔
      α * curvedTransform lam 1 * Real.exp lam ≤ 3/10 ∧
        α * curvedTransform lam 1 * (Real.exp lam + Real.exp lam ^ 2) ≤ 3/2 := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_vals lam
  obtain ⟨c0, c1, c2⟩ := cost_vals
  rw [bestResponse_curvedWage_iff]
  constructor
  · intro h
    have e1 := h 1
    have e2 := h 2
    rw [h0, h1, c0, c1] at e1
    rw [h0, h2, c0, c2] at e2
    constructor <;> nlinarith
  · rintro ⟨e1, e2⟩ b
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, c0, c1, c2]
      <;> nlinarith

theorem br1_iff (α lam : ℝ) :
    convexModel.BestResponse (curvedWage convexModel α lam) 1 ↔
      3/10 ≤ α * curvedTransform lam 1 * Real.exp lam ∧
        α * curvedTransform lam 1 * Real.exp lam ^ 2 ≤ 6/5 := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_vals lam
  obtain ⟨c0, c1, c2⟩ := cost_vals
  rw [bestResponse_curvedWage_iff]
  constructor
  · intro h
    have e0 := h 0
    have e2 := h 2
    rw [h0, h1, c0, c1] at e0
    rw [h1, h2, c1, c2] at e2
    constructor <;> nlinarith
  · rintro ⟨e1, e2⟩ b
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, c0, c1, c2]
      <;> nlinarith

theorem br2_iff (α lam : ℝ) :
    convexModel.BestResponse (curvedWage convexModel α lam) 2 ↔
      3/2 ≤ α * curvedTransform lam 1 * (Real.exp lam + Real.exp lam ^ 2) ∧
        6/5 ≤ α * curvedTransform lam 1 * Real.exp lam ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_vals lam
  obtain ⟨c0, c1, c2⟩ := cost_vals
  rw [bestResponse_curvedWage_iff]
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    rw [h0, h2, c0, c2] at e0
    rw [h1, h2, c1, c2] at e1
    constructor <;> nlinarith
  · rintro ⟨e1, e2⟩ b
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, c0, c1, c2]
      <;> nlinarith

/-! ### Payoffs of curved contracts -/

theorem exists_implements_payoff {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    ∃ a, Implements convexModel (curvedWage convexModel α lam) a ∧
      payoff convexModel (curvedWage convexModel α lam) =
        expReward convexModel a - α * expTransfer convexModel lam a := by
  obtain ⟨a, ha⟩ := exists_implements_curvedWage isSetting_convexModel hα lam
  exact ⟨a, ha, payoff_curvedWage_of_implements ha⟩

/-- Every curved payoff is at most `13/8`, with equality only if `α φ_λ(1) = 3/40` and
`e^λ = 4`. -/
theorem payoff_le_and_eq {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    payoff convexModel (curvedWage convexModel α lam) ≤ 13/8 ∧
      (payoff convexModel (curvedWage convexModel α lam) = 13/8 →
        α * curvedTransform lam 1 = 3/40 ∧ Real.exp lam = 4) := by
  obtain ⟨a, ha, hpay⟩ := exists_implements_payoff hα lam
  obtain ⟨h0, h1, h2⟩ := expTransfer_vals lam
  obtain ⟨r0, r1, r2⟩ := expReward_vals
  have hf : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
  have hu := Real.exp_pos lam
  have hβ : 0 ≤ α * curvedTransform lam 1 := mul_nonneg hα hf.le
  have hbr := ha.1.1
  rw [hpay]
  fin_cases a
  · simp only [Fin.zero_eta, r0, h0]
    exact ⟨by linarith, fun h => by linarith⟩
  · simp only [Fin.mk_one, r1, h1]
    obtain ⟨e1, e2⟩ := (br1_iff α lam).1 hbr
    have hu4 : Real.exp lam ≤ 4 := by nlinarith
    have hb : 3/40 ≤ α * curvedTransform lam 1 := by nlinarith
    refine ⟨by nlinarith, fun h => ?_⟩
    have hb' : α * curvedTransform lam 1 = 3/40 := by nlinarith
    refine ⟨hb', ?_⟩
    rw [hb'] at e1
    nlinarith
  · simp only [Fin.reduceFinMk, r2, h2]
    obtain ⟨e1, -⟩ := (br2_iff α lam).1 hbr
    exact ⟨by nlinarith, fun h => by nlinarith⟩

/-! ### The linear part (`λ = 0`) -/

theorem implements_linear : Implements convexModel (linearWage convexModel (3/10)) 1 := by
  obtain ⟨r0, r1, r2⟩ := expReward_vals
  obtain ⟨c0, c1, c2⟩ := cost_vals
  refine (implements_linearWage_iff_onUpperEnvelopeWelfare convexModel _ 1).2
    ⟨by rw [r1, c1]; norm_num, fun b => ?_, fun b hb => ?_⟩
  · fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, c0, c1, c2]
      <;> norm_num
  · fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, c0, c1, c2]
      at hb ⊢ <;> (try norm_num at hb) <;> norm_num

theorem payoff_linear : payoff convexModel (linearWage convexModel (3/10)) = 7/5 := by
  rw [payoff_linearWage_of_implements implements_linear, expReward_vals.2.1]
  norm_num

theorem ALG_eq : ALG convexModel = 7/5 := by
  refine le_antisymm ?_ (payoff_linear ▸ payoff_le_ALG (by norm_num))
  rw [← CURat_zero]
  refine (isLUB_CURat convexModel 0).2 ?_
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨a, ha, hpay⟩ := exists_implements_payoff hα 0
  obtain ⟨h0, h1, h2⟩ := expTransfer_vals 0
  obtain ⟨r0, r1, r2⟩ := expReward_vals
  simp only [curvedTransform_zero_left, Real.exp_zero] at h0 h1 h2
  have hbr := ha.1.1
  rw [hpay]
  fin_cases a
  · simp only [Fin.zero_eta, r0, h0]; linarith
  · simp only [Fin.mk_one, r1, h1]
    obtain ⟨e1, -⟩ := (br1_iff α 0).1 hbr
    simp only [curvedTransform_zero_left, Real.exp_zero] at e1
    linarith
  · simp only [Fin.reduceFinMk, r2, h2]
    obtain ⟨e1, -⟩ := (br2_iff α 0).1 hbr
    simp only [curvedTransform_zero_left, Real.exp_zero] at e1
    linarith

theorem welfare_eq (i : Fin 3) : welfare convexModel i = ![1, 17/10, 3/2] i := by
  fin_cases i <;> norm_num [welfare, expReward_convexModel, cost_convexModel]

theorem welfare_le (a : Fin 3) : welfare convexModel a ≤ 17/10 := by
  rw [welfare_eq]; fin_cases a <;> norm_num

theorem OPT_eq : OPT convexModel = 17/10 := by
  refine le_antisymm (OPT_le_of_welfare_le isSetting_convexModel.2.2.2 welfare_le) ?_
  have hLL : Model.LimitedLiability (![0, 3/10, 0] : Fin 3 → ℝ) := fun j => by
    fin_cases j <;> norm_num
  have hu : ∀ b, convexModel.agentUtility ![0, 3/10, 0] b = ![0, 0, -3/2] b := fun b => by
    rw [Model.agentUtility, payment_convexModel]
    fin_cases b <;> norm_num [cost_convexModel]
  have hbr : convexModel.BestResponse ![0, 3/10, 0] 1 := fun b => by
    rw [hu, hu]; fin_cases b <;> norm_num
  obtain ⟨-, hpay⟩ := implements_of_full_extraction hbr (by rw [hu]; rfl)
    (fun b => by rw [welfare_eq, welfare_eq]; fin_cases b <;> norm_num)
  have := payoff_le_OPT (M := convexModel) hLL
  rw [hpay, welfare_eq] at this
  simpa using this

/-! ### Action `1` (main.tex's action 2) along `λ` -/

theorem mem_curvatureSet_one_iff (lam : ℝ) :
    lam ∈ curvatureSet convexModel 1 ↔ lam ≤ Real.log 4 := by
  have hf : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
  have hu := Real.exp_pos lam
  rw [Real.le_log_iff_exp_le (by norm_num)]
  constructor
  · rintro ⟨α, hα, hbr⟩
    obtain ⟨e1, e2⟩ := (br1_iff α lam).1 hbr
    nlinarith
  · intro h4
    refine ⟨3 / (10 * curvedTransform lam 1 * Real.exp lam), by positivity,
      (br1_iff _ _).2 ⟨le_of_eq ?_, ?_⟩⟩
    · field_simp
    · have : 3 / (10 * curvedTransform lam 1 * Real.exp lam) * curvedTransform lam 1 *
          Real.exp lam ^ 2 = 3 / 10 * Real.exp lam := by field_simp
      rw [this]; linarith

theorem isLeast_share_one {lam : ℝ} (h : lam ≤ Real.log 4) :
    IsLeast {α | 0 ≤ α ∧ convexModel.BestResponse (curvedWage convexModel α lam) 1}
      (3 / (10 * curvedTransform lam 1 * Real.exp lam)) := by
  have hf : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
  have hu := Real.exp_pos lam
  have h4 : Real.exp lam ≤ 4 := (Real.le_log_iff_exp_le (by norm_num)).1 h
  refine ⟨⟨by positivity, (br1_iff _ _).2 ⟨le_of_eq ?_, ?_⟩⟩, fun α ⟨hα, hbr⟩ => ?_⟩
  · field_simp
  · have : 3 / (10 * curvedTransform lam 1 * Real.exp lam) * curvedTransform lam 1 *
        Real.exp lam ^ 2 = 3 / 10 * Real.exp lam := by field_simp
    rw [this]; linarith
  · obtain ⟨e1, -⟩ := (br1_iff α lam).1 hbr
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem minCurvedPayment_one {lam : ℝ} (h : lam ∈ curvatureSet convexModel 1) :
    minCurvedPayment convexModel lam 1 = 3/10 * (1 + Real.exp (-lam)) := by
  rw [mem_curvatureSet_one_iff] at h
  have hf : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
  have hu := Real.exp_pos lam
  rw [(minCurvedPayment_eq_of_isLeast convexModel isSetting_convexModel.1
    (isLeast_share_one h)).2, (expTransfer_vals lam).2.1, Real.exp_neg]
  field_simp
  ring

theorem curvedUtility_one {lam : ℝ} (h : lam ∈ curvatureSet convexModel 1) :
    curvedUtility convexModel lam 1 = 17/10 - 3/10 * Real.exp (-lam) := by
  rw [curvedUtility, minCurvedPayment_one h, expReward_vals.2.1]
  ring

/-! ### Above `log 4`: the best curved value is action `2`'s -/

/-- `U*(λ) = 3/2 − 3/(2 e^λ (e^λ + 1))` for `λ > log 4`. -/
noncomputable def topValue (lam : ℝ) : ℝ :=
  3/2 - 3 / (2 * Real.exp lam * (Real.exp lam + 1))

theorem isLeast_share_two {lam : ℝ} (h : 4 ≤ Real.exp lam) :
    IsLeast {α | 0 ≤ α ∧ convexModel.BestResponse (curvedWage convexModel α lam) 2}
      (3 / (2 * curvedTransform lam 1 * (Real.exp lam + Real.exp lam ^ 2))) := by
  have hf : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
  have hu := Real.exp_pos lam
  refine ⟨⟨by positivity, (br2_iff _ _).2 ⟨le_of_eq ?_, ?_⟩⟩, fun α ⟨hα, hbr⟩ => ?_⟩
  · field_simp
  · have : 3 / (2 * curvedTransform lam 1 * (Real.exp lam + Real.exp lam ^ 2)) *
        curvedTransform lam 1 * Real.exp lam ^ 2 = 3 * Real.exp lam / (2 * (1 + Real.exp lam)) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  · obtain ⟨e1, -⟩ := (br2_iff α lam).1 hbr
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem curvedUtility_two {lam : ℝ} (h : 4 ≤ Real.exp lam) :
    lam ∈ curvatureSet convexModel 2 ∧ curvedUtility convexModel lam 2 = topValue lam := by
  have hf : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
  have hu := Real.exp_pos lam
  have hl := isLeast_share_two h
  refine ⟨⟨_, hl.1⟩, ?_⟩
  rw [curvedUtility, (minCurvedPayment_eq_of_isLeast convexModel isSetting_convexModel.1 hl).2,
    (expTransfer_vals lam).2.2, expReward_vals.2.2, topValue]
  field_simp
  ring

theorem bestCurvedValue_eq {lam : ℝ} (h : Real.log 4 < lam) :
    bestCurvedValue convexModel lam = topValue lam := by
  have h4 : 4 < Real.exp lam := (Real.log_lt_iff_lt_exp (by norm_num)).1 h
  obtain ⟨hmem, hU⟩ := curvedUtility_two h4.le
  have hu := Real.exp_pos lam
  have htop : 1 < topValue lam := by
    rw [topValue]
    have : 3 / (2 * Real.exp lam * (Real.exp lam + 1)) < 1/2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine IsGreatest.csSup_eq ⟨⟨2, hmem, hU⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · rw [curvedUtility, minCurvedPayment_eq convexModel isSetting_convexModel.1 ha,
      expReward_vals.1]
    have := mul_nonneg (minCurvedShare_nonneg convexModel lam 0)
      (expTransfer_nonneg convexModel isSetting_convexModel.1 lam 0)
    linarith
  · exact absurd ((mem_curvatureSet_one_iff lam).1 ha) (not_le.2 h)
  · exact hU.le

theorem continuous_topValue : Continuous topValue :=
  continuous_const.sub (continuous_const.div (by fun_prop) fun x => by positivity)

end ExConvex

open ExConvex

/-- **main.tex Example 35 (convex optimum at a finite curvature), setting and linear part.**
`y = (1, 2, 3)`, `c = (0, 0.3, 1.5)`: welfare `(1, 1.7, 1.5)`, so `OPT = W = 1.7`. Linear: action 2
needs `α = 0.3` and yields `2(1 − 0.3) = 1.4`; action 3 needs `α = 1.2`; so `LIN = 1.4`. -/
def ex_convex_values : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    IsSetting M ∧ (∀ i, welfare M i = ![1, 17/10, 3/2] i) ∧ OPT M = 17/10 ∧
    maxWelfare M = 17/10 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 1} (3/10) ∧
    Implements M (linearWage M (3/10)) 1 ∧ payoff M (linearWage M (3/10)) = 7/5 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 2} (6/5) ∧ ALG M = 7/5

theorem ex_convex_values_verdict : ex_convex_values := by
  intro M hM
  obtain rfl := eq_convexModel hM
  obtain ⟨r0, r1, r2⟩ := expReward_vals
  obtain ⟨c0, c1, c2⟩ := cost_vals
  refine ⟨isSetting_convexModel, welfare_eq, OPT_eq, ?_, ⟨⟨by norm_num, ?_⟩, ?_⟩,
    implements_linear, payoff_linear, ⟨⟨by norm_num, ?_⟩, ?_⟩, ALG_eq⟩
  · refine le_antisymm (ciSup_le welfare_le) ?_
    exact le_ciSup_of_le (Finite.bddAbove_range _) 1 (by rw [welfare_eq]; norm_num)
  · refine bestResponse_linearWage_iff.2 fun b => ?_
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, c0, c1, c2]
      <;> norm_num
  · rintro α ⟨-, hbr⟩
    have := bestResponse_linearWage_iff.1 hbr 0
    rw [r0, r1, c0, c1] at this
    linarith
  · refine bestResponse_linearWage_iff.2 fun b => ?_
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, c0, c1, c2]
      <;> norm_num
  · rintro α ⟨-, hbr⟩
    have := bestResponse_linearWage_iff.1 hbr 1
    rw [r1, r2, c1, c2] at this
    linarith

/-- **main.tex Example 35, curved part.** `λ̄_2 = log((1.5 − 0.3)/(0.3 − 0)) = log 4` and, on
`Λ_2`, `P_2(λ) = 0.3 (1 + e^{−λ})`, so `U_2(λ) = 1.7 − 0.3 e^{−λ}` increases from `1.4` at `λ = 0`
to `1.625 = 13/8` at `λ = log 4`, where action 2 drops out and `U*` falls to (exactly) `1.425 =
57/40` (the limit from the right), rising again towards `y_3 − c_3 = 1.5`. "Increases" is read as
strictly increasing on `Λ_2` (fix pass 2, reading convention). -/
def ex_convex_curved : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    curvatureThreshold M 1 = ((Real.log 4 : ℝ) : EReal) ∧
    (∀ lam ∈ curvatureSet M 1, minCurvedPayment M lam 1 = 3/10 * (1 + Real.exp (-lam))) ∧
    (∀ lam ∈ curvatureSet M 1, curvedUtility M lam 1 = 17/10 - 3/10 * Real.exp (-lam)) ∧
    StrictMonoOn (fun lam => curvedUtility M lam 1) (curvatureSet M 1) ∧
    curvedUtility M 0 1 = 7/5 ∧ curvedUtility M (Real.log 4) 1 = 13/8 ∧
    (∀ lam : ℝ, Real.log 4 < lam → lam ∉ curvatureSet M 1) ∧
    Tendsto (bestCurvedValue M) (𝓝[>] (Real.log 4)) (𝓝 (57/40)) ∧
    StrictMonoOn (bestCurvedValue M) (Set.Ioi (Real.log 4)) ∧
    Tendsto (bestCurvedValue M) atTop (𝓝 (3/2))

theorem ex_convex_curved_verdict : ex_convex_curved := by
  intro M hM
  obtain rfl := eq_convexModel hM
  have hset : curvatureSet convexModel 1 = Set.Iic (Real.log 4) :=
    Set.ext fun lam => mem_curvatureSet_one_iff lam
  have h0 : (0 : ℝ) ∈ curvatureSet convexModel 1 :=
    (mem_curvatureSet_one_iff 0).2 (Real.log_nonneg (by norm_num))
  have h4 : Real.log 4 ∈ curvatureSet convexModel 1 := (mem_curvatureSet_one_iff _).2 le_rfl
  have hev : ∀ lam ∈ Set.Ioi (Real.log 4), topValue lam = bestCurvedValue convexModel lam :=
    fun lam h => (bestCurvedValue_eq h).symm
  refine ⟨?_, fun lam h => minCurvedPayment_one h, fun lam h => curvedUtility_one h, ?_, ?_, ?_,
    fun lam h hm => absurd ((mem_curvatureSet_one_iff lam).1 hm) (not_le.2 h), ?_, ?_, ?_⟩
  · rw [curvatureThreshold_coe convexModel ⟨0, h0⟩ (hset ▸ bddAbove_Iic), hset, csSup_Iic]
  · intro a ha b hb hab
    simp only [curvedUtility_one ha, curvedUtility_one hb]
    have := Real.exp_lt_exp.2 (neg_lt_neg hab)
    linarith
  · rw [curvedUtility_one h0]; norm_num
  · rw [curvedUtility_one h4, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · have hlim : Tendsto topValue (𝓝[>] Real.log 4) (𝓝 (57/40)) := by
      have h57 : topValue (Real.log 4) = 57/40 := by
        rw [topValue, Real.exp_log (by norm_num)]; norm_num
      have := (continuous_topValue.tendsto (Real.log 4)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (Real.log 4)))
      rwa [h57] at this
    exact hlim.congr' (eventually_nhdsWithin_of_forall hev)
  · intro a ha b hb hab
    rw [← hev a ha, ← hev b hb, topValue, topValue]
    have hu := Real.exp_pos a
    have huv := Real.exp_lt_exp.2 hab
    have : 3 / (2 * Real.exp b * (Real.exp b + 1)) < 3 / (2 * Real.exp a * (Real.exp a + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · have hden : Tendsto (fun lam => 2 * Real.exp lam * (Real.exp lam + 1)) atTop atTop :=
      tendsto_atTop_mono (fun lam => by nlinarith [Real.exp_pos lam]) Real.tendsto_exp_atTop
    have hlim : Tendsto topValue atTop (𝓝 (3/2)) := by
      have := (tendsto_const_nhds (x := (3 : ℝ) / 2)).sub
        ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop hden)
      simp only [sub_zero] at this
      exact this
    exact hlim.congr' ((eventually_gt_atTop (Real.log 4)).mono hev)

/-- **main.tex Example 35, optimum.** `LIN = 1.4 < CUR = 1.625 < OPT = 1.7`, attained (only) at
`(α*, λ*) = (log 4 / 40, log 4) ≈ (0.0347, 1.386)`, with payments `t = (3/40, 3/8, 63/40) ≈
(0.075, 0.375, 1.575)`, at which the agent is indifferent among all three actions (utility
`3/40`). -/
def ex_convex_optimum : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsConvexExample M →
    ALG M = 7/5 ∧ CUR M = 13/8 ∧ OPT M = 17/10 ∧ ALG M < CUR M ∧ CUR M < OPT M ∧
    payoff M (curvedWage M (Real.log 4 / 40) (Real.log 4)) = CUR M ∧
    (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) = CUR M →
      α = Real.log 4 / 40 ∧ lam = Real.log 4) ∧
    curvedWage M (Real.log 4 / 40) (Real.log 4) = ![3/40, 3/8, 63/40] ∧
    ∀ i, M.agentUtility (curvedWage M (Real.log 4 / 40) (Real.log 4)) i = 3/40

theorem ex_convex_optimum_verdict : ex_convex_optimum := by
  intro M hM
  obtain rfl := eq_convexModel hM
  obtain ⟨p1, p2, p3⟩ := phi_log 4 (by norm_num) (by norm_num)
  have hL : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨c0, c1, c2⟩ := cost_vals
  have hΦ : ∀ i, expTransfer convexModel (Real.log 4) i = ![3, 15, 63] i / Real.log 4 := by
    intro i
    rw [expTransfer_convexModel]
    fin_cases i <;> simp [p1, p2, p3] <;> norm_num
  have hline : ∀ b, convexModel.agentUtility
      (curvedWage convexModel (Real.log 4 / 40) (Real.log 4)) b = 3/40 := by
    intro b
    rw [agentUtility_curvedWage, hΦ]
    fin_cases b <;> simp [cost_convexModel] <;> field_simp <;> norm_num
  have himp : Implements convexModel (curvedWage convexModel (Real.log 4 / 40) (Real.log 4)) 1 := by
    refine (implements_curvedWage_iff_onUpperEnvelopeWelfare convexModel _ _ 1).2
      ⟨?_, fun b => ?_, fun b _ => ?_⟩
    · rw [← agentUtility_curvedWage, hline]; norm_num
    · rw [← agentUtility_curvedWage, ← agentUtility_curvedWage, hline, hline]
    · rw [← welfare, ← welfare, welfare_eq, welfare_eq]
      fin_cases b <;> norm_num
  have hpay : payoff convexModel (curvedWage convexModel (Real.log 4 / 40) (Real.log 4)) = 13/8 := by
    rw [payoff_curvedWage_of_implements himp, hΦ, expReward_vals.2.1]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    norm_num
  have hCUR : CUR convexModel = 13/8 := by
    refine le_antisymm ((isLUB_CUR convexModel).2 ?_)
      (hpay ▸ payoff_le_CUR convexModel _ (div_pos hL (by norm_num)).le)
    rintro _ ⟨α, lam, hα, rfl⟩
    exact (payoff_le_and_eq hα lam).1
  refine ⟨ALG_eq, hCUR, OPT_eq, by rw [ALG_eq, hCUR]; norm_num, by rw [OPT_eq, hCUR]; norm_num,
    hpay.trans hCUR.symm, fun α lam hα h => ?_, ?_, hline⟩
  · rw [hCUR] at h
    obtain ⟨hβ, hu⟩ := (payoff_le_and_eq hα lam).2 h
    have hlam : lam = Real.log 4 := by rw [← hu, Real.log_exp]
    subst hlam
    refine ⟨?_, rfl⟩
    rw [p1] at hβ
    field_simp at hβ
    linarith
  · funext j
    simp only [curvedWage, reward_convexModel]
    fin_cases j <;> simp [p1, p2, p3] <;> field_simp <;> norm_num

end CurvedContracts
