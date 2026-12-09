/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# main.tex Example 36: concavity helps (§8)

Source: main.tex §8, Example 36.
Blueprint: `blueprint/curved/ExConcave.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `ex_concave_linear`: not flagged (main.tex's claim).
* `ex_concave_curved`: not flagged (main.tex's claim).
* `ex_concave_values`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace ExConcave

/-! ### The instance (copied from `CurvedContracts.DefinitionTests`, which cannot be imported) -/

/-- The gamble `G` of Example 36: reward `4` w.p. `1/4`, else `0`. -/
noncomputable def gambleLaw : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![3/4, 0, 1/4] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

theorem gambleLaw_weights (o : Fin 3) : gambleLaw.weights o = ![3/4, 0, 1/4] o := by
  rw [gambleLaw, simplexOfFun_weights]

/-- The instance of main.tex Example 36: `x = (0, 2, 4)`, `G = 0` (cost `0`), `A = 1` (cost
`1/2`, reward `2` surely). -/
noncomputable def concaveModel : Model (Fin 2) (Fin 3) where
  law := ![gambleLaw, StdSimplex.single 1]
  cost := ![0, 1/2]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 2, 4]

theorem cost_concaveModel : concaveModel.cost = ![0, 1/2] := rfl
theorem reward_concaveModel : concaveModel.reward = ![0, 2, 4] := rfl
theorem law_concaveModel : concaveModel.law 0 = gambleLaw ∧
    concaveModel.law 1 = StdSimplex.single 1 := ⟨rfl, rfl⟩

theorem eq_concaveModel {M : Model (Fin 2) (Fin 3)} (h : IsConcaveExample M) :
    M = concaveModel := by
  obtain ⟨hr, h0, h1, hc⟩ := h
  have hl : M.law = concaveModel.law := by
    funext i
    fin_cases i
    · apply StdSimplex.ext
      ext o
      show (M.law 0).weights o = (concaveModel.law 0).weights o
      rw [h0 o, law_concaveModel.1, gambleLaw_weights]
    · simpa [law_concaveModel.2] using h1
  cases M with
  | mk law cost cost_nonneg reward =>
    simp only at hr hl hc
    subst hr hc hl
    rfl

theorem payment_concaveModel (t : Fin 3 → ℝ) :
    concaveModel.payment t 0 = 3/4 * t 0 + 1/4 * t 2 ∧ concaveModel.payment t 1 = t 1 := by
  refine ⟨?_, payment_eq_of_law_eq_single law_concaveModel.2 t⟩
  rw [Model.payment, law_concaveModel.1, gambleLaw, expectedUtility_simplexOfFun,
    Fin.sum_univ_three]
  norm_num

theorem expReward_concaveModel : expReward concaveModel 0 = 1 ∧ expReward concaveModel 1 = 2 := by
  obtain ⟨h0, h1⟩ := payment_concaveModel concaveModel.reward
  rw [expReward, expReward, h0, h1, reward_concaveModel]
  norm_num

theorem cost_vals : concaveModel.cost 0 = 0 ∧ concaveModel.cost 1 = 1/2 := by
  simp [cost_concaveModel]

theorem isSetting_concaveModel : IsSetting concaveModel := by
  obtain ⟨h0, h1⟩ := expReward_concaveModel
  refine ⟨fun j => by fin_cases j <;> norm_num [reward_concaveModel],
    ⟨fun i j h => ?_, fun i j h => ?_⟩, ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [h0, h1]
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [h0, h1, cost_concaveModel]
  · fin_cases a <;> norm_num [h0, h1, cost_concaveModel]
  · have := ha 1; revert this; fin_cases a <;> norm_num [h0, h1, cost_concaveModel]

/-- With `g = φ_λ(2)` and `v = e^{2λ}`: `Φ_G = g(1 + v)/4` and `Φ_A = g`. -/
theorem expTransfer_vals (lam : ℝ) :
    expTransfer concaveModel lam 0 = curvedTransform lam 2 * (1 + Real.exp (2 * lam)) / 4 ∧
      expTransfer concaveModel lam 1 = curvedTransform lam 2 := by
  obtain ⟨h0, h1⟩ := payment_concaveModel (fun j => curvedTransform lam (concaveModel.reward j))
  have h4 := curvedTransform_two_mul lam 2
  rw [show (2 : ℝ) * 2 = 4 by norm_num, mul_comm lam 2] at h4
  rw [expTransfer, expTransfer, h0, h1]
  simp [reward_concaveModel, curvedTransform_zero_right, h4]
  ring

/-! ### Best responses, with `g = φ_λ(2)` and `v = e^{2λ}` -/

theorem br1_iff (α lam : ℝ) :
    concaveModel.BestResponse (curvedWage concaveModel α lam) 1 ↔
      2 ≤ α * curvedTransform lam 2 * (3 - Real.exp (2 * lam)) := by
  obtain ⟨h0, h1⟩ := expTransfer_vals lam
  obtain ⟨c0, c1⟩ := cost_vals
  rw [bestResponse_curvedWage_iff, Fin.forall_fin_two, h0, h1, c0, c1]
  constructor
  · rintro ⟨e, -⟩; nlinarith
  · intro e; exact ⟨by nlinarith, le_rfl⟩

theorem br0_iff (α lam : ℝ) :
    concaveModel.BestResponse (curvedWage concaveModel α lam) 0 ↔
      α * curvedTransform lam 2 * (3 - Real.exp (2 * lam)) ≤ 2 := by
  obtain ⟨h0, h1⟩ := expTransfer_vals lam
  obtain ⟨c0, c1⟩ := cost_vals
  rw [bestResponse_curvedWage_iff, Fin.forall_fin_two, h0, h1, c0, c1]
  constructor
  · rintro ⟨-, e⟩; nlinarith
  · intro e; exact ⟨le_rfl, by nlinarith⟩

theorem exists_implements_payoff {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    ∃ a, Implements concaveModel (curvedWage concaveModel α lam) a ∧
      payoff concaveModel (curvedWage concaveModel α lam) =
        expReward concaveModel a - α * expTransfer concaveModel lam a := by
  obtain ⟨a, ha⟩ := exists_implements_curvedWage isSetting_concaveModel hα lam
  exact ⟨a, ha, payoff_curvedWage_of_implements ha⟩

/-- Every curved payoff is below `4/3`. -/
theorem payoff_lt {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    payoff concaveModel (curvedWage concaveModel α lam) < 4/3 := by
  obtain ⟨a, ha, hpay⟩ := exists_implements_payoff hα lam
  obtain ⟨h0, h1⟩ := expTransfer_vals lam
  obtain ⟨r0, r1⟩ := expReward_concaveModel
  have hg : 0 < curvedTransform lam 2 := curvedTransform_pos two_pos
  have hv := Real.exp_pos (2 * lam)
  have hβ : 0 ≤ α * curvedTransform lam 2 := mul_nonneg hα hg.le
  rw [hpay]
  fin_cases a
  · simp only [Fin.zero_eta, r0, h0]
    have : 0 ≤ α * (curvedTransform lam 2 * (1 + Real.exp (2 * lam)) / 4) := by positivity
    linarith
  · simp only [Fin.mk_one, r1, h1]
    have e := (br1_iff α lam).1 ha.1.1
    have hb1 : 2/3 ≤ α * curvedTransform lam 2 := by nlinarith
    have hb2 : 0 < α * curvedTransform lam 2 * Real.exp (2 * lam) := mul_pos (by linarith) hv
    nlinarith

/-! ### Action `A` along `λ` -/

theorem mem_curvatureSet_one_iff (lam : ℝ) :
    lam ∈ curvatureSet concaveModel 1 ↔ Real.exp (2 * lam) < 3 := by
  have hg : 0 < curvedTransform lam 2 := curvedTransform_pos two_pos
  constructor
  · rintro ⟨α, hα, hbr⟩
    have e := (br1_iff α lam).1 hbr
    by_contra h
    have : α * curvedTransform lam 2 * (3 - Real.exp (2 * lam)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hg.le) (by linarith)
    linarith
  · intro h3
    refine ⟨2 / (curvedTransform lam 2 * (3 - Real.exp (2 * lam))), ?_, (br1_iff _ _).2 ?_⟩
    · have : 0 < 3 - Real.exp (2 * lam) := by linarith
      positivity
    · have : 0 < 3 - Real.exp (2 * lam) := by linarith
      field_simp
      rfl

theorem isLeast_share_one {lam : ℝ} (h : Real.exp (2 * lam) < 3) :
    IsLeast {α | 0 ≤ α ∧ concaveModel.BestResponse (curvedWage concaveModel α lam) 1}
      (2 / (curvedTransform lam 2 * (3 - Real.exp (2 * lam)))) := by
  have hg : 0 < curvedTransform lam 2 := curvedTransform_pos two_pos
  have h3 : 0 < 3 - Real.exp (2 * lam) := by linarith
  refine ⟨⟨by positivity, (br1_iff _ _).2 (le_of_eq ?_)⟩, fun α ⟨_, hbr⟩ => ?_⟩
  · field_simp
  · have e := (br1_iff α lam).1 hbr
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem share_payment_one {lam : ℝ} (h : Real.exp (2 * lam) < 3) :
    minCurvedShare concaveModel lam 1 = 2 / (curvedTransform lam 2 * (3 - Real.exp (2 * lam))) ∧
      minCurvedPayment concaveModel lam 1 = 2 / (3 - Real.exp (2 * lam)) := by
  have hg : 0 < curvedTransform lam 2 := curvedTransform_pos two_pos
  have h3 : 0 < 3 - Real.exp (2 * lam) := by linarith
  obtain ⟨hs, hp⟩ :=
    minCurvedPayment_eq_of_isLeast concaveModel isSetting_concaveModel.1 (isLeast_share_one h)
  refine ⟨hs, ?_⟩
  rw [hp, (expTransfer_vals lam).2]
  field_simp

theorem curvedUtility_one {lam : ℝ} (h : lam ∈ curvatureSet concaveModel 1) :
    curvedUtility concaveModel lam 1 = 2 - 2 / (3 - Real.exp (2 * lam)) := by
  rw [curvedUtility, (share_payment_one ((mem_curvatureSet_one_iff lam).1 h)).2,
    expReward_concaveModel.2]

theorem exp_two_mul_lt_one {lam : ℝ} (hl : lam < 0) : Real.exp (2 * lam) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

theorem mem_of_neg {lam : ℝ} (hl : lam < 0) : lam ∈ curvatureSet concaveModel 1 :=
  (mem_curvatureSet_one_iff lam).2 (by linarith [exp_two_mul_lt_one hl])

/-- The implementing share in closed form: `α = 2|λ|/((3 − e^{2λ})(1 − e^{2λ}))` for `λ < 0`. -/
theorem minCurvedShare_of_neg {lam : ℝ} (hl : lam < 0) :
    minCurvedShare concaveModel lam 1 =
      -2 * lam / ((3 - Real.exp (2 * lam)) * (1 - Real.exp (2 * lam))) := by
  have h1 := exp_two_mul_lt_one hl
  have h3 : 0 < 3 - Real.exp (2 * lam) := by linarith
  have h1' : 0 < 1 - Real.exp (2 * lam) := by linarith
  rw [(share_payment_one (by linarith)).1, curvedTransform_of_ne hl.ne, mul_comm lam 2,
    show (Real.exp (2 * lam) - 1) / lam * (3 - Real.exp (2 * lam)) =
      (Real.exp (2 * lam) - 1) * (3 - Real.exp (2 * lam)) / lam by ring, div_div_eq_mul_div,
    div_eq_div_iff (mul_ne_zero (by linarith) h3.ne') (mul_pos h3 h1').ne']
  ring

theorem tendsto_exp_two_mul : Tendsto (fun lam : ℝ => Real.exp (2 * lam)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)

/-- `2/(3 − e^{2λ}) → 2/3` as `λ → −∞`. -/
theorem tendsto_two_div : Tendsto (fun lam : ℝ => 2 / (3 - Real.exp (2 * lam))) atBot
    (𝓝 (2/3)) := by
  have := (tendsto_const_nhds (x := (2 : ℝ))).div
    ((tendsto_const_nhds (x := (3 : ℝ))).sub tendsto_exp_two_mul) (by norm_num)
  rwa [sub_zero] at this

/-- `e^{−1} ∈ (0.3676, 0.3704)`. -/
theorem exp_neg_one_bounds : 0.3676 < Real.exp (-1) ∧ Real.exp (-1) < 0.3704 := by
  have hw : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have hE1 := Real.exp_one_gt_d9
  have hE2 := Real.exp_one_lt_d9
  have hpos := Real.exp_pos (-1)
  constructor <;> nlinarith

theorem exp_neg_nat_lt (n : ℕ) (hn : n ≠ 0) :
    Real.exp (-(n : ℝ)) < 0.3704 ^ n := by
  have : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [this]
  exact pow_lt_pow_left₀ exp_neg_one_bounds.2 (Real.exp_pos _).le hn

theorem curvedTransform_four (lam : ℝ) :
    curvedTransform lam 4 = curvedTransform lam 2 * (1 + Real.exp (2 * lam)) := by
  have h4 := curvedTransform_two_mul lam 2
  rw [show (2 : ℝ) * 2 = 4 by norm_num, mul_comm lam 2] at h4
  exact h4

/-- `U_A(λ) → 4/3` as `λ → −∞`. -/
theorem tendsto_curvedUtility :
    Tendsto (fun lam => curvedUtility concaveModel lam 1) atBot (𝓝 (4/3)) := by
  have := (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_two_div
  rw [show (2 : ℝ) - 2/3 = 4/3 by norm_num] at this
  exact this.congr' ((eventually_lt_atBot 0).mono fun lam hl =>
    (curvedUtility_one (mem_of_neg hl)).symm)

/-! ### Linear contracts -/

theorem agentUtility_vals (t : Fin 3 → ℝ) :
    concaveModel.agentUtility t 0 = 3/4 * t 0 + 1/4 * t 2 ∧
      concaveModel.agentUtility t 1 = t 1 - 1/2 := by
  obtain ⟨h0, h1⟩ := payment_concaveModel t
  obtain ⟨c0, c1⟩ := cost_vals
  refine ⟨?_, ?_⟩ <;> simp only [Model.agentUtility, h0, h1, c0, c1, sub_zero]

theorem profit_vals (t : Fin 3 → ℝ) :
    concaveModel.profit t 0 = 1 - (3/4 * t 0 + 1/4 * t 2) ∧
      concaveModel.profit t 1 = 2 - t 1 := by
  obtain ⟨h0, h1⟩ := payment_concaveModel t
  obtain ⟨r0, r1⟩ := expReward_concaveModel
  constructor
  · show expReward concaveModel 0 - concaveModel.payment t 0 = _
    rw [r0, h0]
  · show expReward concaveModel 1 - concaveModel.payment t 1 = _
    rw [r1, h1]

theorem implements_linear_half : Implements concaveModel (linearWage concaveModel (1/2)) 1 := by
  obtain ⟨r0, r1⟩ := expReward_concaveModel
  obtain ⟨c0, c1⟩ := cost_vals
  refine (implements_linearWage_iff_onUpperEnvelopeWelfare concaveModel _ 1).2
    ⟨by rw [r1, c1]; norm_num, Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  all_goals simp only [r0, r1, c0, c1]
  all_goals norm_num

theorem implements_linear_zero : Implements concaveModel (linearWage concaveModel 0) 0 := by
  obtain ⟨r0, r1⟩ := expReward_concaveModel
  obtain ⟨c0, c1⟩ := cost_vals
  refine (implements_linearWage_iff_onUpperEnvelopeWelfare concaveModel _ 0).2
    ⟨by rw [r0, c0]; norm_num, Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  all_goals simp only [r0, r1, c0, c1]
  all_goals norm_num

theorem ALG_eq : ALG concaveModel = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← CURat_zero]
    refine (isLUB_CURat concaveModel 0).2 ?_
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨a, ha, hpay⟩ := exists_implements_payoff hα 0
    obtain ⟨h0, h1⟩ := expTransfer_vals 0
    obtain ⟨r0, r1⟩ := expReward_concaveModel
    simp only [curvedTransform_zero_left, mul_zero, Real.exp_zero] at h0 h1
    rw [hpay]
    fin_cases a
    · simp only [Fin.zero_eta, r0, h0]; nlinarith
    · simp only [Fin.mk_one, r1, h1]
      have e := (br1_iff α 0).1 ha.1.1
      simp only [curvedTransform_zero_left, mul_zero, Real.exp_zero] at e
      linarith
  · have := payoff_le_ALG (M := concaveModel) (α := 1/2) (by norm_num)
    rwa [payoff_linearWage_of_implements implements_linear_half, expReward_concaveModel.2,
      show (1 - 1/2 : ℝ) * 2 = 1 by norm_num] at this

end ExConcave

open ExConcave

/-- **main.tex Example 36 (concavity helps; `α > 1`; supremum not attained), setting and linear
part.** `R_G = 1`, `R_A = 2`. `A` needs `α = 0.5`, giving `1`; `α = 0` gives `R_G = 1`; `LIN = 1`. -/
def ex_concave_linear : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    IsSetting M ∧ expReward M 0 = 1 ∧ expReward M 1 = 2 ∧
    IsLeast {α | 0 ≤ α ∧ M.BestResponse (linearWage M α) 1} (1/2) ∧
    Implements M (linearWage M (1/2)) 1 ∧ payoff M (linearWage M (1/2)) = 1 ∧
    Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧ ALG M = 1

theorem ex_concave_linear_verdict : ex_concave_linear := by
  intro M hM
  obtain rfl := eq_concaveModel hM
  obtain ⟨r0, r1⟩ := expReward_concaveModel
  obtain ⟨c0, c1⟩ := cost_vals
  refine ⟨isSetting_concaveModel, r0, r1, ⟨⟨by norm_num, ?_⟩, ?_⟩, implements_linear_half, ?_,
    implements_linear_zero, ?_, ALG_eq⟩
  · refine bestResponse_linearWage_iff.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [r0, r1, c0, c1] <;> norm_num
  · rintro α ⟨-, hbr⟩
    have := bestResponse_linearWage_iff.1 hbr 0
    rw [r0, r1, c0, c1] at this
    linarith
  · rw [payoff_linearWage_of_implements implements_linear_half, r1]; norm_num
  · rw [payoff_linearWage_of_implements implements_linear_zero, r0]; norm_num

/-- **main.tex Example 36, curved part.** `ρ_{GA}(λ) = φ_λ(4)/(4 φ_λ(2)) = (1 + e^{2λ})/4`, so
`U_A(λ) = 2 − 2/(3 − e^{2λ})` (on `Λ_A`), which is decreasing in `λ` (read: strictly, fix
pass 2) and tends to `4/3` as
`λ → −∞`; the limit contract is the "any success" bonus `β = 2/3` of Prop 4(c). The implementing
`α` is `0.60` at `λ = −0.5`, `2.0` at `λ = −3` and `6.7` at `λ = −10`: it exceeds `1` and
diverges.

The implementing `α` is `minCurvedShare`; in closed form it is
`2|λ|/((3 − e^{2λ})(1 − e^{2λ}))`. The three values are stated exactly and with main.tex's
rounding. -/
def ex_concave_curved : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    (∀ lam : ℝ, transferRatio M lam 0 1 = (1 + Real.exp (2 * lam)) / 4) ∧
    (∀ lam ∈ curvatureSet M 1, curvedUtility M lam 1 = 2 - 2 / (3 - Real.exp (2 * lam))) ∧
    StrictAntiOn (fun lam => curvedUtility M lam 1) (curvatureSet M 1) ∧
    Tendsto (fun lam => curvedUtility M lam 1) atBot (𝓝 (4/3)) ∧
    (∀ j, Tendsto (fun lam => curvedWage M (minCurvedShare M lam 1) lam j) atBot
      (𝓝 (if 0 < M.reward j then 2/3 else 0))) ∧
    minCurvedShare M (-1/2) 1 = 1 / ((3 - Real.exp (-1)) * (1 - Real.exp (-1))) ∧
    minCurvedShare M (-3) 1 = 6 / ((3 - Real.exp (-6)) * (1 - Real.exp (-6))) ∧
    minCurvedShare M (-10) 1 = 20 / ((3 - Real.exp (-20)) * (1 - Real.exp (-20))) ∧
    |minCurvedShare M (-1/2) 1 - 60/100| < 5/1000 ∧
    |minCurvedShare M (-3) 1 - 2| < 5/100 ∧
    |minCurvedShare M (-10) 1 - 67/10| < 5/100 ∧
    Tendsto (fun lam => minCurvedShare M lam 1) atBot atTop

theorem ex_concave_curved_verdict : ex_concave_curved := by
  intro M hM
  obtain rfl := eq_concaveModel hM
  -- the three shares in closed form
  have s1 : minCurvedShare concaveModel (-1/2) 1 =
      1 / ((3 - Real.exp (-1)) * (1 - Real.exp (-1))) := by
    rw [minCurvedShare_of_neg (by norm_num)]; norm_num
  have s2 : minCurvedShare concaveModel (-3) 1 =
      6 / ((3 - Real.exp (-6)) * (1 - Real.exp (-6))) := by
    rw [minCurvedShare_of_neg (by norm_num)]; norm_num
  have s3 : minCurvedShare concaveModel (-10) 1 =
      20 / ((3 - Real.exp (-20)) * (1 - Real.exp (-20))) := by
    rw [minCurvedShare_of_neg (by norm_num)]; norm_num
  obtain ⟨w1, w2⟩ := exp_neg_one_bounds
  have w6 : Real.exp (-6) < 0.3704 ^ 6 := by simpa using exp_neg_nat_lt 6 (by norm_num)
  have w20 : Real.exp (-20) < 0.3704 ^ 20 := by simpa using exp_neg_nat_lt 20 (by norm_num)
  norm_num at w6 w20
  have p6 := Real.exp_pos (-6)
  have p20 := Real.exp_pos (-20)
  refine ⟨fun lam => ?_, fun lam h => curvedUtility_one h, ?_, tendsto_curvedUtility, ?_, s1, s2,
    s3, ?_, ?_, ?_, ?_⟩
  · have hg : 0 < curvedTransform lam 2 := curvedTransform_pos two_pos
    rw [transferRatio, (expTransfer_vals lam).1, (expTransfer_vals lam).2]
    field_simp
  · intro a ha b hb hab
    simp only
    rw [curvedUtility_one ha, curvedUtility_one hb]
    rw [mem_curvatureSet_one_iff] at ha hb
    have hv : Real.exp (2 * a) < Real.exp (2 * b) := Real.exp_lt_exp.2 (by linarith)
    have : 2 / (3 - Real.exp (2 * a)) < 2 / (3 - Real.exp (2 * b)) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  · intro j
    fin_cases j
    · simp [curvedWage, reward_concaveModel, curvedTransform_zero_right]
    · simp only [Fin.mk_one, reward_concaveModel, Matrix.cons_val_one, Matrix.cons_val_zero,
        show (0 : ℝ) < 2 by norm_num, ite_true]
      refine tendsto_two_div.congr' ((eventually_lt_atBot 0).mono fun lam hl => ?_)
      have hg : 0 < curvedTransform lam 2 := curvedTransform_pos two_pos
      have h3 : 0 < 3 - Real.exp (2 * lam) := by linarith [exp_two_mul_lt_one hl]
      dsimp only [curvedWage]
      rw [(share_payment_one (by linarith)).1]
      simp only [reward_concaveModel, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
    · simp only [Fin.reduceFinMk, reward_concaveModel, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, show (0 : ℝ) < 4 by norm_num, ite_true]
      have hlim : Tendsto (fun lam : ℝ => 2 * (1 + Real.exp (2 * lam)) / (3 - Real.exp (2 * lam)))
          atBot (𝓝 (2/3)) := by
        have := ((tendsto_const_nhds (x := (2 : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_exp_two_mul)).div
          ((tendsto_const_nhds (x := (3 : ℝ))).sub tendsto_exp_two_mul) (by norm_num)
        rwa [show (2 : ℝ) * (1 + 0) / (3 - 0) = 2/3 by norm_num] at this
      refine hlim.congr' ((eventually_lt_atBot 0).mono fun lam hl => ?_)
      have hg : 0 < curvedTransform lam 2 := curvedTransform_pos two_pos
      have h3 : 0 < 3 - Real.exp (2 * lam) := by linarith [exp_two_mul_lt_one hl]
      dsimp only [curvedWage]
      rw [(share_payment_one (by linarith)).1]
      simp only [reward_concaveModel, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        curvedTransform_four]
      field_simp
  · rw [s1, abs_lt]
    have hD : 0 < (3 - Real.exp (-1)) * (1 - Real.exp (-1)) := by
      apply mul_pos <;> linarith
    have k1 : 1 / ((3 - Real.exp (-1)) * (1 - Real.exp (-1))) < 605/1000 := by
      rw [div_lt_iff₀ hD]; nlinarith
    have k2 : 595/1000 < 1 / ((3 - Real.exp (-1)) * (1 - Real.exp (-1))) := by
      rw [lt_div_iff₀ hD]; nlinarith
    constructor <;> linarith
  · rw [s2, abs_lt]
    have hD : 0 < (3 - Real.exp (-6)) * (1 - Real.exp (-6)) := by
      apply mul_pos <;> linarith
    have k1 : 6 / ((3 - Real.exp (-6)) * (1 - Real.exp (-6))) < 205/100 := by
      rw [div_lt_iff₀ hD]; nlinarith
    have k2 : 195/100 < 6 / ((3 - Real.exp (-6)) * (1 - Real.exp (-6))) := by
      rw [lt_div_iff₀ hD]; nlinarith
    constructor <;> linarith
  · rw [s3, abs_lt]
    have hD : 0 < (3 - Real.exp (-20)) * (1 - Real.exp (-20)) := by
      apply mul_pos <;> linarith
    have k1 : 20 / ((3 - Real.exp (-20)) * (1 - Real.exp (-20))) < 675/100 := by
      rw [div_lt_iff₀ hD]; nlinarith
    have k2 : 665/100 < 20 / ((3 - Real.exp (-20)) * (1 - Real.exp (-20))) := by
      rw [lt_div_iff₀ hD]; nlinarith
    constructor <;> linarith
  · have ht : Tendsto (fun lam : ℝ => (-2/3) * lam) atBot atTop :=
      tendsto_id.const_mul_atBot_of_neg (by norm_num)
    refine tendsto_atTop_mono' atBot ((eventually_lt_atBot 0).mono fun lam hl => ?_) ht
    have hv1 := exp_two_mul_lt_one hl
    have hv0 := Real.exp_pos (2 * lam)
    dsimp only
    rw [minCurvedShare_of_neg hl, show (-2/3) * lam = -2 * lam / 3 by ring]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos (by linarith) (by linarith))
      (by nlinarith)

/-- **main.tex Example 36, values.** `LIN = 1 < CUR = MON = 4/3 < OPT = 3/2`; the optimal contract
pays `0.5` on the middle outcome only and is not monotone; and `μ_{A,2}/R_A = 2 < μ_{G,2}/R_G = 4`
(consistently with Cor 25). -/
def ex_concave_values : Prop :=
  ∀ M : Model (Fin 2) (Fin 3), IsConcaveExample M →
    ALG M = 1 ∧ CUR M = 4/3 ∧ MON M = 4/3 ∧ OPT M = 3/2 ∧
    (∀ t, IsOptimalContract M t ↔ t = ![0, 1/2, 0]) ∧ ¬ Monotone (![0, 1/2, 0] : Fin 3 → ℝ) ∧
    moment M 2 1 / expReward M 1 = 2 ∧ moment M 2 0 / expReward M 0 = 4

theorem ex_concave_values_verdict : ex_concave_values := by
  intro M hM
  obtain rfl := eq_concaveModel hM
  obtain ⟨r0, r1⟩ := expReward_concaveModel
  have hr := isSetting_concaveModel.1
  have hz := isSetting_concaveModel.2.2.2
  have hmono : Monotone concaveModel.reward := by
    intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> norm_num [reward_concaveModel]
  have hCUR : CUR concaveModel = 4/3 := by
    refine le_antisymm ((isLUB_CUR concaveModel).2 ?_) ?_
    · rintro _ ⟨α, lam, hα, rfl⟩
      exact (payoff_lt hα lam).le
    · exact le_of_tendsto tendsto_curvedUtility ((eventually_lt_atBot 0).mono fun lam hl =>
        curvedUtility_le_CUR isSetting_concaveModel (mem_of_neg hl))
  -- the optimal contract `(0, 1/2, 0)`
  have hstar : Implements concaveModel ![0, 1/2, 0] 1 ∧ payoff concaveModel ![0, 1/2, 0] = 3/2 := by
    obtain ⟨u0, u1⟩ := agentUtility_vals ![0, 1/2, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at u0 u1
    have hbr : concaveModel.BestResponse ![0, 1/2, 0] 1 :=
      Fin.forall_fin_two.2 ⟨by rw [u0, u1]; norm_num, le_rfl⟩
    have hw : ∀ b, welfare concaveModel b ≤ welfare concaveModel 1 := by
      refine Fin.forall_fin_two.2 ⟨?_, le_rfl⟩
      simp only [welfare, r0, r1, cost_vals.1, cost_vals.2]; norm_num
    obtain ⟨himp, hpay⟩ := implements_of_full_extraction hbr (by rw [u1]; norm_num) hw
    refine ⟨himp, hpay.trans ?_⟩
    simp only [welfare, r1, cost_vals.2]; norm_num
  have hLLstar : Model.LimitedLiability (![0, 1/2, 0] : Fin 3 → ℝ) := fun j => by
    fin_cases j <;> norm_num
  have hOPT : OPT concaveModel = 3/2 := by
    refine le_antisymm ((isLUB_OPT (M := concaveModel)).2 ?_)
      (hstar.2 ▸ payoff_le_OPT hLLstar)
    rintro _ ⟨t, hLL, rfl⟩
    refine payoff_le_of_forall_implements (by norm_num) fun a ha => ?_
    obtain ⟨p0, p1⟩ := profit_vals t
    obtain ⟨u0, u1⟩ := agentUtility_vals t
    have h0 := hLL 0
    have h2 := hLL 2
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · rw [p0]; linarith
    · rw [p1]
      have := ha.1.1 0
      rw [u0, u1] at this
      linarith
  refine ⟨ALG_eq, hCUR, ?_, hOPT, fun t => ⟨fun ⟨hLL, hpay⟩ => ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine le_antisymm ((isLUB_MON (M := concaveModel)).2 ?_) (hCUR ▸ CUR_le_MON concaveModel hr hmono)
    rintro _ ⟨t, ⟨hLL, htm⟩, rfl⟩
    refine payoff_le_of_forall_implements (by norm_num) fun a ha => ?_
    obtain ⟨p0, p1⟩ := profit_vals t
    obtain ⟨u0, u1⟩ := agentUtility_vals t
    have h0 := hLL 0
    have h2 := hLL 2
    have h12 : t 1 ≤ t 2 := htm (show (1 : Fin 3) ≤ 2 by decide)
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · rw [p0]; linarith
    · rw [p1]
      have := ha.1.1 0
      rw [u0, u1] at this
      linarith
  · rw [hOPT] at hpay
    obtain ⟨a, ha⟩ := exists_implements hz hLL
    rw [payoff_eq ha] at hpay
    obtain ⟨p0, p1⟩ := profit_vals t
    obtain ⟨u0, u1⟩ := agentUtility_vals t
    have h0 := hLL 0
    have h2 := hLL 2
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · rw [p0] at hpay; linarith
    · rw [p1] at hpay
      have := ha.1.1 0
      rw [u0, u1] at this
      funext j
      fin_cases j <;> simp <;> linarith
  · rintro rfl
    exact ⟨hLLstar, hstar.2.trans hOPT.symm⟩
  · intro h
    have := h (show (1 : Fin 3) ≤ 2 by decide)
    norm_num at this
  · rw [moment, (payment_concaveModel _).2, r1]
    simp [reward_concaveModel]; norm_num
  · rw [moment, (payment_concaveModel _).1, r0]
    simp [reward_concaveModel]; norm_num

end CurvedContracts
