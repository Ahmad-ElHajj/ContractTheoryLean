/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Corollary6
public import LinearContractTheory.Results.Theorem6
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Port of DRT Corollary 6

Source: DRT Cor 6 (PORTING #32, group G1).
Blueprint: `blueprint/curved/PortCorollary6.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary6_a`: open (PORTING); see the `-- OPEN` comment.
* `port_corollary6_b`: unclear (PORTING).

Settled (both **proved**):

* `n ≤ 2`: Stage B's `corollary6` instance (`n/2 ≤ 1`).
* `n = 3` (new): `PortCorollary6.lotModel`, a point-mass ladder `x = (1, 3)` topped by a lottery
  action (`15/16` on reward `3`, `1/16` on reward `11`); `CUR = 1` for every `(α, λ)` and
  `OPT ≥ 3/2`. Convex contracts overpay on the lottery outcome, concave ones on outcome `0`.
* `n ≥ 4`: the blueprint's construction, `PortCorollary6.bigModel`: DRT's Thm 6 model with its top
  outcome split into `n − 3` outcomes, `q = 2 + 1/(2(n − 2))`, `δ = 1/(9n²)`.
* (b) follows from (a): `CURat λ ≤ CUR`, and `CURat λ ≥ 1` since all rewards are at least `1`
  (`PortCorollary6.one_le_CURat`).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortCorollary6

/-! ### `n = 3`: a point-mass ladder topped by a lottery action

Outcomes have rewards `x = (1, 3, 11)`. Action `0` (cost `0`) and action `1` (cost `3/2`) are point
masses on outcomes `0` and `1`; action `2` (cost `5/2`) puts mass `15/16` on outcome `1` and `1/16`
on the lottery outcome `2`. Expected rewards are `(1, 3, 7/2)`, welfare `(1, 3/2, 1)`.
Paying `3/2` on outcome `1` implements action `1` (`OPT ≥ 3/2`). A curved contract implements
action `1` only if `α (φ(3) − φ(1)) ≥ 3/2` (against action `0`) and `α (φ(11) − φ(3)) ≤ 16`
(against the lottery): convex contracts (`e^λ` large) pay too much on the lottery outcome, and
concave ones too much on outcome `0`. So every curved contract earns at most `1` (`CUR = 1`). -/


/-- The law matrix of the `n = 3` witness. -/
noncomputable def lotVec : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 15 / 16, 1 / 16]]

theorem lotVec_nonneg (a j : Fin 3) : 0 ≤ lotVec a j := by
  fin_cases a <;> fin_cases j <;> norm_num [lotVec]

theorem lotVec_sum (a : Fin 3) : ∑ j, lotVec a j = 1 := by
  fin_cases a <;> norm_num [lotVec, Fin.sum_univ_three]

noncomputable def lotModel : Model (Fin 3) (Fin 3) where
  law a := simplexOfFun (lotVec a) (lotVec_nonneg a) (lotVec_sum a)
  cost := ![0, 3 / 2, 5 / 2]
  cost_nonneg a := by fin_cases a <;> norm_num
  reward := ![1, 3, 11]

theorem payment_lotModel_zero (t : Fin 3 → ℝ) : lotModel.payment t 0 = t 0 := by
  simp [Model.payment, lotModel, expectedUtility_simplexOfFun, Fin.sum_univ_three, lotVec]

theorem payment_lotModel_one (t : Fin 3 → ℝ) : lotModel.payment t 1 = t 1 := by
  simp [Model.payment, lotModel, expectedUtility_simplexOfFun, Fin.sum_univ_three, lotVec]

theorem payment_lotModel_two (t : Fin 3 → ℝ) :
    lotModel.payment t 2 = 15 / 16 * t 1 + 1 / 16 * t 2 := by
  simp [Model.payment, lotModel, expectedUtility_simplexOfFun, Fin.sum_univ_three, lotVec]

theorem weights_lotModel (a j : Fin 3) : (lotModel.law a).weights j = lotVec a j := by
  simp [lotModel, simplexOfFun_weights]

theorem expReward_lotModel :
    expReward lotModel 0 = 1 ∧ expReward lotModel 1 = 3 ∧ expReward lotModel 2 = 7 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [expReward, payment_lotModel_zero]; rfl
  · rw [expReward, payment_lotModel_one]; rfl
  · rw [expReward, payment_lotModel_two]; simp [lotModel]; norm_num

theorem expReward_lotModel_eq (a : Fin 3) : expReward lotModel a = ![1, 3, 7 / 2] a := by
  obtain ⟨h0, h1, h2⟩ := expReward_lotModel
  fin_cases a <;> simp [h0, h1, h2]

theorem cost_lotModel (a : Fin 3) : lotModel.cost a = ![0, 3 / 2, 5 / 2] a := rfl

theorem cost_lotModel_zero : lotModel.cost 0 = 0 := rfl

theorem cost_lotModel_one : lotModel.cost 1 = 3 / 2 := rfl

theorem cost_lotModel_two : lotModel.cost 2 = 5 / 2 := rfl

theorem strictMono_reward_lotModel : StrictMono lotModel.reward := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> norm_num [lotModel]

theorem isMLRPSetting_lotModel : IsMLRPSetting lotModel := by
  have hR := expReward_lotModel_eq
  refine ⟨⟨⟨fun j => ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩, strictMono_reward_lotModel.monotone, ?_⟩,
    strictMono_reward_lotModel, ?_⟩
  · fin_cases j <;> simp [lotModel]
  · intro a b h
    rw [hR, hR] at h
    revert h
    fin_cases a <;> fin_cases b <;> norm_num
  · intro a b h
    rw [hR, hR] at h
    rw [cost_lotModel, cost_lotModel]
    revert h
    fin_cases a <;> fin_cases b <;> norm_num
  · refine ⟨1, fun b => ?_, fun a ha => ?_⟩
    · rw [hR, hR, cost_lotModel, cost_lotModel]
      fin_cases b <;> norm_num
    · have h1 := ha 1
      rw [hR, hR, cost_lotModel, cost_lotModel] at h1
      revert h1
      fin_cases a <;> norm_num
  · exact ⟨0, rfl⟩
  · intro j
    refine ⟨j, ?_⟩
    rw [weights_lotModel]
    fin_cases j <;> norm_num [lotVec]
  · intro a a' h j j' hjj'
    rw [cost_lotModel, cost_lotModel] at h
    simp only [weights_lotModel]
    revert h hjj'
    fin_cases a <;> fin_cases a' <;> fin_cases j <;> fin_cases j' <;> norm_num [lotVec]


/-- The polynomial core of the `n = 3` bound: with `w = α φ_λ(1) ≥ 0` and `s = e^λ`, the two
incentive constraints of the middle action force its payment `w (1 + s + s²)` up to `2`. -/
theorem two_le_of_ic {w s : ℝ} (hw : 0 ≤ w) (h0 : 3 / 2 ≤ w * (s + s ^ 2))
    (h2 : w * (s ^ 3 + s ^ 4 + s ^ 5 + s ^ 6 + s ^ 7 + s ^ 8 + s ^ 9 + s ^ 10) ≤ 16) :
    2 ≤ w * (1 + s + s ^ 2) := by
  by_contra hlt
  push Not at hlt
  have hw2 : w < 1 / 2 := by nlinarith
  have hss : 3 < s + s ^ 2 := by
    by_contra h
    push Not at h
    nlinarith
  have hu : 169 / 100 < s ^ 2 := by nlinarith
  have hT : s ^ 3 + s ^ 4 + s ^ 5 + s ^ 6 + s ^ 7 + s ^ 8 + s ^ 9 + s ^ 10 =
      (s + s ^ 2) * (s ^ 2 + (s ^ 2) ^ 2 + (s ^ 2) ^ 3 + (s ^ 2) ^ 4) := by ring
  generalize hu' : s ^ 2 = u at hu hT h0
  have hu2 : 28561 / 10000 < u ^ 2 := by nlinarith
  have hu3 : 4 < u ^ 3 := by nlinarith
  have hu4 : 8 < u ^ 4 := by nlinarith
  have hTpos : 32 / 3 < u + u ^ 2 + u ^ 3 + u ^ 4 := by linarith
  rw [hT, ← mul_assoc] at h2
  nlinarith [mul_le_mul_of_nonneg_right h0 (by linarith : (0 : ℝ) ≤ u + u ^ 2 + u ^ 3 + u ^ 4)]

theorem curvedTransform_three (lam : ℝ) :
    curvedTransform lam 3 =
      curvedTransform lam 1 * (1 + Real.exp lam + Real.exp lam ^ 2) := by
  have h := curvedTransform_natCast_mul lam 1 3
  simp only [Nat.cast_ofNat, mul_one, Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]
  ring

theorem curvedTransform_eleven (lam : ℝ) :
    curvedTransform lam 11 =
      curvedTransform lam 1 * (1 + Real.exp lam + Real.exp lam ^ 2 + Real.exp lam ^ 3 +
        Real.exp lam ^ 4 + Real.exp lam ^ 5 + Real.exp lam ^ 6 + Real.exp lam ^ 7 +
        Real.exp lam ^ 8 + Real.exp lam ^ 9 + Real.exp lam ^ 10) := by
  have h := curvedTransform_natCast_mul lam 1 11
  simp only [Nat.cast_ofNat, mul_one, Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]
  ring

theorem expTransfer_lotModel (lam : ℝ) :
    expTransfer lotModel lam 0 = curvedTransform lam 1 ∧
      expTransfer lotModel lam 1 = curvedTransform lam 3 ∧
      expTransfer lotModel lam 2 =
        15 / 16 * curvedTransform lam 3 + 1 / 16 * curvedTransform lam 11 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [expTransfer, payment_lotModel_zero]; simp [lotModel]
  · rw [expTransfer, payment_lotModel_one]; simp [lotModel]
  · rw [expTransfer, payment_lotModel_two]; simp [lotModel]

/-- Every curved contract earns at most `1` on the `n = 3` witness. -/
theorem profit_le_one {α lam : ℝ} (hα : 0 ≤ α) {a : Fin 3}
    (ha : Implements lotModel (curvedWage lotModel α lam) a) :
    lotModel.profit (curvedWage lotModel α lam) a ≤ 1 := by
  have hW := lotModel.profit_le_observable ha.2
  obtain ⟨hR0, hR1, hR2⟩ := expReward_lotModel
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · have : lotModel.payment lotModel.reward 0 = 1 := hR0
    rw [this, cost_lotModel_zero] at hW
    linarith
  · have hbr := (bestResponse_curvedWage_iff lotModel lam).1 ha.1.1
    obtain ⟨hΦ0, hΦ1, hΦ2⟩ := expTransfer_lotModel lam
    have h0 := hbr 0
    have h2 := hbr 2
    simp only [hΦ0, hΦ1, hΦ2, curvedTransform_three, curvedTransform_eleven] at h0 h2
    simp only [lotModel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h2
    rw [profit_curvedWage, hR1, hΦ1, curvedTransform_three]
    have hφ : 0 ≤ curvedTransform lam 1 := curvedTransform_nonneg (by norm_num)
    have hw : 0 ≤ α * curvedTransform lam 1 := mul_nonneg hα hφ
    have key := two_le_of_ic (s := Real.exp lam) hw (by nlinarith) (by nlinarith)
    nlinarith
  · have : lotModel.payment lotModel.reward 2 = 7 / 2 := hR2
    rw [this, cost_lotModel_two] at hW
    linarith

theorem CUR_lotModel_le : CUR lotModel ≤ 1 :=
  (isLUB_CUR lotModel).2 (by
    rintro _ ⟨α, lam, hα, rfl⟩
    exact payoff_le_of_forall_implements zero_le_one fun a ha => profit_le_one hα ha)

theorem one_le_CUR_lotModel : 1 ≤ CUR lotModel := by
  have hM := isMLRPSetting_lotModel.1.1
  have hbr : lotModel.BestResponse (curvedWage lotModel 0 0) 0 := by
    refine (bestResponse_curvedWage_iff lotModel 0).2 fun b => ?_
    fin_cases b <;> simp [lotModel] <;> norm_num
  have h := profit_le_payoff_curvedWage lotModel 0 hM le_rfl hbr
  rw [expReward_lotModel.1, zero_mul, sub_zero] at h
  exact h.trans (payoff_le_CUR lotModel 0 le_rfl)

theorem three_halves_le_OPT_lotModel : 3 / 2 ≤ OPT lotModel := by
  have hbr : lotModel.BestResponse (Pi.single 1 (3 / 2)) 1 := by
    refine (lotModel.bestResponse_iff _ _).2 fun j => ?_
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    all_goals
      simp only [payment_lotModel_zero, payment_lotModel_one, payment_lotModel_two,
        cost_lotModel_zero, cost_lotModel_one, cost_lotModel_two]
      norm_num
  have hU : lotModel.agentUtility (Pi.single 1 (3 / 2)) 1 = 0 := by
    rw [Model.agentUtility, payment_lotModel_one, cost_lotModel_one]
    simp
  have hW : ∀ b, welfare lotModel b ≤ welfare lotModel 1 := by
    intro b
    simp only [welfare, expReward_lotModel_eq, cost_lotModel]
    fin_cases b <;> norm_num
  obtain ⟨-, hpay⟩ := implements_of_full_extraction hbr hU hW
  have hLL : Model.LimitedLiability (Pi.single 1 (3 / 2) : Fin 3 → ℝ) := by
    intro j; fin_cases j <;> norm_num
  have := payoff_le_OPT (M := lotModel) hLL
  rw [hpay] at this
  simp only [welfare, expReward_lotModel_eq, cost_lotModel] at this
  norm_num at this
  linarith


/-! ### `n ≥ 4`: DRT's Thm 6 model with its top outcome split

`Theorem6.model m P` has `m + 3` actions and `4` outcomes. Splitting outcome `3` uniformly into
`m` outcomes with rewards averaging to `x₃` keeps every expected reward and every payment of a
lifted contract, and a monotone contract on the split model merges (averaging over the group)
into a monotone contract on `Theorem6.model` with the same payments. So
`CUR (split) ≤ MON (split) ≤ MON (Theorem6.model) ≤ 1 + 2 (m + 3) δ` and
`OPT (split) ≥ OPT (Theorem6.model) ≥ 1 + (m + 1)(1 − 1/q) + δ/2`; with `q = 2 + 1/(2(m + 1))`
and `δ = 1/(9 (m + 3)²)` the ratio is at least `(m + 3)/2`, and the rewards stay below
`q^(m+1) + 1 ≤ 2^(m+2)` (`blueprint/curved/PortCorollary6.md`). -/


theorem sum_fin_add_three {m : ℕ} (f : Fin (m + 3) → ℝ) :
    ∑ j, f j = f 0 + f 1 + f 2 + ∑ i : Fin m, f ⟨i + 3, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [add_assoc]
  rfl

theorem sum_fin_val (m : ℕ) : ∑ i : Fin m, ((i : ℕ) : ℝ) = m * (m - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) m]
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The coarsening `Fin (m + 3) → Fin 4`, `j ↦ min j 3`. -/
def coarse {m : ℕ} (j : Fin (m + 3)) : Fin 4 := ⟨min (j : ℕ) 3, by omega⟩

/-- The weight of outcome `j` inside its fibre: `1` on outcomes `0, 1, 2`, and `1/m` on each of
the `m` outcomes `3, …, m + 2` that split outcome `3`. -/
noncomputable def splitW (m : ℕ) (j : Fin (m + 3)) : ℝ := if (j : ℕ) < 3 then 1 else (m : ℝ)⁻¹


variable {A : Type*} (M : Model A (Fin 4)) (m : ℕ) (θ : ℝ)

theorem coarse_val {m : ℕ} (j : Fin (m + 3)) : ((coarse j : Fin 4) : ℕ) = min (j : ℕ) 3 := rfl

theorem coarse_zero : coarse (0 : Fin (m + 3)) = 0 := rfl
theorem coarse_one : coarse (1 : Fin (m + 3)) = 1 := rfl
theorem coarse_two : coarse (2 : Fin (m + 3)) = 2 := rfl
theorem coarse_group (i : Fin m) : coarse (⟨i + 3, by omega⟩ : Fin (m + 3)) = 3 := by
  ext; simp [coarse]

theorem splitW_zero : splitW m 0 = 1 := by simp [splitW]
theorem splitW_one : splitW m 1 = 1 := by simp [splitW]
theorem val_two_lt : ((2 : Fin (m + 3)) : ℕ) < 3 := by
  rw [show ((2 : Fin (m + 3)) : ℕ) = 2 from rfl]; norm_num

theorem splitW_two : splitW m 2 = 1 := by
  simp only [splitW, val_two_lt, ↓reduceIte]
theorem splitW_group (i : Fin m) : splitW m ⟨i + 3, by omega⟩ = (m : ℝ)⁻¹ := by simp [splitW]

theorem splitW_nonneg (j : Fin (m + 3)) : 0 ≤ splitW m j := by
  unfold splitW; split_ifs <;> positivity

theorem splitW_pos (hm : 0 < m) (j : Fin (m + 3)) : 0 < splitW m j := by
  unfold splitW; split_ifs <;> positivity

/-- Merge a contract on the split outcomes into one on `Fin 4`: average over the group. -/
noncomputable def merge (t : Fin (m + 3) → ℝ) : Fin 4 → ℝ :=
  ![t 0, t 1, t 2, (m : ℝ)⁻¹ * ∑ i : Fin m, t ⟨i + 3, by omega⟩]

theorem merge_zero (t : Fin (m + 3) → ℝ) : merge m t 0 = t 0 := rfl
theorem merge_one (t : Fin (m + 3) → ℝ) : merge m t 1 = t 1 := rfl
theorem merge_two (t : Fin (m + 3) → ℝ) : merge m t 2 = t 2 := rfl
theorem merge_three (t : Fin (m + 3) → ℝ) :
    merge m t 3 = (m : ℝ)⁻¹ * ∑ i : Fin m, t ⟨i + 3, by omega⟩ := rfl

theorem fin4_cases (o : Fin 4) : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by
  fin_cases o <;> simp

theorem payment_fin4 (t : Fin 4 → ℝ) (a : A) :
    M.payment t a = (M.law a).weights 0 * t 0 + (M.law a).weights 1 * t 1 +
      (M.law a).weights 2 * t 2 + (M.law a).weights 3 * t 3 := by
  simp [Model.payment, expectedUtility, Fin.sum_univ_four]

theorem splitWeights_sum (hm : 0 < m) (a : A) :
    ∑ j, (M.law a).weights (coarse j) * splitW m j = 1 := by
  rw [sum_fin_add_three]
  simp only [coarse_zero, coarse_one, coarse_two, coarse_group, splitW_zero, splitW_one,
    splitW_two, splitW_group, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := (M.law a).total_of_fintype
  rw [Fin.sum_univ_four] at h
  field_simp
  linarith

/-- The split model: outcome `3` of `M` is split uniformly into `m` outcomes with rewards
`x₃ + θ (i − (m − 1)/2)`, `i < m`, which average to `x₃`. -/
noncomputable def split (hm : 0 < m) : Model A (Fin (m + 3)) where
  law a := simplexOfFun (fun j => (M.law a).weights (coarse j) * splitW m j)
    (fun j => mul_nonneg ((M.law a).nonneg _) (splitW_nonneg m j)) (splitWeights_sum M m hm a)
  cost := M.cost
  cost_nonneg := M.cost_nonneg
  reward j := M.reward (coarse j) + if (j : ℕ) < 3 then 0 else θ * ((j : ℝ) - 3 - ((m : ℝ) - 1) / 2)

variable {M m θ}

theorem split_weights (hm : 0 < m) (a : A) (j : Fin (m + 3)) :
    ((split M m θ hm).law a).weights j = (M.law a).weights (coarse j) * splitW m j := by
  simp [split, simplexOfFun_weights]

theorem payment_split (hm : 0 < m) (t : Fin (m + 3) → ℝ) (a : A) :
    (split M m θ hm).payment t a = M.payment (merge m t) a := by
  rw [payment_fin4]
  simp only [Model.payment, expectedUtility, split_weights]
  rw [sum_fin_add_three]
  simp only [coarse_zero, coarse_one, coarse_two, coarse_group, splitW_zero, splitW_one,
    splitW_two, splitW_group, mul_one, merge, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Finset.mul_sum]
  ring_nf

theorem merge_comp_coarse (hm : 0 < m) (t : Fin 4 → ℝ) : merge m (t ∘ coarse) = t := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext o
  obtain rfl | rfl | rfl | rfl := fin4_cases o
  · rfl
  · rfl
  · rfl
  · rw [merge_three]
    simp only [Function.comp_apply, coarse_group, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem split_reward_of_lt (hm : 0 < m) {j : Fin (m + 3)} (hj : (j : ℕ) < 3) :
    (split M m θ hm).reward j = M.reward (coarse j) := by
  simp [split, hj]

theorem split_reward_group (hm : 0 < m) (i : Fin m) :
    (split M m θ hm).reward ⟨i + 3, by omega⟩ = M.reward 3 + θ * ((i : ℝ) - ((m : ℝ) - 1) / 2) := by
  simp only [split, coarse_group, show ¬ ((i : ℕ) + 3 < 3) by omega, ite_false]
  push_cast
  ring

theorem merge_reward (hm : 0 < m) : merge m (split M m θ hm).reward = M.reward := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext o
  obtain rfl | rfl | rfl | rfl := fin4_cases o
  · rw [merge_zero, split_reward_of_lt hm (by simp)]; rfl
  · rw [merge_one, split_reward_of_lt hm (by simp)]; rfl
  · rw [merge_two, split_reward_of_lt hm (val_two_lt m)]; rfl
  · rw [merge_three]
    simp only [split_reward_group]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_fin_val, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring_nf


theorem expReward_split (hm : 0 < m) (a : A) : expReward (split M m θ hm) a = expReward M a := by
  rw [expReward, payment_split, merge_reward]; rfl

theorem payment_split_comp (hm : 0 < m) (t : Fin 4 → ℝ) (a : A) :
    (split M m θ hm).payment (t ∘ coarse) a = M.payment t a := by
  rw [payment_split, merge_comp_coarse hm]

theorem coarse_mono {j j' : Fin (m + 3)} (h : j ≤ j') : coarse j ≤ coarse j' := by
  rw [Fin.le_iff_val_le_val, coarse_val, coarse_val]
  exact min_le_min_right 3 (Fin.le_iff_val_le_val.1 h)

theorem coarse_val_of_lt {j : Fin (m + 3)} (hj : (j : ℕ) < 3) : ((coarse j : Fin 4) : ℕ) = j := by
  rw [coarse_val]; omega

theorem coarse_eq_three {j : Fin (m + 3)} (hj : ¬ (j : ℕ) < 3) : coarse j = 3 := by
  ext; rw [coarse_val]; simp; omega

theorem split_reward_of_not_lt (hm : 0 < m) {j : Fin (m + 3)} (hj : ¬ (j : ℕ) < 3) :
    (split M m θ hm).reward j = M.reward 3 + θ * ((j : ℝ) - 3 - ((m : ℝ) - 1) / 2) := by
  simp [split, hj, coarse_eq_three hj]

theorem strictMono_split_reward (hm : 0 < m) (hθ : 0 < θ) (hx : StrictMono M.reward)
    (hgap : θ * ((m : ℝ) - 1) / 2 < M.reward 3 - M.reward 2) :
    StrictMono (split M m θ hm).reward := by
  intro j j' hjj'
  have hv : (j : ℕ) < j' := hjj'
  by_cases hj : (j : ℕ) < 3 <;> by_cases hj' : (j' : ℕ) < 3
  · rw [split_reward_of_lt hm hj, split_reward_of_lt hm hj']
    apply hx
    rw [Fin.lt_def, coarse_val_of_lt hj, coarse_val_of_lt hj']
    exact hv
  · rw [split_reward_of_lt hm hj, split_reward_of_not_lt hm hj']
    have h1 : M.reward (coarse j) ≤ M.reward 2 := hx.monotone (by
      rw [Fin.le_iff_val_le_val, coarse_val_of_lt hj]; simp; omega)
    have h2 : (3 : ℝ) ≤ (j' : ℝ) := by exact_mod_cast (not_lt.1 hj')
    nlinarith
  · omega
  · rw [split_reward_of_not_lt hm hj, split_reward_of_not_lt hm hj']
    have : (j : ℝ) < (j' : ℝ) := by exact_mod_cast hv
    nlinarith

theorem split_reward_nonneg (hm : 0 < m) (hθ : 0 < θ)
    (hr : ∀ o, 0 ≤ M.reward o) (hgap : θ * ((m : ℝ) - 1) / 2 < M.reward 3 - M.reward 2)
    (j : Fin (m + 3)) : 0 ≤ (split M m θ hm).reward j := by
  by_cases hj : (j : ℕ) < 3
  · rw [split_reward_of_lt hm hj]; exact hr _
  · rw [split_reward_of_not_lt hm hj]
    have h2 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (not_lt.1 hj)
    nlinarith [hr 2]

theorem isMLRPSetting_split (hm : 0 < m) (hθ : 0 < θ) (hM : IsMLRPSetting M)
    (hgap : θ * ((m : ℝ) - 1) / 2 < M.reward 3 - M.reward 2) :
    IsMLRPSetting (split M m θ hm) := by
  obtain ⟨⟨⟨hr, hSA⟩, -, hreach⟩, hx, hmlrp⟩ := hM
  have hER : expReward (split M m θ hm) = expReward M := funext (expReward_split hm)
  have hsm := strictMono_split_reward hm hθ hx hgap
  refine ⟨⟨⟨split_reward_nonneg hm hθ hr hgap, ?_⟩, hsm.monotone, ?_⟩, hsm, ?_⟩
  · rw [hER]; exact hSA
  · intro j
    obtain ⟨a, ha⟩ := hreach (coarse j)
    exact ⟨a, by rw [split_weights]; exact mul_pos ha (splitW_pos m hm j)⟩
  · intro a a' hc j j' hjj'
    simp only [split_weights]
    have hw := mul_nonneg (splitW_nonneg m j) (splitW_nonneg m j')
    rcases (coarse_mono hjj'.le).lt_or_eq with hlt | heq
    · have := hmlrp a a' hc (coarse j) (coarse j') hlt
      nlinarith
    · rw [heq]
      nlinarith


theorem payoff_split_comp [Fintype A] (hm : 0 < m) (t : Fin 4 → ℝ) :
    payoff (split M m θ hm) (t ∘ coarse) = payoff M t :=
  payoff_congr (fun _ => rfl) (fun a => expReward_split hm a)
    (fun a => payment_split_comp hm t a)

theorem payoff_split_merge [Fintype A] (hm : 0 < m) (t : Fin (m + 3) → ℝ) :
    payoff (split M m θ hm) t = payoff M (merge m t) :=
  payoff_congr (fun _ => rfl) (fun a => expReward_split hm a) (fun a => payment_split hm t a)

/-- Lifting contracts along `coarse`: `OPT M ≤ OPT (split M)`. -/
theorem OPT_le_OPT_split [Fintype A] (hm : 0 < m) : OPT M ≤ OPT (split M m θ hm) :=
  isLUB_OPT.2 (by
    rintro _ ⟨t, ht, rfl⟩
    rw [← payoff_split_comp hm t]
    exact payoff_le_OPT fun j => ht _)

theorem merge_limitedLiability {t : Fin (m + 3) → ℝ} (ht : Model.LimitedLiability t) :
    Model.LimitedLiability (merge m t) := by
  intro o
  obtain rfl | rfl | rfl | rfl := fin4_cases o
  · exact ht _
  · exact ht _
  · exact ht _
  · rw [merge_three]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ht _)

theorem merge_monotone (hm : 0 < m) {t : Fin (m + 3) → ℝ} (ht : Monotone t) :
    Monotone (merge m t) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · exact ht (by simp)
  · exact ht (by rw [Fin.le_def, show ((2 : Fin (m + 3)) : ℕ) = 2 from rfl]; simp)
  · show t 2 ≤ merge m t 3
    rw [merge_three]
    have hle : ∀ i : Fin m, t 2 ≤ t ⟨i + 3, by omega⟩ := fun i =>
      ht (by rw [Fin.le_def, show ((2 : Fin (m + 3)) : ℕ) = 2 from rfl]; simp)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [le_inv_mul_iff₀ hm']
    linarith

/-- Merging contracts: `MON (split M) ≤ MON M`. -/
theorem MON_split_le [Fintype A] (hm : 0 < m) : MON (split M m θ hm) ≤ MON M :=
  isLUB_MON.2 (by
    rintro _ ⟨t, ⟨ht, hmono⟩, rfl⟩
    rw [payoff_split_merge hm t]
    exact payoff_le_MON (merge_limitedLiability ht) (merge_monotone hm hmono))


/-- Under A3, a setting whose expected rewards are all at least `1` has `CURat ≥ 1` at every
curvature: the zero contract implements the zero-cost action. -/
theorem one_le_CURat {A O : Type*} [Fintype A] [Fintype O] {M : Model A O} (hM : IsSetting M)
    (h1 : ∀ a, 1 ≤ expReward M a) (lam : ℝ) : 1 ≤ CURat M lam := by
  obtain ⟨z, hz⟩ := hM.hasZeroCostAction
  have hbr : M.BestResponse (curvedWage M 0 lam) z := by
    refine (bestResponse_curvedWage_iff M lam).2 fun b => ?_
    rw [hz, zero_mul, zero_mul]
    linarith [M.cost_nonneg b]
  have h := profit_le_payoff_curvedWage M lam hM le_rfl hbr
  rw [zero_mul, sub_zero] at h
  exact (h1 z).trans (h.trans (payoff_le_CURat M lam le_rfl))

/-- The parameters of the `n = m + 3 ≥ 4` witness: `q = 2 + 1/(2(m + 1))`, `δ = 1/(9 (m + 3)²)`. -/
noncomputable def params (m : ℕ) : Theorem6.Params where
  q := 2 + 1 / (2 * ((m : ℝ) + 1))
  δ := 1 / (9 * ((m : ℝ) + 3) ^ 2)
  two_le_q := by have : (0 : ℝ) ≤ 1 / (2 * ((m : ℝ) + 1)) := by positivity
                 linarith
  δ_pos := by positivity
  δ_le := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

/-- `q^(m+1) ≤ (4/3)·2^(m+1)` for `q = 2 + 1/(2(m+1))`. -/
theorem q_pow_le (m : ℕ) : (params m).q ^ (m + 1) ≤ 4 / 3 * 2 ^ (m + 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hq : (params m).q = 2 * (1 / (4 * ((m : ℝ) + 1)) + 1) := by
    simp only [params]; field_simp; ring
  rw [hq, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : (1 / (4 * ((m : ℝ) + 1)) + 1) ^ (m + 1) ≤ Real.exp (1 / (4 * ((m : ℝ) + 1))) ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  rw [← Real.exp_nat_mul] at h1
  have h2 : ((m + 1 : ℕ) : ℝ) * (1 / (4 * ((m : ℝ) + 1))) = 1 / 4 := by
    push_cast; field_simp
  rw [h2] at h1
  have h3 : Real.exp (1 / 4) < 4 / 3 := by
    have he : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt := Real.exp_one_lt_d9
    by_contra h
    push Not at h
    have : (4 / 3 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [he] at this
    norm_num at this hlt
    linarith
  linarith

theorem expReward_thm6_mem (m : ℕ) (a : Fin (m + 3)) :
    expReward (Theorem6.model m (params m)) a ∈
      Set.Icc 1 (Theorem6.bigX m (params m) + 1) := by
  set P := params m
  rw [Theorem6.expReward_eq]
  have hX := Theorem6.q_le_bigX m P
  have hδ := P.δ_pos
  have hδ2 := P.δ_le
  obtain h | h | h : (a : ℕ) ≤ m ∨ (a : ℕ) = m + 1 ∨ m + 1 < (a : ℕ) := by omega
  · rw [Theorem6.rewFn_of_le m P h]
    refine ⟨one_le_pow₀ P.one_le_q, ?_⟩
    have : P.q ^ (a : ℕ) ≤ P.q ^ (m + 1) := pow_le_pow_right₀ P.one_le_q (by omega)
    rw [Theorem6.bigX]; linarith
  · rw [h, Theorem6.rewFn_mid]
    constructor <;> linarith [P.two_le_q]
  · rw [Theorem6.rewFn_of_gt m P h]
    constructor <;> linarith [P.two_le_q]

/-- The `n ≥ 4` witness: DRT's Thm 6 model (with `m + 3` actions) with its top outcome split into
`m` outcomes. -/
noncomputable def bigModel (m : ℕ) (hm : 0 < m) : Model (Fin (m + 3)) (Fin (m + 3)) :=
  split (Theorem6.model m (params m)) m (1 / m) hm

theorem bigModel_spec (m : ℕ) (hm : 0 < m) :
    IsMLRPSetting (bigModel m hm) ∧
      (∀ a, expReward (bigModel m hm) a ∈ Set.Icc 1 (Theorem6.bigX m (params m) + 1)) ∧
      0 < CUR (bigModel m hm) ∧ (((m + 3 : ℕ) : ℝ) / 2) * CUR (bigModel m hm) ≤ OPT (bigModel m hm) := by
  set P := params m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ : (0 : ℝ) < 1 / m := by positivity
  have hgap : 1 / (m : ℝ) * ((m : ℝ) - 1) / 2 <
      (Theorem6.model m P).reward 3 - (Theorem6.model m P).reward 2 := by
    have h32 : (Theorem6.model m P).reward 3 - (Theorem6.model m P).reward 2 = 1 / 2 := by
      rw [Theorem6.reward_eq]; simp; ring
    rw [h32]
    have : 1 / (m : ℝ) * ((m : ℝ) - 1) = 1 - 1 / m := by field_simp
    rw [this]
    linarith
  have hMs := isMLRPSetting_split hm hθ (Theorem6.isMLRPSetting m P) hgap
  have hR : ∀ a, expReward (bigModel m hm) a ∈ Set.Icc 1 (Theorem6.bigX m P + 1) := fun a => by
    rw [bigModel, expReward_split]; exact expReward_thm6_mem m a
  refine ⟨hMs, hR, ?_, ?_⟩
  · exact one_pos.trans_le ((one_le_CURat hMs.1.1 (fun a => (hR a).1) 0).trans
      (CURat_le_CUR _ 0))
  · have hCUR : CUR (bigModel m hm) ≤ MON (bigModel m hm) :=
      CUR_le_MON _ hMs.1.1.1 hMs.2.1.monotone
    have hMON := (MON_split_le (M := Theorem6.model m P) (θ := 1 / m) hm).trans
      (Theorem6.MON_le m P)
    have hOPT := (Theorem6.OPT_ge m P).trans
      (OPT_le_OPT_split (M := Theorem6.model m P) (θ := 1 / m) hm)
    change CUR (bigModel m hm) ≤ _ at hCUR
    have key : (((m + 3 : ℕ) : ℝ) / 2) * (1 + 2 * (m + 3) * P.δ) ≤
        1 + (m + 1) * (1 - P.q⁻¹) + P.δ / 2 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hδ : P.δ = 1 / (9 * ((m : ℝ) + 3) ^ 2) := rfl
      have hq : P.q = 2 + 1 / (2 * ((m : ℝ) + 1)) := rfl
      have e1 : (((m + 3 : ℕ) : ℝ) / 2) * (1 + 2 * (m + 3) * P.δ) = ((m : ℝ) + 3) / 2 + 1 / 9 := by
        rw [hδ]; push_cast; field_simp
      have e2 : (1 : ℝ) - P.q⁻¹ = (2 * m + 3) / (4 * m + 5) := by
        rw [hq]; field_simp; ring
      have hδ0 : 0 ≤ P.δ / 2 := by have := P.δ_pos; positivity
      rw [e1, e2]
      have e3 : 1 + ((m : ℝ) + 1) * ((2 * m + 3) / (4 * m + 5)) - (((m : ℝ) + 3) / 2 + 1 / 9) =
          ((m : ℝ) - 1) / (18 * (4 * m + 5)) := by
        field_simp; ring
      have : 0 ≤ ((m : ℝ) - 1) / (18 * (4 * m + 5)) := by
        apply div_nonneg <;> [linarith; positivity]
      linarith
    have hpos : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) / 2 := by positivity
    calc (((m + 3 : ℕ) : ℝ) / 2) * CUR (bigModel m hm)
        ≤ (((m + 3 : ℕ) : ℝ) / 2) * (1 + 2 * (m + 3) * P.δ) :=
          mul_le_mul_of_nonneg_left (hCUR.trans hMON) hpos
      _ ≤ _ := key
      _ ≤ _ := hOPT


end PortCorollary6

-- OPEN: PORTING §5.3 (an instance of main.tex Open question 1). Trivial for `n ≤ 2`
-- (`n/2 ≤ 1`, `CUR ≤ OPT`); for `n ≥ 3` it needs an MLRP family with `n` outcomes, expected
-- rewards in `[1, H)` and `OPT ≥ (n/2) CUR`, and none is known.
/-- **Port of DRT Cor 6 (sup over λ).** (PORTING #32(a).) For every range `[1, H)` there is an
MLRP setting with `n = ⌈log₂ H⌉` actions and `n` outcomes, with all expected rewards in `[1, H)`,
where curved contracts lose a factor of at least `n/2`. -/
def port_corollary6_a : Prop :=
  ∀ H : ℝ, 1 < H → ∀ n : ℕ, n = ⌈Real.logb 2 H⌉₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < CUR M ∧ (n / 2) * CUR M ≤ OPT M

theorem port_corollary6_a_verdict : port_corollary6_a := by
  intro H hH n hn
  have hlog : 0 < Real.logb 2 H := Real.logb_pos (by norm_num) hH
  have hH0 : 0 < H := by linarith
  have hnlt : (n : ℝ) < Real.logb 2 H + 1 := hn ▸ Nat.ceil_lt_add_one hlog.le
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · -- `n ≤ 2`: DRT's instance (Stage B `corollary6`), with `n/2 ≤ 1`.
    obtain ⟨M, hM, hR, hALG, -⟩ := corollary6 H hH n hn
    have hr : ∀ j, 0 ≤ M.reward j := hM.1.1.1
    have hCUR : 0 < CUR M := hALG.trans_le (ALG_le_CUR M)
    refine ⟨M, hM, hR, hCUR, ?_⟩
    have hn2 : (n : ℝ) / 2 ≤ 1 := by
      have : (n : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hn3
      linarith
    calc (n : ℝ) / 2 * CUR M ≤ 1 * CUR M := mul_le_mul_of_nonneg_right hn2 hCUR.le
      _ = CUR M := one_mul _
      _ ≤ OPT M := CUR_le_OPT M hr
  rcases Nat.eq_or_lt_of_le hn3 with hn3 | hn4
  · -- `n = 3`: the lottery instance.
    subst hn3
    have h4 : (4 : ℝ) < H := by
      have h2 : (2 : ℝ) < Real.logb 2 H := by push_cast at hnlt; linarith
      have := (Real.lt_logb_iff_rpow_lt (by norm_num) hH0).mp h2
      norm_num at this
      exact this
    refine ⟨PortCorollary6.lotModel, PortCorollary6.isMLRPSetting_lotModel, fun a => ?_,
      one_pos.trans_le PortCorollary6.one_le_CUR_lotModel, ?_⟩
    · rw [PortCorollary6.expReward_lotModel_eq]
      fin_cases a <;> simp <;> norm_num <;> linarith
    · have h1 := PortCorollary6.CUR_lotModel_le
      have h2 := PortCorollary6.three_halves_le_OPT_lotModel
      push_cast
      linarith
  · -- `n ≥ 4`: DRT's Thm 6 model with its top outcome split.
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hm : 0 < m := by omega
    obtain ⟨hM, hR, hCUR, hratio⟩ := PortCorollary6.bigModel_spec m hm
    refine ⟨PortCorollary6.bigModel m hm, hM, fun a => ⟨(hR a).1, (hR a).2.trans_lt ?_⟩, hCUR,
      hratio⟩
    have hlt : ((m + 2 : ℕ) : ℝ) < Real.logb 2 H := by push_cast at hnlt ⊢; linarith
    have h2H := (Real.lt_logb_iff_rpow_lt (by norm_num) hH0).mp hlt
    rw [Real.rpow_natCast] at h2H
    have hq := PortCorollary6.q_pow_le m
    have hX : Theorem6.bigX m (PortCorollary6.params m) = (PortCorollary6.params m).q ^ (m + 1) :=
      rfl
    have h2 : (2 : ℝ) ≤ 2 ^ (m + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hX]
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ] at h2H
    linarith

/-- **Port of DRT Cor 6 (fixed λ).** (PORTING #32(b); expected verdict: unclear, since the
scaling argument of `port_theorem3_b` would move the rewards out of `[1, H)`.) For every curvature
`λ` and every range `[1, H)` there is an MLRP setting with `n = ⌈log₂ H⌉` actions and `n`
outcomes, with all expected rewards in `[1, H)`, where curved contracts of curvature `λ` lose a
factor of at least `n/2`. -/
def port_corollary6_b : Prop :=
  ∀ lam : ℝ, ∀ H : ℝ, 1 < H → ∀ n : ℕ, n = ⌈Real.logb 2 H⌉₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ (∀ a, expReward M a ∈ Set.Ico 1 H) ∧ 0 < CURat M lam ∧
        (n / 2) * CURat M lam ≤ OPT M

theorem port_corollary6_b_verdict : port_corollary6_b := by
  intro lam H hH n hn
  obtain ⟨M, hM, hR, -, hle⟩ := port_corollary6_a_verdict H hH n hn
  have hC1 : 1 ≤ CURat M lam := PortCorollary6.one_le_CURat hM.1.1 (fun a => (hR a).1) lam
  refine ⟨M, hM, hR, one_pos.trans_le hC1, ?_⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  exact (mul_le_mul_of_nonneg_left (CURat_le_CUR M lam) hn).trans hle

end CurvedContracts
