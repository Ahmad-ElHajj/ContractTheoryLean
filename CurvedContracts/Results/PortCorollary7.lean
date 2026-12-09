/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Theorem3
public import LinearContractTheory.Results.Theorem6

/-!
# Port of DRT Corollary 7

Source: DRT Cor 7 (PORTING #34, group G1).
Blueprint: `blueprint/curved/PortCorollary7.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary7_a`: open (PORTING); see the `-- OPEN` comment.
* `port_corollary7_b`: unclear (PORTING).

Settled (both **proved**):

* `n = 3`: `PortCorollary7.pmModel`, point masses on rewards `(0, 3, 5)` with costs `(1, 2, 3)`;
  some curved contract of every curvature earns at least `1`.
* `n ≥ 4` (new): `PortCorollary7.F7`, DRT's Thm 6 model with `m = n − 1` without its two cheapest
  ladder actions, costs shifted up by `1 − 1/(2n)`, top outcome split, everything rescaled so that
  the cheapest cost is `1`. One witness serves (a) and (b): `OPT/CUR ≥ (n − 1)/2`, and
  `CURat λ > 0` for every `λ`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortCorollary7

/-! ### `n = 3`: a point-mass witness that works at every curvature

Point masses on rewards `(0, 3, 5)` with costs `(1, 2, 3)`. The factor `(3 − 1)/2` is `1`, and
`CURat ≤ CUR ≤ OPT` always; it remains to make `CURat λ` positive for every `λ`. If
`φ_λ(5) ≤ (3/2) φ_λ(3)`, the curved contract with `α = 2/φ_λ(3)` makes the middle action a best
response with utility `0` (profit `1`); otherwise `α = 3/φ_λ(5)` does so for the top action
(profit `2`). This replaces the blueprint's `λ`-dependent instance. -/


theorem pmCost_nonneg (i : Fin 3) : 0 ≤ (![1, 2, 3] : Fin 3 → ℝ) i := by
  fin_cases i <;> norm_num

/-- The `n = 3` witness: point masses on rewards `(0, 3, 5)` with costs `(1, 2, 3)`. -/
noncomputable def pmModel : Model (Fin 3) (Fin 3) :=
  Theorem3.pointMassModel ![0, 3, 5] ![1, 2, 3] pmCost_nonneg

theorem payment_pmModel (t : Fin 3 → ℝ) (i : Fin 3) : pmModel.payment t i = t i :=
  Theorem3.payment_pointMassModel _ _ _ t i

theorem expReward_pmModel (i : Fin 3) : expReward pmModel i = ![0, 3, 5] i :=
  Theorem3.expReward_pointMassModel _ _ _ i

theorem cost_pmModel (i : Fin 3) : pmModel.cost i = ![1, 2, 3] i := rfl

theorem reward_pmModel : pmModel.reward = ![0, 3, 5] := rfl

theorem strictMono_pmReward : StrictMono (![0, 3, 5] : Fin 3 → ℝ) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> norm_num

theorem strictMono_pmCost : StrictMono (![1, 2, 3] : Fin 3 → ℝ) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> norm_num

theorem isCostRangeSetting_pmModel {C : ℝ} (hC : 4 ≤ C) : IsCostRangeSetting pmModel C := by
  have hR := expReward_pmModel
  refine ⟨fun j => ?_, ⟨?_, ?_⟩, ?_, fun a => ?_⟩
  · rw [reward_pmModel]; fin_cases j <;> norm_num
  · intro a b h
    rw [hR, hR] at h
    exact strictMono_pmReward.injective h
  · intro a b h
    rw [hR, hR] at h
    rw [cost_pmModel, cost_pmModel]
    exact strictMono_pmCost (strictMono_pmReward.lt_iff_lt.1 h)
  · refine ⟨2, fun b => ?_, fun a ha => ?_⟩
    · rw [hR, hR, cost_pmModel, cost_pmModel]
      fin_cases b <;> norm_num
    · have h1 := ha 2
      rw [hR, hR, cost_pmModel, cost_pmModel] at h1
      revert h1
      fin_cases a <;> norm_num
  · rw [cost_pmModel]
    fin_cases a <;> simp <;> linarith

theorem mlrp_pmModel : MLRP pmModel :=
  Theorem3.mlrp_pointMassModel _ _ _ strictMono_pmCost

theorem expTransfer_pmModel (lam : ℝ) (i : Fin 3) :
    expTransfer pmModel lam i = curvedTransform lam (![0, 3, 5] i) := by
  rw [expTransfer, payment_pmModel]; rfl

/-- At every curvature some curved contract earns at least `1` on `pmModel`: the middle action at
`α = 2/φ(3)` if `φ(5) ≤ (3/2) φ(3)`, and the top action at `α = 3/φ(5)` otherwise. -/
theorem one_le_CURat_pmModel (lam : ℝ) : 1 ≤ CURat pmModel lam := by
  have h0 : curvedTransform lam 0 = 0 := curvedTransform_zero_right lam
  have h3 : 0 < curvedTransform lam 3 := curvedTransform_pos (by norm_num)
  have h5 : 0 < curvedTransform lam 5 := curvedTransform_pos (by norm_num)
  have h35 : curvedTransform lam 3 < curvedTransform lam 5 :=
    strictMono_curvedTransform lam (by norm_num)
  have hΦ0 : expTransfer pmModel lam 0 = 0 := by rw [expTransfer_pmModel]; simpa using h0
  have hΦ1 : expTransfer pmModel lam 1 = curvedTransform lam 3 := by rw [expTransfer_pmModel]; rfl
  have hΦ2 : expTransfer pmModel lam 2 = curvedTransform lam 5 := by rw [expTransfer_pmModel]; rfl
  have hU : ∀ α b, pmModel.agentUtility (curvedWage pmModel α lam) b =
      α * expTransfer pmModel lam b - pmModel.cost b := fun α b => agentUtility_curvedWage _ _ _ _
  rcases le_or_gt (curvedTransform lam 5) (3 / 2 * curvedTransform lam 3) with h | h
  · -- the middle action, at `α = 2/φ(3)`
    set α := 2 / curvedTransform lam 3 with hα
    have hαΦ : α * curvedTransform lam 3 = 2 := by rw [hα]; field_simp
    have hαΦ5 : α * curvedTransform lam 5 ≤ 3 := by
      rw [hα, div_mul_eq_mul_div, div_le_iff₀ h3]; linarith
    have hα0 : 0 ≤ α := by positivity
    have hbr : pmModel.BestResponse (curvedWage pmModel α lam) 1 := by
      intro b
      rw [hU, hU, hΦ1, hαΦ, cost_pmModel, cost_pmModel]
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      · rw [hΦ0]; norm_num
      · rw [hΦ1, hαΦ]
      · rw [hΦ2]; norm_num; linarith
    have hp : pmModel.Participates 0 (curvedWage pmModel α lam) 1 := by
      show 0 ≤ _
      rw [hU, hΦ1, hαΦ, cost_pmModel]; norm_num
    have := profit_le_payoff_of_bestResponse_participates hbr hp
    rw [profit_curvedWage, expReward_pmModel, hΦ1, hαΦ] at this
    have hpay := payoff_le_CURat pmModel lam hα0
    norm_num at this
    linarith
  · -- the top action, at `α = 3/φ(5)`
    set α := 3 / curvedTransform lam 5 with hα
    have hαΦ : α * curvedTransform lam 5 = 3 := by rw [hα]; field_simp
    have hαΦ3 : α * curvedTransform lam 3 < 2 := by
      rw [hα, div_mul_eq_mul_div, div_lt_iff₀ h5]; linarith
    have hα0 : 0 ≤ α := by positivity
    have hbr : pmModel.BestResponse (curvedWage pmModel α lam) 2 := by
      intro b
      rw [hU, hU, hΦ2, hαΦ, cost_pmModel, cost_pmModel]
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      · rw [hΦ0]; norm_num
      · rw [hΦ1]; norm_num; linarith
      · rw [hΦ2, hαΦ]
    have hp : pmModel.Participates 0 (curvedWage pmModel α lam) 2 := by
      show 0 ≤ _
      rw [hU, hΦ2, hαΦ, cost_pmModel]; norm_num
    have := profit_le_payoff_of_bestResponse_participates hbr hp
    rw [profit_curvedWage, expReward_pmModel, hΦ2, hαΦ] at this
    have hpay := payoff_le_CURat pmModel lam hα0
    norm_num at this
    linarith


/-! ### The reduction to `n ≥ 4` -/

theorem n_ge_three {C : ℝ} (hC : 3 ≤ Real.logb 2 (2 * C)) {n : ℕ}
    (hn : n = ⌊Real.logb 2 (2 * C)⌋₊) : 3 ≤ n :=
  hn ▸ Nat.le_floor (by exact_mod_cast hC)

theorem four_le_C {C : ℝ} (hC₁ : 1 < C) (hC : 3 ≤ Real.logb 2 (2 * C)) : 4 ≤ C := by
  have := (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mp hC
  norm_num at this
  linarith

theorem two_pow_le_C {C : ℝ} (hC₁ : 1 < C) {g : ℕ}
    (hn : g + 3 = ⌊Real.logb 2 (2 * C)⌋₊) : (2 : ℝ) ^ (g + 2) ≤ C := by
  have hnle : ((g + 3 : ℕ) : ℝ) ≤ Real.logb 2 (2 * C) := hn ▸ Nat.floor_le (by
    have := Real.logb_pos (b := 2) (by norm_num) (by linarith : (1 : ℝ) < 2 * C); linarith)
  have h := (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mp hnle
  rw [Real.rpow_natCast, pow_succ] at h
  linarith

/-- `port_corollary7_b` at `n = 3`, for every curvature. -/
theorem case_three_b (lam C : ℝ) (hC₁ : 1 < C) (hC : 3 ≤ Real.logb 2 (2 * C)) :
    ∃ M : Model (Fin 3) (Fin 3),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CURat M lam ∧ (((3 : ℕ) : ℝ) - 1) / 2 * CURat M lam ≤ OPT M := by
  have hM := isCostRangeSetting_pmModel (four_le_C hC₁ hC)
  refine ⟨pmModel, hM, strictMono_pmReward, Theorem3.everyOutcomeReachable_pointMassModel _ _ _,
    mlrp_pmModel, one_pos.trans_le (one_le_CURat_pmModel lam), ?_⟩
  have h1 := CURat_le_CUR pmModel lam
  have h2 := CUR_le_OPT pmModel hM.1
  norm_num
  linarith

/-- `port_corollary7_a` at `n = 3`. -/
theorem case_three_a (C : ℝ) (hC₁ : 1 < C) (hC : 3 ≤ Real.logb 2 (2 * C)) :
    ∃ M : Model (Fin 3) (Fin 3),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CUR M ∧ (((3 : ℕ) : ℝ) - 1) / 2 * CUR M ≤ OPT M := by
  obtain ⟨M, h1, h2, h3, h4, h5, -⟩ := case_three_b 0 C hC₁ hC
  refine ⟨M, h1, h2, h3, h4, h5.trans_le (CURat_le_CUR M 0), ?_⟩
  norm_num
  exact CUR_le_OPT M h1.1

/-! ### `n ≥ 4`: DRT's Thm 6 model without its two cheapest actions

`Theorem6.model (g + 2) P` (`g + 5` actions, `4` outcomes; `q = 2`, `δ = 1/(8 n²)`, `n = g + 3`)
without its ladder actions `0` and `1`, every cost shifted up by `s = 1 − 1/(2n)`, outcome `3`
split uniformly into `g` outcomes (as in `PortCorollary6`), and everything rescaled by
`1/(2 + s)` so that the cheapest cost is `1`. Costs then lie in `[1, (2^n + s)/(2 + s))`, inside
`[1, 2^(n−1)) ⊆ [1, C)`. A3 fails (no zero-cost action), but:
* every monotone contract earns at most `1 + (1 − s) + 2 (n + 2) δ` (unscaled): the incentive
  constraints of Stage B's `Theorem6.profit_ladder_succ_le` and `Theorem6.profit_mid_le` survive
  the dropping and the shift, the bottom action earns at most its welfare `2 − s`, and the top
  action at most `1 − s`; so `CUR ≤ MON` is at most that;
* DRT's contract on outcome `2`, shifted by `s`, extracts the middle action's welfare
  `n/2 + δ/2 + (1 − s)`, so `OPT` is at least that, and the ratio is at least `(n − 1)/2`;
* at every curvature `μ`, the curved contract that leaves the bottom action (or, if the top
  action would then deviate, the top action) with utility `0` is accepted, and earns at least
  `1 − s > 0`: so `CURat λ > 0` for every `λ`.
-/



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


theorem mlrp_split (hm : 0 < m) (hmlrp : MLRP M) : MLRP (split M m θ hm) := by
  intro a a' hc j j' hjj'
  simp only [split_weights]
  have hw := mul_nonneg (splitW_nonneg m j) (splitW_nonneg m j')
  rcases (coarse_mono hjj'.le).lt_or_eq with hlt | heq
  · have := hmlrp a a' hc (coarse j) (coarse j') hlt
    nlinarith
  · rw [heq]
    nlinarith

theorem reachable_split (hm : 0 < m) (hreach : EveryOutcomeReachable M) :
    EveryOutcomeReachable (split M m θ hm) := by
  intro j
  obtain ⟨a, ha⟩ := hreach (coarse j)
  exact ⟨a, by rw [split_weights]; exact mul_pos ha (splitW_pos m hm j)⟩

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



/-! ### DRT's Thm 6 model without its two cheapest actions, costs shifted -/

section Drop

variable (g : ℕ) (P : Theorem6.Params) (s : ℝ)

/-- The action `i` of the dropped model is the action `i + 2` of `Theorem6.model (g + 2) P`. -/
def emb (i : Fin (g + 3)) : Fin (g + 2 + 3) := ⟨i + 2, by omega⟩

/-- DRT's Thm 6 model with `m = g + 2` (`g + 5` actions, `4` outcomes), without its ladder
actions `0` and `1`, and with every cost shifted up by `s`: `g + 3` actions. -/
noncomputable def dropModel (hs : 0 ≤ s) : Model (Fin (g + 3)) (Fin 4) where
  law i := (Theorem6.model (g + 2) P).law (emb g i)
  cost i := (Theorem6.model (g + 2) P).cost (emb g i) + s
  cost_nonneg i := add_nonneg ((Theorem6.model (g + 2) P).cost_nonneg (emb g i)) hs
  reward := (Theorem6.model (g + 2) P).reward

variable {g P s}

theorem emb_val (i : Fin (g + 3)) : ((emb g i : Fin (g + 2 + 3)) : ℕ) = i + 2 := rfl

theorem emb_strictMono : StrictMono (emb g) := fun i j h => by
  rw [Fin.lt_def, emb_val, emb_val]; exact Nat.add_lt_add_right h 2

theorem payment_drop (hs : 0 ≤ s) (t : Fin 4 → ℝ) (i : Fin (g + 3)) :
    (dropModel g P s hs).payment t i = (Theorem6.model (g + 2) P).payment t (emb g i) := rfl

theorem expReward_drop (hs : 0 ≤ s) (i : Fin (g + 3)) :
    expReward (dropModel g P s hs) i = expReward (Theorem6.model (g + 2) P) (emb g i) := rfl

theorem cost_drop (hs : 0 ≤ s) (i : Fin (g + 3)) :
    (dropModel g P s hs).cost i = (Theorem6.model (g + 2) P).cost (emb g i) + s := rfl

theorem agentUtility_drop (hs : 0 ≤ s) (t : Fin 4 → ℝ) (i : Fin (g + 3)) :
    (dropModel g P s hs).agentUtility t i =
      (Theorem6.model (g + 2) P).agentUtility t (emb g i) - s := by
  simp only [Model.agentUtility, payment_drop, cost_drop]; ring

theorem profit_drop (hs : 0 ≤ s) (t : Fin 4 → ℝ) (i : Fin (g + 3)) :
    (dropModel g P s hs).profit t i = (Theorem6.model (g + 2) P).profit t (emb g i) := rfl

theorem welfare_drop (hs : 0 ≤ s) (i : Fin (g + 3)) :
    welfare (dropModel g P s hs) i = welfare (Theorem6.model (g + 2) P) (emb g i) - s := by
  simp only [welfare, expReward_drop, cost_drop]; ring

/-- The middle action of the dropped model (`g + 1`, i.e. `Theorem6.mid`). -/
def dmid : Fin (g + 3) := ⟨g + 1, by omega⟩

/-- The top action of the dropped model (`g + 2`). -/
def dtop : Fin (g + 3) := ⟨g + 2, by omega⟩

theorem welfare_drop_lt_mid (hs : 0 ≤ s) {i : Fin (g + 3)} (hi : i ≠ dmid) :
    welfare (dropModel g P s hs) i < welfare (dropModel g P s hs) dmid := by
  rw [welfare_drop, welfare_drop]
  have h1 : ((emb g i : Fin (g + 2 + 3)) : ℕ) ≠ g + 2 + 1 := by
    rw [emb_val]; intro h; exact hi (Fin.ext (by simp [dmid]; omega))
  have h2 := Theorem6.welfare_lt_mid (g + 2) P h1
  have h3 : emb g (dmid (g := g)) = Theorem6.mid (g + 2) := Fin.ext (by simp [emb_val, dmid, Theorem6.mid])
  rw [h3]
  linarith

theorem mlrp_drop (hs : 0 ≤ s) : MLRP (dropModel g P s hs) := by
  intro a a' h
  rw [cost_drop, cost_drop] at h
  exact Theorem6.mlrp (g + 2) P (emb g a) (emb g a') (by linarith)

theorem noDominatedActions_drop (hs : 0 ≤ s) :
    NoDominatedActions (expReward (dropModel g P s hs)) (dropModel g P s hs).cost := by
  have hR := Theorem6.expReward_strictMono (g + 2) P
  have hc := Theorem6.cost_strictMono (g + 2) P
  refine ⟨fun a b h => emb_strictMono.injective (hR.injective h), fun a b h => ?_⟩
  rw [expReward_drop, expReward_drop] at h
  rw [cost_drop, cost_drop]
  have := hc (hR.lt_iff_lt.1 h)
  linarith

theorem uniqueWelfareMaximizer_drop (hs : 0 ≤ s) :
    UniqueWelfareMaximizer (expReward (dropModel g P s hs)) (dropModel g P s hs).cost := by
  refine ⟨dmid, fun a => ?_, fun y hy => ?_⟩
  · by_cases h : a = dmid
    · rw [h]
    · exact (welfare_drop_lt_mid hs h).le
  · by_contra h
    have := welfare_drop_lt_mid (P := P) hs h
    have := hy dmid
    change welfare _ dmid ≤ welfare _ y at this
    linarith

theorem prob_two_lt_one : Theorem6.prob (g + 2) P 2 < 1 := by
  rw [Theorem6.prob, div_lt_one (Theorem6.bigX_pos _ P), Theorem6.bigX]
  exact pow_lt_pow_right₀ P.one_lt_q (by omega)

theorem reachable_drop (hs : 0 ≤ s) : EveryOutcomeReachable (dropModel g P s hs) := by
  intro j
  have hw : ∀ (i : Fin (g + 3)) (o : Fin 4), ((dropModel g P s hs).law i).weights o =
      Theorem6.lawVec (g + 2) P (i + 2) o := fun i o => Theorem6.law_weights _ _ _ _
  have hp := Theorem6.prob_pos (g + 2) P 2
  have hp1 := prob_two_lt_one (g := g) (P := P)
  have h0 : (((0 : Fin (g + 3)) : ℕ) + 2) ≤ g + 2 := by simp
  have hm1 : ¬ (((dmid : Fin (g + 3)) : ℕ) + 2 ≤ g + 2) := by simp [dmid]
  have hm2 : ((dmid : Fin (g + 3)) : ℕ) + 2 = g + 2 + 1 := by simp [dmid]
  have ht1 : ¬ (((dtop : Fin (g + 3)) : ℕ) + 2 ≤ g + 2) := by simp [dtop]
  have ht2 : ¬ (((dtop : Fin (g + 3)) : ℕ) + 2 = g + 2 + 1) := by simp [dtop]
  obtain rfl | rfl | rfl | rfl := fin4_cases j
  · refine ⟨0, ?_⟩
    rw [hw, Theorem6.lawVec, ite_eq_left h0]
    simp only [Fin.val_zero, zero_add, Matrix.cons_val_zero]
    linarith
  · refine ⟨0, ?_⟩
    rw [hw, Theorem6.lawVec, ite_eq_left h0]
    simpa using hp
  · refine ⟨dmid, ?_⟩
    rw [hw, Theorem6.lawVec, ite_eq_right hm1, ite_eq_left hm2]
    simpa using P.δ_pos
  · refine ⟨dtop, ?_⟩
    rw [hw, Theorem6.lawVec, ite_eq_right ht1, ite_eq_right ht2]
    simp


/-! ### Monotone contracts on the dropped model -/

/-- Stage B's `Theorem6.profit_ladder_succ_le`, from the single incentive constraint it uses (so
that it applies in the dropped model). -/
theorem profit_ladder_succ_le' (m : ℕ) (P : Theorem6.Params) {t : Fin 4 → ℝ}
    (hLL : Model.LimitedLiability t) {a : Fin (m + 3)} {j : ℕ} (hj : (a : ℕ) = j + 1)
    (hjm : j + 1 ≤ m)
    (hIC : (Theorem6.model m P).agentUtility t ⟨j, by omega⟩ ≤
      (Theorem6.model m P).agentUtility t a) :
    (Theorem6.model m P).profit t a ≤ 1 := by
  have hb : ((⟨j, by omega⟩ : Fin (m + 3)) : ℕ) ≤ m :=
    show j ≤ m by omega
  simp only [Model.agentUtility] at hIC
  rw [Theorem6.payment_ladder m P t hb, Theorem6.payment_ladder m P t (by omega),
    Theorem6.cost_eq, Theorem6.cost_eq, Fin.val_mk, hj,
    Theorem6.costFn_of_le m P (k := j) (by omega), Theorem6.costFn_of_le m P (k := j + 1) (by omega),
    Theorem6.prob_succ] at hIC
  have hR : (Theorem6.model m P).payment (Theorem6.model m P).reward a = P.q ^ (j + 1) := by
    rw [← expReward, Theorem6.expReward_eq, hj, Theorem6.rewFn_of_le m P hjm]
  rw [Model.profit, hR, Theorem6.payment_ladder m P t (by omega), hj, Theorem6.prob_succ, pow_succ]
  rw [pow_succ] at hIC
  push_cast at hIC
  set p := Theorem6.prob m P j
  have hr := P.q_mul_inv
  have hq1 : 0 < P.q - 1 := by linarith [P.two_le_q]
  have key : 0 ≤ (P.q - 1) * (p * (t 1 - t 0) - P.q ^ j + P.q⁻¹) := by
    linear_combination hIC - hr
  have key2 := (mul_nonneg_iff_of_pos_left hq1).1 key
  have := hLL 0
  nlinarith [mul_nonneg P.q_pos.le key2]

/-- Stage B's `Theorem6.profit_mid_le`, from the two incentive constraints it uses. -/
theorem profit_mid_le' (m : ℕ) (P : Theorem6.Params) {t : Fin 4 → ℝ}
    (hLL : Model.LimitedLiability t) (hmono : Monotone t) {a : Fin (m + 3)} (h : (a : ℕ) = m + 1)
    (hIC1 : (Theorem6.model m P).agentUtility t ⟨m + 2, by omega⟩ ≤
      (Theorem6.model m P).agentUtility t a)
    (hIC2 : (Theorem6.model m P).agentUtility t ⟨m, by omega⟩ ≤
      (Theorem6.model m P).agentUtility t a) :
    (Theorem6.model m P).profit t a ≤ 1 + 2 * (m + 3) * P.δ := by
  have hbm : ((⟨m, by omega⟩ : Fin (m + 3)) : ℕ) ≤ m := le_refl m
  have hbt : m + 1 < ((⟨m + 2, by omega⟩ : Fin (m + 3)) : ℕ) := show m + 1 < m + 2 by omega
  simp only [Model.agentUtility] at hIC1 hIC2
  rw [Theorem6.payment_top m P t hbt, Theorem6.payment_mid m P t h, Theorem6.cost_eq,
    Theorem6.cost_eq, h, Theorem6.costFn_of_gt m P (k := m + 2) (by omega),
    Theorem6.costFn_mid] at hIC1
  rw [Theorem6.payment_ladder m P t hbm, Theorem6.payment_mid m P t h, Theorem6.cost_eq,
    Theorem6.cost_eq, h, Fin.val_mk, Theorem6.costFn_of_le m P (k := m) (by omega),
    Theorem6.costFn_mid, Theorem6.prob_m, Theorem6.pow_m_eq] at hIC2
  have hR : (Theorem6.model m P).payment (Theorem6.model m P).reward a =
      Theorem6.bigX m P + P.δ / 2 := by
    rw [← expReward, Theorem6.expReward_eq, h, Theorem6.rewFn_mid]
  rw [Model.profit, hR, Theorem6.payment_mid m P t h]
  have h01 : t 0 ≤ t 1 := hmono (by decide)
  have h12 : t 1 ≤ t 2 := hmono (by decide)
  have h23 : t 2 ≤ t 3 := hmono (by decide)
  have h0 := hLL 0
  set r := P.q⁻¹
  set δ := P.δ
  have hr0 : 0 < r := P.inv_q_pos
  have hr1 : r ≤ 1 / 2 := P.inv_q_le
  have hδ0 : 0 < δ := P.δ_pos
  have hδ1 : δ ≤ 1 / 2 := P.δ_le
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set s := t 2 - t 1 with hs
  have hs0 : 0 ≤ s := by linarith
  have hs1 : (1 - δ) * s ≤ 1 + (m + 1) * (1 - r) := by linarith
  have hs2 : s ≤ 2 * (m + 2) := by nlinarith
  have hT : (1 - r) * (Theorem6.bigX m P - 1) - r * (δ * s) ≤
      (1 - r) * ((1 - δ) * t 1 + δ * t 2) := by
    nlinarith
  have hrds : r * (δ * s) ≤ δ * (m + 2) := by
    have e1 : r * (δ * s) ≤ 1 / 2 * (δ * s) :=
      mul_le_mul_of_nonneg_right hr1 (mul_nonneg hδ0.le hs0)
    have e2 : δ * s ≤ δ * (2 * (m + 2)) := mul_le_mul_of_nonneg_left hs2 hδ0.le
    linarith
  have hD : Theorem6.bigX m P - 1 - 2 * δ * (m + 2) ≤ (1 - δ) * t 1 + δ * t 2 := by
    by_contra hD
    replace hD := not_le.1 hD
    have hneg : (1 - δ) * t 1 + δ * t 2 - (Theorem6.bigX m P - 1) ≤ 0 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) (neg_nonneg.2 hneg)]
  nlinarith

section DropBounds

variable {g : ℕ} {P : Theorem6.Params} {s : ℝ}

/-- Every monotone limited-liability contract on the dropped model earns at most
`max (welfare of the bottom action) (1 + 2 (g + 5) δ)`, bounded here by `B`. -/
theorem payoff_drop_le (hs : 0 ≤ s) {B : ℝ}
    (hB0 : welfare (Theorem6.model (g + 2) P) (emb g 0) - s ≤ B)
    (hB1 : 1 ≤ B) (hB2 : 1 + 2 * ((g + 2 : ℕ) + 3) * P.δ ≤ B)
    {t : Fin 4 → ℝ} (hLL : Model.LimitedLiability t) (hmono : Monotone t) :
    payoff (dropModel g P s hs) t ≤ B := by
  have hB : 0 ≤ B := by linarith
  refine payoff_le_of_forall_implements hB fun a ha => ?_
  have hIC : ∀ b, (Theorem6.model (g + 2) P).agentUtility t (emb g b) ≤
      (Theorem6.model (g + 2) P).agentUtility t (emb g a) := fun b => by
    have := ha.1.1 b
    rw [agentUtility_drop, agentUtility_drop] at this
    linarith
  rw [profit_drop]
  obtain h0 | h1 | h2 | h3 : (a : ℕ) = 0 ∨ (1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ g) ∨ (a : ℕ) = g + 1 ∨
      (a : ℕ) = g + 2 := by omega
  · -- the bottom action: at most its welfare
    have := profit_le_welfare ha
    rw [welfare_drop, profit_drop] at this
    have ha0 : a = 0 := Fin.ext h0
    rw [ha0] at this ⊢
    linarith
  · -- a ladder action with a ladder action below it
    obtain ⟨j, hj⟩ : ∃ j, (a : ℕ) = j + 1 := ⟨(a : ℕ) - 1, by omega⟩
    have := profit_ladder_succ_le' (g + 2) P hLL (a := emb g a) (j := j + 2)
      (by rw [emb_val]; omega) (by omega)
      (by
        have := hIC ⟨j, by omega⟩
        convert this using 2
        exact Fin.ext (by rw [emb_val]))
    exact this.trans hB1
  · -- the middle action
    have := profit_mid_le' (g + 2) P hLL hmono (a := emb g a) (by rw [emb_val]; omega)
      (by have := hIC ⟨g + 2, by omega⟩; convert this using 2; exact Fin.ext (by rw [emb_val]))
      (by have := hIC ⟨g, by omega⟩; convert this using 2; exact Fin.ext (by rw [emb_val]))
    exact this.trans hB2
  · -- the top action: at most its welfare
    have := profit_le_welfare ha
    rw [welfare_drop, profit_drop, Theorem6.welfare_top (g + 2) P (by rw [emb_val]; omega)] at this
    linarith

theorem MON_drop_le (hs : 0 ≤ s) {B : ℝ}
    (hB0 : welfare (Theorem6.model (g + 2) P) (emb g 0) - s ≤ B)
    (hB1 : 1 ≤ B) (hB2 : 1 + 2 * ((g + 2 : ℕ) + 3) * P.δ ≤ B) :
    MON (dropModel g P s hs) ≤ B :=
  isLUB_MON.2 (by
    rintro _ ⟨t, ⟨ht, hmono⟩, rfl⟩
    exact payoff_drop_le hs hB0 hB1 hB2 ht hmono)


/-- DRT's optimal contract, shifted: pay `(c_mid + s)/δ` on outcome `2`. -/
noncomputable def optDrop (g : ℕ) (P : Theorem6.Params) (s : ℝ) : Fin 4 → ℝ :=
  ![0, 0, ((Theorem6.model (g + 2) P).cost (Theorem6.mid (g + 2)) + s) / P.δ, 0]

theorem optDrop_zero : optDrop g P s 0 = 0 := rfl
theorem optDrop_one : optDrop g P s 1 = 0 := rfl
theorem optDrop_two :
    optDrop g P s 2 = ((Theorem6.model (g + 2) P).cost (Theorem6.mid (g + 2)) + s) / P.δ := rfl
theorem optDrop_three : optDrop g P s 3 = 0 := rfl

theorem emb_dmid : emb g (dmid (g := g)) = Theorem6.mid (g + 2) :=
  Fin.ext (by simp [emb_val, dmid, Theorem6.mid])

theorem welfare_mid_le_OPT_drop (hs : 0 ≤ s) :
    welfare (dropModel g P s hs) dmid ≤ OPT (dropModel g P s hs) := by
  set T := Theorem6.model (g + 2) P
  set v := (T.cost (Theorem6.mid (g + 2)) + s) / P.δ with hv
  have hv0 : 0 ≤ v := div_nonneg (add_nonneg (T.cost_nonneg _) hs) P.δ_pos.le
  have hpay : ∀ i : Fin (g + 3), (dropModel g P s hs).payment (optDrop g P s) i =
      if i = dmid then T.cost (Theorem6.mid (g + 2)) + s else 0 := by
    intro i
    rw [payment_drop]
    obtain h | h | h : ((emb g i : Fin (g + 2 + 3)) : ℕ) ≤ g + 2 ∨
        ((emb g i : Fin (g + 2 + 3)) : ℕ) = g + 2 + 1 ∨ g + 2 + 1 < ((emb g i : Fin (g + 2 + 3)) : ℕ) := by
      omega
    · rw [Theorem6.payment_ladder _ P _ h,
        ite_eq_right (by intro hi; subst hi; simp [emb_val, dmid] at h), optDrop_zero, optDrop_one]
      ring
    · have hi : i = dmid := Fin.ext (by rw [emb_val] at h; simp [dmid]; omega)
      rw [Theorem6.payment_mid _ P _ h, ite_eq_left hi, optDrop_one, optDrop_two]
      field_simp [P.δ_pos.ne']
      ring
    · rw [Theorem6.payment_top _ P _ h,
        ite_eq_right (by intro hi; subst hi; simp [emb_val, dmid] at h), optDrop_three]
  have hU : ∀ i, (dropModel g P s hs).agentUtility (optDrop g P s) i =
      if i = dmid then 0 else -(dropModel g P s hs).cost i := by
    intro i
    rw [Model.agentUtility, hpay]
    split_ifs with h
    · subst h; rw [cost_drop, emb_dmid]; ring
    · ring
  have hbr : (dropModel g P s hs).BestResponse (optDrop g P s) dmid := by
    intro b
    rw [hU, hU, ite_eq_left rfl]
    split_ifs
    · exact le_rfl
    · linarith [(dropModel g P s hs).cost_nonneg b]
  have hW : ∀ b, welfare (dropModel g P s hs) b ≤ welfare (dropModel g P s hs) dmid := by
    intro b
    by_cases h : b = dmid
    · rw [h]
    · exact (welfare_drop_lt_mid hs h).le
  obtain ⟨-, hpo⟩ := implements_of_full_extraction hbr (by rw [hU, ite_eq_left rfl]) hW
  have hLL : Model.LimitedLiability (optDrop g P s) := by
    intro o
    obtain rfl | rfl | rfl | rfl := fin4_cases o
    · exact le_of_eq optDrop_zero.symm
    · exact le_of_eq optDrop_one.symm
    · rw [optDrop_two]; exact hv0
    · exact le_of_eq optDrop_three.symm
  have := payoff_le_OPT (M := dropModel g P s hs) hLL
  rwa [hpo] at this

end DropBounds


/-! ### Curved contracts on the split dropped model -/

section Curved

variable {g : ℕ} {P : Theorem6.Params} {s : ℝ}

/-- The split dropped model: outcome `3` split into `g` outcomes with spacing `1/g`. -/
noncomputable abbrev sdModel (g : ℕ) (hg : 0 < g) (P : Theorem6.Params) (s : ℝ) (hs : 0 ≤ s) :
    Model (Fin (g + 3)) (Fin (g + 3)) :=
  split (dropModel g P s hs) g (1 / g) hg

/-- The average of `φ_μ` over the split top outcomes: the transfer index of the top action. -/
noncomputable def topAvg (g : ℕ) (hg : 0 < g) (P : Theorem6.Params) (s : ℝ) (hs : 0 ≤ s) (μ : ℝ) :
    ℝ :=
  merge g (fun j => curvedTransform μ ((sdModel g hg P s hs).reward j)) 3

theorem expTransfer_sd (hg : 0 < g) (hs : 0 ≤ s) (μ : ℝ) (a : Fin (g + 3)) :
    expTransfer (sdModel g hg P s hs) μ a = (Theorem6.model (g + 2) P).payment
      (merge g (fun j => curvedTransform μ ((sdModel g hg P s hs).reward j))) (emb g a) := by
  rw [expTransfer, payment_split, payment_drop]

theorem merge_phi_zero (hg : 0 < g) (hs : 0 ≤ s) (μ : ℝ) :
    merge g (fun j => curvedTransform μ ((sdModel g hg P s hs).reward j)) 0 = 0 := by
  rw [merge_zero, split_reward_of_lt hg (by simp)]
  show curvedTransform μ ((Theorem6.model (g + 2) P).reward 0) = 0
  rw [Theorem6.reward_eq]; simp [curvedTransform_zero_right]

theorem merge_phi_one (hg : 0 < g) (hs : 0 ≤ s) (μ : ℝ) :
    merge g (fun j => curvedTransform μ ((sdModel g hg P s hs).reward j)) 1 =
      curvedTransform μ (Theorem6.bigX (g + 2) P) := by
  rw [merge_one, split_reward_of_lt hg (by simp)]
  show curvedTransform μ ((Theorem6.model (g + 2) P).reward 1) = _
  rw [Theorem6.reward_eq]; simp

theorem merge_phi_two (hg : 0 < g) (hs : 0 ≤ s) (μ : ℝ) :
    merge g (fun j => curvedTransform μ ((sdModel g hg P s hs).reward j)) 2 =
      curvedTransform μ (Theorem6.bigX (g + 2) P + 1 / 2) := by
  rw [merge_two, split_reward_of_lt hg (val_two_lt g)]
  show curvedTransform μ ((Theorem6.model (g + 2) P).reward 2) = _
  rw [Theorem6.reward_eq]; simp

theorem phi_half_le_topAvg (hg : 0 < g) (hs : 0 ≤ s) (μ : ℝ) :
    curvedTransform μ (Theorem6.bigX (g + 2) P + 1 / 2) ≤ topAvg g hg P s hs μ := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  rw [topAvg, merge_three, le_inv_mul_iff₀ hg']
  have : ∀ i : Fin g, curvedTransform μ (Theorem6.bigX (g + 2) P + 1 / 2) ≤
      curvedTransform μ ((sdModel g hg P s hs).reward ⟨i + 3, by omega⟩) := by
    intro i
    apply monotone_curvedTransform
    rw [split_reward_group]
    show _ ≤ (Theorem6.model (g + 2) P).reward 3 + _
    rw [Theorem6.reward_eq]
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have : 1 / (g : ℝ) * ((g : ℝ) - 1) / 2 ≤ 1 / 2 := by
      rw [div_le_div_iff_of_pos_right two_pos]
      rw [one_div, inv_mul_le_iff₀ hg']; linarith
    have h2 : 1 / (g : ℝ) * (((i : ℕ) : ℝ) - ((g : ℝ) - 1) / 2) ≥ -(1 / (g : ℝ) * ((g : ℝ) - 1) / 2) := by
      have : (0 : ℝ) ≤ 1 / g := by positivity
      nlinarith
    linarith
  have hs' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs'
  exact hs'


theorem expTransfer_sd_ladder (hg : 0 < g) (hs : 0 ≤ s) (μ : ℝ) {a : Fin (g + 3)}
    (ha : (a : ℕ) ≤ g) : expTransfer (sdModel g hg P s hs) μ a =
      Theorem6.prob (g + 2) P (a + 2) * curvedTransform μ (Theorem6.bigX (g + 2) P) := by
  rw [expTransfer_sd, Theorem6.payment_ladder _ _ _ (by rw [emb_val]; omega), merge_phi_zero,
    merge_phi_one, emb_val]
  ring

theorem expTransfer_sd_mid (hg : 0 < g) (hs : 0 ≤ s) (μ : ℝ) :
    expTransfer (sdModel g hg P s hs) μ dmid =
      (1 - P.δ) * curvedTransform μ (Theorem6.bigX (g + 2) P) +
        P.δ * curvedTransform μ (Theorem6.bigX (g + 2) P + 1 / 2) := by
  rw [expTransfer_sd, Theorem6.payment_mid _ _ _ (by rw [emb_val]; simp [dmid]),
    merge_phi_one, merge_phi_two]

theorem expTransfer_sd_top (hg : 0 < g) (hs : 0 ≤ s) (μ : ℝ) :
    expTransfer (sdModel g hg P s hs) μ dtop = topAvg g hg P s hs μ := by
  rw [expTransfer_sd, Theorem6.payment_top _ _ _ (by rw [emb_val]; simp [dtop]), topAvg]

theorem cost_sd (hg : 0 < g) (hs : 0 ≤ s) (a : Fin (g + 3)) :
    (sdModel g hg P s hs).cost a = Theorem6.costFn (g + 2) P (a + 2) + s := rfl

theorem expReward_sd (hg : 0 < g) (hs : 0 ≤ s) (a : Fin (g + 3)) :
    expReward (sdModel g hg P s hs) a = Theorem6.rewFn (g + 2) P (a + 2) := by
  rw [expReward_split, expReward_drop, Theorem6.expReward_eq, emb_val]

theorem fin_cases3 (a : Fin (g + 3)) : (a : ℕ) ≤ g ∨ a = dmid ∨ a = dtop := by
  rcases Nat.lt_or_ge g (a : ℕ) with h | h
  · right
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · left; exact Fin.ext (by simp [dmid]; omega)
    · right; exact Fin.ext (by simp [dtop]; omega)
  · left; exact h

end Curved

/-! ### The parameters: `q = 2`, `δ = 1/(8 n²)`, shift `s = 1 − 1/(2n)`, `n = g + 3` -/

/-- `q = 2`, `δ = 1/(8 (g + 3)²)`. -/
noncomputable def params7 (g : ℕ) : Theorem6.Params where
  q := 2
  δ := 1 / (8 * ((g : ℝ) + 3) ^ 2)
  two_le_q := le_rfl
  δ_pos := by positivity
  δ_le := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    nlinarith

/-- The cost shift `s = 1 − 1/(2 (g + 3))`. -/
noncomputable def shift7 (g : ℕ) : ℝ := 1 - 1 / (2 * ((g : ℝ) + 3))

theorem shift7_lt_one (g : ℕ) : shift7 g < 1 := by
  unfold shift7; have : (0 : ℝ) < 1 / (2 * ((g : ℝ) + 3)) := by positivity
  linarith

theorem shift7_pos (g : ℕ) : 0 < shift7 g := by
  unfold shift7
  have : 1 / (2 * ((g : ℝ) + 3)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  linarith

theorem bigX7 (g : ℕ) : Theorem6.bigX (g + 2) (params7 g) = 2 ^ (g + 3) := rfl

theorem prob7 (g k : ℕ) : Theorem6.prob (g + 2) (params7 g) k = 2 ^ k / 2 ^ (g + 3) := rfl

theorem costFn7_of_le (g : ℕ) {k : ℕ} (hk : k ≤ g + 3) :
    Theorem6.costFn (g + 2) (params7 g) k = 2 ^ k - 1 - k / 2 := by
  rw [Theorem6.costFn_of_le _ _ (by omega)]
  show (2 : ℝ) ^ k - 1 - k * (1 - 2⁻¹) = _
  ring

theorem two_pow_ge (j : ℕ) : (1 : ℝ) + j ≤ 2 ^ j := by
  have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) j
  norm_num at this
  linarith

/-- (N1) The bottom action's cost ratio dominates every ladder action's. -/
theorem ladder_cost_ok {s : ℝ} (hs1 : s ≤ 1) (j : ℕ) :
    (2 + s) * 2 ^ j ≤ (2 ^ (j + 2) - 1 - ((j + 2 : ℕ) : ℝ) / 2) + s := by
  have h := two_pow_ge j
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  push_cast
  rw [pow_add]
  nlinarith

/-- (N2) The middle action's cost covers the transfer of a bottom- or top-implementing contract. -/
theorem mid_cost_ok (g : ℕ) (hg : 0 < g) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - (params7 g).δ) * ((2 + s) * 2 ^ (g + 3) / 4) + (params7 g).δ * (2 ^ (g + 3) + s) ≤
      2 ^ (g + 3) - 1 - ((g + 2 : ℕ) + 1) * (1 - (params7 g).q⁻¹) + s := by
  have hδ0 : 0 < (params7 g).δ := (params7 g).δ_pos
  have hδ : (params7 g).δ ≤ 1 / 128 := by
    show 1 / (8 * ((g : ℝ) + 3) ^ 2) ≤ 1 / 128
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith
  have hq : (params7 g).q⁻¹ = 1 / 2 := by show (2 : ℝ)⁻¹ = 1 / 2; norm_num
  rw [hq]
  have hX : (8 : ℝ) * (1 + g) ≤ 2 ^ (g + 3) := by
    rw [pow_add]; have := two_pow_ge g; nlinarith
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hXpos : (0 : ℝ) < 2 ^ (g + 3) := by positivity
  push_cast
  have e1 : (1 - (params7 g).δ) * ((2 + s) * 2 ^ (g + 3) / 4) ≤ 3 * 2 ^ (g + 3) / 4 := by
    have : (2 + s) * 2 ^ (g + 3) / 4 ≤ 3 * 2 ^ (g + 3) / 4 := by nlinarith
    have : 0 ≤ (2 + s) * 2 ^ (g + 3) / 4 := by positivity
    nlinarith
  have e2 : (params7 g).δ * (2 ^ (g + 3) + s) ≤ (2 ^ (g + 3) + 1) / 128 := by
    have : 0 ≤ (2 : ℝ) ^ (g + 3) + s := by positivity
    calc (params7 g).δ * (2 ^ (g + 3) + s) ≤ 1 / 128 * (2 ^ (g + 3) + s) :=
          mul_le_mul_of_nonneg_right hδ this
      _ ≤ _ := by linarith
  nlinarith

/-! ### The witness -/

/-- The witness for `n = g + 3 ≥ 4`, before rescaling the costs to start at `1`. -/
noncomputable abbrev W7 (g : ℕ) (hg : 0 < g) : Model (Fin (g + 3)) (Fin (g + 3)) :=
  sdModel g hg (params7 g) (shift7 g) (shift7_pos g).le

/-- At every curvature some curved contract earns at least `1 − s` on `W7`: the bottom action
at `α = c₀/Φ₀(μ)`, or else the top action at `α = c_top/Φ_top(μ)`. -/
theorem one_sub_shift_le_CURat (g : ℕ) (hg : 0 < g) (μ : ℝ) :
    1 - shift7 g ≤ CURat (W7 g hg) μ := by
  set s := shift7 g with hs_def
  have hs0 : 0 ≤ s := (shift7_pos g).le
  have hs1 : s ≤ 1 := (shift7_lt_one g).le
  set P := params7 g
  set M := W7 g hg
  set X : ℝ := Theorem6.bigX (g + 2) P with hX_def
  have hX : X = 2 ^ (g + 3) := rfl
  have hXpos : 0 < X := by rw [hX]; positivity
  set φX := curvedTransform μ X
  set φH := curvedTransform μ (X + 1 / 2)
  set A := topAvg g hg P s hs0 μ
  have hφX : 0 < φX := curvedTransform_pos hXpos
  have hφH : φX ≤ φH := monotone_curvedTransform μ (by linarith)
  have hHA : φH ≤ A := phi_half_le_topAvg hg hs0 μ
  have hApos : 0 < A := by linarith
  have hδ0 : 0 < P.δ := P.δ_pos
  have hδ1 : P.δ ≤ 1 / 2 := P.δ_le
  -- costs and transfers
  have hcost : ∀ a : Fin (g + 3), M.cost a = Theorem6.costFn (g + 2) P (a + 2) + s :=
    cost_sd hg hs0
  have hc0 : M.cost 0 = 2 + s := by
    rw [hcost, costFn7_of_le g (by simp)]; norm_num
  have hctop : M.cost dtop = X + s := by
    rw [hcost, Theorem6.costFn_of_gt _ _ (by simp [dtop])]
  have hcmid : M.cost dmid = X - 1 - ((g + 2 : ℕ) + 1) * (1 - P.q⁻¹) + s := by
    rw [hcost, show ((dmid : Fin (g + 3)) : ℕ) + 2 = g + 2 + 1 by simp [dmid],
      Theorem6.costFn_mid]
  have hcladder : ∀ a : Fin (g + 3), (a : ℕ) ≤ g →
      (2 + s) * 2 ^ (a : ℕ) ≤ M.cost a := by
    intro a ha
    rw [hcost, costFn7_of_le g (by omega)]
    exact ladder_cost_ok hs1 a
  have hp : ∀ a : Fin (g + 3), Theorem6.prob (g + 2) P (a + 2) = 2 ^ (a : ℕ) * (4 / X) := by
    intro a; rw [prob7, hX, pow_add]; field_simp; ring
  have hΦl : ∀ a : Fin (g + 3), (a : ℕ) ≤ g →
      expTransfer M μ a = 2 ^ (a : ℕ) * (4 / X) * φX := by
    intro a ha; rw [expTransfer_sd_ladder hg hs0 μ ha, hp]
  have hΦm : expTransfer M μ dmid = (1 - P.δ) * φX + P.δ * φH := expTransfer_sd_mid hg hs0 μ
  have hΦt : expTransfer M μ dtop = A := expTransfer_sd_top hg hs0 μ
  have hN2 := mid_cost_ok g hg hs0 hs1
  rw [← hX, ← hcmid] at hN2
  have hR0 : expReward M 0 = 4 := by
    rw [expReward_sd, Theorem6.rewFn_of_le _ _ (by simp)]; show (2 : ℝ) ^ (0 + 2) = 4; norm_num
  have hRt : expReward M dtop = X + 1 := by
    rw [expReward_sd, Theorem6.rewFn_of_gt _ _ (by simp [dtop])]
  have hΦ0 : expTransfer M μ 0 = 4 / X * φX := by rw [hΦl 0 (by simp)]; simp
  -- a best response with zero utility earns its welfare
  have key : ∀ (α : ℝ) (a : Fin (g + 3)), 0 ≤ α → α * expTransfer M μ a = M.cost a →
      (∀ b, α * expTransfer M μ b - M.cost b ≤ 0) →
      expReward M a - M.cost a ≤ CURat M μ := by
    intro α a hα heq hb
    have hbr : M.BestResponse (curvedWage M α μ) a := by
      refine (bestResponse_curvedWage_iff M μ).2 fun b => ?_
      have := hb b; linarith
    have hpart : M.Participates 0 (curvedWage M α μ) a := by
      show 0 ≤ _; rw [agentUtility_curvedWage]; linarith
    have h1 := profit_le_payoff_of_bestResponse_participates hbr hpart
    rw [profit_curvedWage, heq] at h1
    exact h1.trans (payoff_le_CURat M μ hα)
  by_cases hcase : A * (2 + s) ≤ 4 / X * φX * (X + s)
  · -- the bottom action
    set α := (2 + s) / (4 / X * φX) with hα
    have hden : 0 < 4 / X * φX := by positivity
    have hα0 : 0 ≤ α := by positivity
    have hαΦ : α * (4 / X * φX) = 2 + s := by rw [hα]; field_simp
    have hαA : α * A ≤ X + s := by
      rw [hα, div_mul_eq_mul_div, div_le_iff₀ hden]; linarith
    have h := key α 0 hα0 (by rw [hΦ0, hc0, hαΦ]) fun b => by
      rcases fin_cases3 b with hb | rfl | rfl
      · rw [hΦl b hb]
        have := hcladder b hb
        calc α * (2 ^ (b : ℕ) * (4 / X) * φX) - M.cost b
            = 2 ^ (b : ℕ) * (α * (4 / X * φX)) - M.cost b := by ring
          _ ≤ 0 := by rw [hαΦ]; linarith
      · rw [hΦm]
        have e1 : α * ((1 - P.δ) * φX + P.δ * φH) ≤ (1 - P.δ) * (α * φX) + P.δ * (α * A) := by
          have h1 : P.δ * (α * φH) ≤ P.δ * (α * A) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHA hα0) hδ0.le
          have h2 : α * ((1 - P.δ) * φX + P.δ * φH) = (1 - P.δ) * (α * φX) + P.δ * (α * φH) := by
            ring
          rw [h2]; linarith
        have e2 : α * φX = (2 + s) * X / 4 := by
          have : α * φX = α * (4 / X * φX) * X / 4 := by field_simp
          rw [this, hαΦ]
        rw [e2] at e1
        have : P.δ * (α * A) ≤ P.δ * (X + s) := mul_le_mul_of_nonneg_left hαA hδ0.le
        linarith
      · rw [hΦt, hctop]; linarith
    rw [hR0, hc0] at h
    linarith
  · -- the top action
    push Not at hcase
    set α := (X + s) / A with hα
    have hα0 : 0 ≤ α := by positivity
    have hαA : α * A = X + s := by rw [hα]; field_simp
    have hαφX : α * (4 / X * φX) < 2 + s := by
      rw [hα, div_mul_eq_mul_div, div_lt_iff₀ hApos]; linarith
    have h := key α dtop hα0 (by rw [hΦt, hctop, hαA]) fun b => by
      rcases fin_cases3 b with hb | rfl | rfl
      · rw [hΦl b hb]
        have := hcladder b hb
        have hpow : (0 : ℝ) ≤ 2 ^ (b : ℕ) := by positivity
        have h3 := mul_le_mul_of_nonneg_left hαφX.le hpow
        calc α * (2 ^ (b : ℕ) * (4 / X) * φX) - M.cost b
            = 2 ^ (b : ℕ) * (α * (4 / X * φX)) - M.cost b := by ring
          _ ≤ 0 := by linarith
      · rw [hΦm]
        have e1 : α * ((1 - P.δ) * φX + P.δ * φH) ≤ (1 - P.δ) * (α * φX) + P.δ * (α * A) := by
          have h1 : P.δ * (α * φH) ≤ P.δ * (α * A) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHA hα0) hδ0.le
          have h2 : α * ((1 - P.δ) * φX + P.δ * φH) = (1 - P.δ) * (α * φX) + P.δ * (α * φH) := by
            ring
          rw [h2]; linarith
        have e2 : α * φX ≤ (2 + s) * X / 4 := by
          have : α * φX = α * (4 / X * φX) * X / 4 := by field_simp
          rw [this]
          have := mul_le_mul_of_nonneg_right hαφX.le hXpos.le
          linarith
        rw [hαA] at e1
        have : (1 - P.δ) * (α * φX) ≤ (1 - P.δ) * ((2 + s) * X / 4) :=
          mul_le_mul_of_nonneg_left e2 (by linarith)
        linarith
      · rw [hΦt, hctop, hαA]; linarith
    rw [hRt, hctop] at h
    linarith

/-! ### Rescaling the costs to start at `1` -/

theorem noDominatedActions_smul {ι : Type*} {R c : ι → ℝ} (h : NoDominatedActions R c) {σ : ℝ}
    (hσ : 0 < σ) : NoDominatedActions (fun a => σ * R a) (fun a => σ * c a) :=
  ⟨fun _ _ hab => h.1 (mul_left_cancel₀ hσ.ne' hab), fun a b hab =>
    mul_lt_mul_of_pos_left (h.2 a b (lt_of_mul_lt_mul_left hab hσ.le)) hσ⟩

theorem uniqueWelfareMaximizer_smul {ι : Type*} {R c : ι → ℝ} (h : UniqueWelfareMaximizer R c)
    {σ : ℝ} (hσ : 0 < σ) : UniqueWelfareMaximizer (fun a => σ * R a) (fun a => σ * c a) := by
  obtain ⟨a, ha, hu⟩ := h
  refine ⟨a, fun b => ?_, fun y hy => hu y fun b => ?_⟩
  · have := mul_le_mul_of_nonneg_left (ha b) hσ.le; simp only at this ⊢; nlinarith
  · have := hy b; simp only at this
    have h2 : σ * (R b - c b) ≤ σ * (R y - c y) := by nlinarith
    exact le_of_mul_le_mul_left h2 hσ

/-- The scale `1/(2 + s)` that puts the cheapest cost at `1`. -/
noncomputable def scale7 (g : ℕ) : ℝ := 1 / (2 + shift7 g)

theorem scale7_pos (g : ℕ) : 0 < scale7 g := by
  unfold scale7; have := shift7_pos g; positivity

/-- **The `n = g + 3 ≥ 4` witness**: `W7` with costs and rewards rescaled by `1/(2 + s)`. -/
noncomputable abbrev F7 (g : ℕ) (hg : 0 < g) : Model (Fin (g + 3)) (Fin (g + 3)) :=
  scaledModel (W7 g hg) (scale7 g) (scale7_pos g).le

theorem F7_spec (g : ℕ) (hg : 0 < g) {C : ℝ} (hC : (2 : ℝ) ^ (g + 2) ≤ C) :
    IsCostRangeSetting (F7 g hg) C ∧ StrictMono (F7 g hg).reward ∧
      EveryOutcomeReachable (F7 g hg) ∧ MLRP (F7 g hg) ∧ (∀ lam, 0 < CURat (F7 g hg) lam) ∧
      ((((g + 3 : ℕ) : ℝ) - 1) / 2) * CUR (F7 g hg) ≤ OPT (F7 g hg) := by
  set s := shift7 g with hs_def
  have hs0 : 0 ≤ s := (shift7_pos g).le
  have hspos : 0 < s := shift7_pos g
  have hs1 : s < 1 := shift7_lt_one g
  set P := params7 g
  set σ := scale7 g with hσ_def
  have hσ : 0 < σ := scale7_pos g
  set D := dropModel g P s hs0
  set W := W7 g hg
  set T := Theorem6.model (g + 2) P
  have hθ : (0 : ℝ) < 1 / g := div_pos one_pos (by exact_mod_cast hg)
  have hgap : 1 / (g : ℝ) * ((g : ℝ) - 1) / 2 < T.reward 3 - T.reward 2 := by
    have h32 : T.reward 3 - T.reward 2 = 1 / 2 := by
      rw [Theorem6.reward_eq]; simp; ring
    rw [h32]
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    have : 1 / (g : ℝ) * ((g : ℝ) - 1) = 1 - 1 / g := by field_simp
    rw [this]
    linarith
  have hrT : ∀ o, 0 ≤ T.reward o := (Theorem6.isMLRPSetting (g + 2) P).1.1.1
  have hsmW : StrictMono W.reward :=
    strictMono_split_reward hg hθ (Theorem6.reward_strictMono (g + 2) P) hgap
  have hrW : ∀ j, 0 ≤ W.reward j := split_reward_nonneg hg hθ hrT hgap
  have hER : ∀ a, expReward W a = expReward D a := fun a => expReward_split hg a
  have hcW : ∀ a, W.cost a = D.cost a := fun _ => rfl
  -- costs
  have hX : Theorem6.bigX (g + 2) P = 2 ^ (g + 3) := rfl
  have hc0 : D.cost 0 = 2 + s := by
    rw [cost_drop, Theorem6.cost_eq, emb_val, costFn7_of_le g (by simp)]; norm_num
  have hctop : D.cost dtop = 2 ^ (g + 3) + s := by
    rw [cost_drop, Theorem6.cost_eq, emb_val, Theorem6.costFn_of_gt _ _ (by simp [dtop]), hX]
  have hcmono : StrictMono D.cost := fun a b hab => by
    rw [cost_drop, cost_drop]
    have := Theorem6.cost_strictMono (g + 2) P (emb_strictMono hab)
    linarith
  have hcost : ∀ a, D.cost a ∈ Set.Icc (2 + s) (2 ^ (g + 3) + s) := fun a =>
    ⟨hc0 ▸ hcmono.monotone (Fin.zero_le a),
      hctop ▸ hcmono.monotone (Fin.le_iff_val_le_val.2 (by simp [dtop]; omega))⟩
  refine ⟨⟨fun j => mul_nonneg hσ.le (hrW j), ?_, ?_, fun a => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- A1
    have h := noDominatedActions_smul (noDominatedActions_drop (g := g) (P := P) hs0) hσ
    have e1 : expReward (F7 g hg) = fun a => σ * expReward D a := by
      funext a; rw [expReward_scaledModel, hER]
    have e2 : (F7 g hg).cost = fun a => σ * D.cost a := by
      funext a; rw [cost_scaledModel]; rfl
    rw [e1, e2]; exact h
  · -- A2
    have h := uniqueWelfareMaximizer_smul (uniqueWelfareMaximizer_drop (g := g) (P := P) hs0) hσ
    have e1 : expReward (F7 g hg) = fun a => σ * expReward D a := by
      funext a; rw [expReward_scaledModel, hER]
    have e2 : (F7 g hg).cost = fun a => σ * D.cost a := by
      funext a; rw [cost_scaledModel]; rfl
    rw [e1, e2]; exact h
  · -- costs in `[1, C)`
    rw [cost_scaledModel, hcW]
    obtain ⟨h1, h2⟩ := hcost a
    have hσ' : σ * (2 + s) = 1 := by
      rw [hσ_def, scale7, ← hs_def]; field_simp
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hσ.le; linarith
    · have h3 := mul_le_mul_of_nonneg_left h2 hσ.le
      have h4 : σ * (2 ^ (g + 3) + s) < 2 ^ (g + 2) := by
        rw [hσ_def, scale7, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity), pow_succ]
        have : (2 : ℝ) ≤ 2 ^ (g + 2) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (g + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      linarith
  · -- strictly increasing rewards
    intro i j hij
    exact mul_lt_mul_of_pos_left (hsmW hij) hσ
  · exact reachable_split (θ := 1 / g) hg (reachable_drop hs0)
  · -- MLRP
    intro a a' hc
    rw [cost_scaledModel, cost_scaledModel] at hc
    exact mlrp_split hg (mlrp_drop hs0) a a' (lt_of_mul_lt_mul_left hc hσ.le)
  · -- `CURat > 0` at every curvature
    intro lam
    rw [CURat_scaledModel _ hσ]
    have h1 := one_sub_shift_le_CURat g hg (σ * lam)
    have h2 : 0 < 1 - s := by linarith
    exact mul_pos hσ (by linarith)
  · -- the ratio
    rw [CUR_scaledModel _ hσ, OPT_scaledModel _ hσ]
    have hmono : Monotone W.reward := hsmW.monotone
    have hCUR : CUR W ≤ MON W := CUR_le_MON W hrW hmono
    set B : ℝ := 1 + (1 - s) + 2 * (((g + 2 : ℕ) : ℝ) + 3) * P.δ with hB
    have hδ0 : 0 < P.δ := P.δ_pos
    have hMOND : MON D ≤ B := by
      refine MON_drop_le hs0 ?_ ?_ ?_
      · rw [Theorem6.welfare_ladder _ _ (by rw [emb_val]; simp)]
        rw [emb_val]
        show 1 + ((0 + 2 : ℕ) : ℝ) * (1 - (2 : ℝ)⁻¹) - s ≤ B
        rw [hB]; norm_num; nlinarith
      · rw [hB]; nlinarith
      · rw [hB]; linarith
    have hMON : MON W ≤ MON D := MON_split_le hg
    have hOPT : OPT D ≤ OPT W := OPT_le_OPT_split hg
    have hW := welfare_mid_le_OPT_drop (g := g) (P := P) hs0
    rw [welfare_drop, emb_dmid, Theorem6.welfare_mid (g + 2) P rfl] at hW
    have key : ((((g + 3 : ℕ) : ℝ) - 1) / 2) * B ≤
        1 + ((g + 2 : ℕ) + 1) * (1 - P.q⁻¹) + P.δ / 2 - s := by
      have hq : P.q⁻¹ = 1 / 2 := by show (2 : ℝ)⁻¹ = 1 / 2; norm_num
      have hδ : P.δ = 1 / (8 * ((g : ℝ) + 3) ^ 2) := rfl
      have hsv : s = 1 - 1 / (2 * ((g : ℝ) + 3)) := rfl
      rw [hB, hq, hδ, hsv]
      push_cast
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      rw [← sub_nonneg]
      have e : 1 + ((g : ℝ) + 2 + 1) * (1 - 1 / 2) + 1 / (8 * ((g : ℝ) + 3) ^ 2) / 2 -
          (1 - 1 / (2 * ((g : ℝ) + 3))) - ((g : ℝ) + 3 - 1) / 2 *
          (1 + (1 - (1 - 1 / (2 * ((g : ℝ) + 3)))) + 2 * ((g : ℝ) + 2 + 3) *
            (1 / (8 * ((g : ℝ) + 3) ^ 2))) =
          (((g : ℝ) + 3) ^ 2 + 5 * ((g : ℝ) + 3) + 5 / 2) / (8 * ((g : ℝ) + 3) ^ 2) := by
        field_simp; ring
      rw [e]; positivity
    have hn : (0 : ℝ) ≤ (((g + 3 : ℕ) : ℝ) - 1) / 2 := by
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      push_cast; linarith
    have : ((((g + 3 : ℕ) : ℝ) - 1) / 2) * CUR W ≤ OPT W :=
      calc ((((g + 3 : ℕ) : ℝ) - 1) / 2) * CUR W
          ≤ ((((g + 3 : ℕ) : ℝ) - 1) / 2) * B :=
            mul_le_mul_of_nonneg_left (hCUR.trans (hMON.trans hMOND)) hn
        _ ≤ _ := key
        _ ≤ OPT D := hW
        _ ≤ OPT W := hOPT
    nlinarith

end Drop


end PortCorollary7

-- OPEN: PORTING §5.3 (an instance of main.tex Open question 1). Trivial for `n = 3`
-- (`(n − 1)/2 = 1`); open for `n ≥ 4`.
/-- **Port of DRT Cor 7 (sup over λ).** (PORTING #34(a).) For every range `[1, C)` with
`log₂(2C) ≥ 3` there is a setting with `n = ⌊log₂(2C)⌋` actions and `n` outcomes, satisfying
MLRP, with all costs in `[1, C)`, where curved contracts lose a factor of at least `(n − 1)/2`. -/
def port_corollary7_a : Prop :=
  ∀ C : ℝ, 1 < C → 3 ≤ Real.logb 2 (2 * C) → ∀ n : ℕ, n = ⌊Real.logb 2 (2 * C)⌋₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CUR M ∧ ((n - 1) / 2) * CUR M ≤ OPT M

theorem port_corollary7_a_verdict : port_corollary7_a := by
  intro C hC₁ hC n hn
  rcases Nat.eq_or_lt_of_le (PortCorollary7.n_ge_three hC hn) with h3 | h4
  · subst h3; exact PortCorollary7.case_three_a C hC₁ hC
  · obtain ⟨g, rfl⟩ : ∃ g, n = g + 3 := ⟨n - 3, by omega⟩
    have hg : 0 < g := by omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := PortCorollary7.F7_spec g hg (PortCorollary7.two_pow_le_C hC₁ hn)
    exact ⟨PortCorollary7.F7 g hg, h1, h2, h3, h4, (h5 0).trans_le (CURat_le_CUR _ 0), h6⟩

/-- **Port of DRT Cor 7 (fixed λ).** (PORTING #34(b); expected verdict: unclear, as for
`port_corollary6_b`: the cost range is fixed.) For every curvature `λ` and every range `[1, C)`
with `log₂(2C) ≥ 3` there is a setting as in `port_corollary7_a` where curved contracts of
curvature `λ` lose a factor of at least `(n − 1)/2`. -/
def port_corollary7_b : Prop :=
  ∀ lam : ℝ, ∀ C : ℝ, 1 < C → 3 ≤ Real.logb 2 (2 * C) → ∀ n : ℕ,
    n = ⌊Real.logb 2 (2 * C)⌋₊ →
    ∃ M : Model (Fin n) (Fin n),
      IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧
        0 < CURat M lam ∧ ((n - 1) / 2) * CURat M lam ≤ OPT M

theorem port_corollary7_b_verdict : port_corollary7_b := by
  intro lam C hC₁ hC n hn
  rcases Nat.eq_or_lt_of_le (PortCorollary7.n_ge_three hC hn) with h3 | h4
  · subst h3; exact PortCorollary7.case_three_b lam C hC₁ hC
  · obtain ⟨g, rfl⟩ : ∃ g, n = g + 3 := ⟨n - 3, by omega⟩
    have hg : 0 < g := by omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := PortCorollary7.F7_spec g hg (PortCorollary7.two_pow_le_C hC₁ hn)
    refine ⟨PortCorollary7.F7 g hg, h1, h2, h3, h4, h5 lam, ?_⟩
    have hn : (0 : ℝ) ≤ (((g + 3 : ℕ) : ℝ) - 1) / 2 := by
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      push_cast; linarith
    exact (mul_le_mul_of_nonneg_left (CURat_le_CUR _ lam) hn).trans h6

end CurvedContracts
