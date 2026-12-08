/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Results.Theorem3

/-!
# DRT Theorem 7: Theorem 3 with three outcomes (App. F.2)

Blueprint: `blueprint/Theorem7.md`.
The statement is identical to `theorem7` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Theorem7

open Theorem3

/-! ### The three-outcome setting (DRT App. F.2), for `n = k + 1 ≥ 2` actions

Outcomes have rewards `(0, R_k, R_k + 1)`, where `R_i = δ⁻¹ ^ i` is the ladder of Theorem 3.
Action `a < k` puts `δ ^ (k − a)` on outcome `1` and the rest on outcome `0`, so its expected
reward is `R_a`; the top action `k` puts `η` on outcome `2` and the rest on outcome `1`, so its
expected reward is `R_k + η`. Costs are the ladder's `c_a` (no shift). -/

section Model

variable (k : ℕ) {δ η : ℝ}

/-- The weights of action `a` on the three outcomes. -/
noncomputable def weights (δ η : ℝ) (a : ℕ) : Fin 3 → ℝ :=
  if a = k then ![0, 1 - η, η] else ![1 - δ ^ (k - a), δ ^ (k - a), 0]

theorem weights_nonneg (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a : ℕ)
    (o : Fin 3) : 0 ≤ weights k δ η a o := by
  have h1 := pow_le_one₀ (n := k - a) hδ0 hδ1
  have h2 := pow_nonneg hδ0 (k - a)
  unfold weights
  split_ifs <;> fin_cases o <;> simp <;> linarith

theorem weights_sum (δ η : ℝ) (a : ℕ) : ∑ o, weights k δ η a o = 1 := by
  unfold weights
  split_ifs <;> simp [Fin.sum_univ_three]

variable (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1)

/-- The setting `(A″_n, Ω₃)` of DRT App. F.2 with `n = k + 1` actions. -/
noncomputable def model : Model (Fin (k + 1)) (Fin 3) where
  law a := simplexOfFun (weights k δ η a) (weights_nonneg k hδ.1.le hδ.2.le hη.1.le hη.2.le a)
    (weights_sum k δ η a)
  cost a := ladderCost δ 0 a
  cost_nonneg a := ladderCost_nonneg hδ.1 hδ.2 le_rfl a
  reward := ![0, δ⁻¹ ^ k, δ⁻¹ ^ k + 1]

theorem weights_model (a : Fin (k + 1)) (o : Fin 3) :
    ((model k hδ hη).law a).weights o = weights k δ η a o := by
  simp only [model, simplexOfFun_weights]

theorem cost_model (a : Fin (k + 1)) : (model k hδ hη).cost a = ladderCost δ 0 a :=
  rfl

theorem payment_model (t : Fin 3 → ℝ) (a : Fin (k + 1)) :
    (model k hδ hη).payment t a =
      weights k δ η a 0 * t 0 + weights k δ η a 1 * t 1 + weights k δ η a 2 * t 2 := by
  simp only [Model.payment, model, expectedUtility_simplexOfFun, Fin.sum_univ_three]

theorem pow_sub_mul_inv_pow (hδ0 : δ ≠ 0) {a : ℕ} (ha : a ≤ k) :
    δ ^ (k - a) * δ⁻¹ ^ k = δ⁻¹ ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left, pow_add δ⁻¹, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hδ0,
    one_pow, mul_one]

/-- The expected reward is the ladder's `R_a`, plus `η` at the top action. -/
theorem expReward_model (a : Fin (k + 1)) :
    expReward (model k hδ hη) a = δ⁻¹ ^ (a : ℕ) + if (a : ℕ) = k then η else 0 := by
  rw [expReward, payment_model]
  simp only [model, weights]
  by_cases h : (a : ℕ) = k
  · simp only [h, ↓reduceIte]
    simp
    ring
  · simp only [h, ↓reduceIte]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_zero, zero_add,
      zero_mul, add_zero, Matrix.head_cons, Matrix.tail_cons]
    exact pow_sub_mul_inv_pow k hδ.1.ne' (Nat.lt_succ_iff.mp a.isLt)

end Model

section Facts

variable {k : ℕ} {δ η : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1)

theorem strictMono_reward_model : StrictMono (model k hδ hη).reward := by
  have hR : 0 < δ⁻¹ ^ k := pow_pos (inv_pos.mpr hδ.1) k
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · simpa [model, -inv_pow] using hR
  · simp [model]

theorem reward_nonneg_model (j : Fin 3) : 0 ≤ (model k hδ hη).reward j := by
  have hR : 0 < δ⁻¹ ^ k := pow_pos (inv_pos.mpr hδ.1) k
  fin_cases j <;> simp [model, -inv_pow] <;> linarith

omit hδ hη in
theorem extra_nonneg (hη0 : 0 ≤ η) (a : ℕ) : 0 ≤ if a = k then η else 0 := by
  split_ifs
  · exact hη0
  · exact le_rfl

omit hδ hη in
theorem extra_le (hη0 : 0 ≤ η) (a : ℕ) : (if a = k then η else 0) ≤ η := by
  split_ifs
  · exact le_rfl
  · exact hη0

theorem strictMono_expReward_model : StrictMono (expReward (model k hδ hη)) := by
  intro a b hab
  have hab' : (a : ℕ) < b := hab
  have ha : (a : ℕ) ≠ k := by
    have := b.isLt
    omega
  rw [expReward_model, expReward_model]
  simp only [ha, ↓reduceIte, add_zero]
  have h1 : δ⁻¹ ^ (a : ℕ) < δ⁻¹ ^ (b : ℕ) := pow_lt_pow_right₀ ((one_lt_inv₀ hδ.1).mpr hδ.2) hab'
  linarith [extra_nonneg (k := k) hη.1.le (b : ℕ)]

theorem strictMono_cost_model : StrictMono (model k hδ hη).cost :=
  fun _ _ hab => ladderCost_strictMono hδ.1 hδ.2 0 hab

/-- The welfare is the ladder's `1 + a (1 − δ)`, plus `η` at the top action. -/
theorem welfare_model (a : Fin (k + 1)) :
    welfare (model k hδ hη) a = 1 + (a : ℕ) * (1 - δ) + if (a : ℕ) = k then η else 0 := by
  rw [welfare, expReward_model, cost_model]
  have := ladder_welfare (δ := δ) 0 a
  linarith

theorem strictMono_welfare_model :
    StrictMono fun a => expReward (model k hδ hη) a - (model k hδ hη).cost a := by
  intro a b hab
  have h := welfare_model hδ hη a
  have h' := welfare_model hδ hη b
  rw [welfare] at h h'
  dsimp only
  rw [h, h']
  have hab' : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
  have ha : (a : ℕ) ≠ k := by
    have := b.isLt
    have : (a : ℕ) < b := hab
    omega
  simp only [ha, ↓reduceIte, add_zero]
  have := extra_nonneg (k := k) hη.1.le (b : ℕ)
  have : 0 < 1 - δ := by linarith [hδ.2]
  nlinarith

theorem everyOutcomeReachable_model (hk : 1 ≤ k) : EveryOutcomeReachable (model k hδ hη) := by
  have h0 : (0 : ℕ) ≠ k := by omega
  have hp : 0 < δ ^ k := pow_pos hδ.1 k
  have hp1 : δ ^ k < 1 := pow_lt_one₀ hδ.1.le hδ.2 (by omega)
  intro j
  fin_cases j
  · refine ⟨0, ?_⟩
    rw [weights_model, weights]
    simp only [Fin.val_zero, h0, ↓reduceIte, Nat.sub_zero]
    simpa using hp1
  · refine ⟨0, ?_⟩
    rw [weights_model, weights]
    simp only [Fin.val_zero, h0, ↓reduceIte, Nat.sub_zero]
    simpa using hp
  · refine ⟨Fin.last k, ?_⟩
    rw [weights_model, weights, Fin.val_last]
    simpa using hη.1

theorem mlrp_model : MLRP (model k hδ hη) := by
  intro a a' hlt j j' hjj'
  have haa' : (a : ℕ) < a' := (ladderCost_strictMono hδ.1 hδ.2 0).lt_iff_lt.mp hlt
  have ha : (a : ℕ) ≠ k := by
    have := a'.isLt
    omega
  have hp : δ ^ (k - (a : ℕ)) ≤ δ ^ (k - (a' : ℕ)) :=
    pow_le_pow_of_le_one hδ.1.le hδ.2.le (by omega)
  have hp0 : 0 ≤ δ ^ (k - (a : ℕ)) := pow_nonneg hδ.1.le _
  have hp1 : δ ^ (k - (a : ℕ)) ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
  have hq0 : 0 ≤ δ ^ (k - (a' : ℕ)) := pow_nonneg hδ.1.le _
  have hq1 : δ ^ (k - (a' : ℕ)) ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
  have hη0 := hη.1
  have hη1 := hη.2
  rw [weights_model, weights_model, weights_model, weights_model]
  unfold weights
  simp only [ha, ↓reduceIte]
  by_cases ha' : (a' : ℕ) = k
  · simp only [ha', ↓reduceIte]
    fin_cases j <;> fin_cases j' <;> simp at hjj' ⊢ <;> nlinarith
  · simp only [ha', ↓reduceIte]
    fin_cases j <;> fin_cases j' <;> simp at hjj' ⊢
    nlinarith

theorem isMLRPSetting_model (hk : 1 ≤ k) : IsMLRPSetting (model k hδ hη) :=
  ⟨⟨⟨reward_nonneg_model hδ hη,
    noDominatedActions_of_strictMono (strictMono_expReward_model hδ hη) (strictMono_cost_model hδ hη),
    uniqueWelfareMaximizer_of_strictMono (by omega) (strictMono_welfare_model hδ hη),
    ⟨0, ladderCost_zero 0⟩⟩,
    (strictMono_reward_model hδ hη).monotone, everyOutcomeReachable_model hδ hη hk⟩,
    strictMono_reward_model hδ hη, mlrp_model hδ hη⟩

omit hδ hη in
theorem half_le_gap (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) : 1 / 2 ≤ δ⁻¹ + δ - 2 := by
  have h : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0.ne'
  have h1 : 0 ≤ (1 / 2 - δ) * (2 - δ) := mul_nonneg (by linarith) (by linarith)
  have h2 : 2 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ0]
    linarith
  nlinarith

/-- `N = n`: the share `α_i = 1 − δ ^ i` implements action `i` (the extra mass `η` of the top
action is smaller than the margin `δ⁻¹ + δ − 2` of the ladder). -/
theorem implements_model (hδ2 : δ ≤ 1 / 2) (hη4 : η ≤ 1 / 4) (i : Fin (k + 1)) :
    Implements (model k hδ hη) (linearWage (model k hδ hη) (1 - δ ^ (i : ℕ))) i := by
  have hpow0 : 0 ≤ δ ^ (i : ℕ) := pow_nonneg hδ.1.le _
  have hpow1 : δ ^ (i : ℕ) ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
  have hgap := half_le_gap hδ.1 hδ2
  have hU : ∀ m : Fin (k + 1), (1 - δ ^ (i : ℕ)) * expReward (model k hδ hη) m -
      (model k hδ hη).cost m = ((1 - δ ^ (i : ℕ)) * δ⁻¹ ^ (m : ℕ) - ladderCost δ 0 m) +
        (1 - δ ^ (i : ℕ)) * (if (m : ℕ) = k then η else 0) := fun m => by
    rw [expReward_model, cost_model]
    ring
  have hei : 0 ≤ (1 - δ ^ (i : ℕ)) * (if (i : ℕ) = k then η else 0) :=
    mul_nonneg (by linarith) (extra_nonneg (k := k) hη.1.le _)
  have hlt : ∀ m : Fin (k + 1), i < m →
      (1 - δ ^ (i : ℕ)) * expReward (model k hδ hη) m - (model k hδ hη).cost m <
        (1 - δ ^ (i : ℕ)) * expReward (model k hδ hη) i - (model k hδ hη).cost i := by
    intro m hm
    rw [hU, hU]
    have h1 := ladder_util_add_gap_le hδ.1 hδ.2 0 (show (i : ℕ) < m from hm)
    have h2 : (1 - δ ^ (i : ℕ)) * (if (m : ℕ) = k then η else 0) ≤ η := by
      have := extra_le (k := k) hη.1.le (m : ℕ)
      have := extra_nonneg (k := k) hη.1.le (m : ℕ)
      nlinarith
    linarith
  refine implements_linearWage_of (by linarith) (strictMono_expReward_model hδ hη).monotone
    (fun m => ?_) hlt ?_
  · rcases le_or_gt m i with h | h
    · rw [hU, hU]
      have h1 := ladder_util_le hδ.1 hδ.2 0 (show (m : ℕ) ≤ i from h)
      have h2 : (1 - δ ^ (i : ℕ)) * (if (m : ℕ) = k then η else 0) ≤
          (1 - δ ^ (i : ℕ)) * (if (i : ℕ) = k then η else 0) := by
        by_cases hm : (m : ℕ) = k
        · have hi : (i : ℕ) = k := by
            have := i.isLt
            have : (m : ℕ) ≤ i := h
            omega
          simp only [hm, hi, ↓reduceIte, le_refl]
        · simp only [hm, ↓reduceIte, mul_zero]
          exact hei
      linarith
    · exact (hlt m h).le
  · rw [hU, ladder_util_self hδ.1.ne']
    have : (0 : ℝ) ≤ (i : ℕ) * (1 - δ) := mul_nonneg (Nat.cast_nonneg _) (by linarith [hδ.2])
    linarith

theorem N_model (hδ2 : δ ≤ 1 / 2) (hη4 : η ≤ 1 / 4) : N (model k hδ hη) = k + 1 := by
  have h : linImpl (model k hδ hη) = Set.univ := Set.eq_univ_of_forall fun i =>
    ⟨1 - δ ^ (i : ℕ), ⟨by linarith [pow_le_one₀ (n := (i : ℕ)) hδ.1.le hδ.2.le],
      by linarith [pow_nonneg hδ.1.le (i : ℕ)]⟩, implements_model hδ hη hδ2 hη4 i⟩
  rw [N, h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem one_le_ALG_model (hk : 1 ≤ k) (hδ2 : δ ≤ 1 / 2) (hη4 : η ≤ 1 / 4) :
    1 ≤ ALG (model k hδ hη) := by
  have hp := payoff_linearWage_of_implements (implements_model hδ hη hδ2 hη4 (0 : Fin (k + 1)))
  have h0 : (0 : ℕ) ≠ k := by omega
  rw [expReward_model] at hp
  simp only [Fin.val_zero, h0, ↓reduceIte, pow_zero, sub_self, sub_zero, add_zero,
    mul_one] at hp
  rw [← hp]
  exact payoff_le_ALG (by norm_num)

/-- Every linear contract earns at most `1 + 2η`: below the top action as in Theorem 3, and at the
top action IC against its predecessor bounds `(1 − α)(R_k + η)`. -/
theorem ALG_model_le (hk : 1 ≤ k) (hδ2 : δ ≤ 1 / 2) : ALG (model k hδ hη) ≤ 1 + 2 * η := by
  have hη0 := hη.1
  refine ALG_le_of_forall_implements (by linarith) fun α hα i hi => ?_
  obtain ⟨i, hi'⟩ := i
  cases i with
  | zero =>
    have h0 : (0 : ℕ) ≠ k := by omega
    rw [expReward_model]
    simp only [h0, ↓reduceIte, pow_zero, add_zero, mul_one]
    linarith
  | succ m =>
    have hbr := (implements_linearWage_iff.mp hi).1.1 ⟨m, by omega⟩
    rw [expReward_model, expReward_model, cost_model, cost_model] at hbr
    have hm : m ≠ k := by omega
    simp only [hm, ↓reduceIte, add_zero] at hbr
    rw [expReward_model]
    have hstep := ladder_step hδ.1.ne' 0 α m
    have hR : 0 < δ⁻¹ ^ (m + 1) := pow_pos (inv_pos.mpr hδ.1) _
    by_cases hmk : m + 1 = k
    · simp only [hmk, ↓reduceIte] at hbr ⊢
      rw [← hmk] at hbr ⊢
      -- `0 ≤ (1 − δ)(1 − P) + α η` with `P = (1 − α) R_{m+1}`.
      have hkey : 0 ≤ (1 - δ) * (1 - (1 - α) * δ⁻¹ ^ (m + 1)) + α * η := by linarith
      rcases le_or_gt α 1 with hα1 | hα1
      · rcases le_or_gt ((1 - α) * δ⁻¹ ^ (m + 1)) 1 with hP | hP
        · nlinarith
        · have h1 : 0 ≤ (1 / 2 - δ) * ((1 - α) * δ⁻¹ ^ (m + 1) - 1) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
      · nlinarith
    · simp only [hmk, ↓reduceIte, add_zero] at hbr ⊢
      have := ladder_share_bound hδ.1 hδ.2 hbr
      linarith

/-- Paying `c_k / η` on the new top outcome implements the top action and extracts its full
welfare `1 + k (1 − δ) + η`. -/
theorem welfare_top_le_OPT : 1 + k * (1 - δ) + η ≤ OPT (model k hδ hη) := by
  set M := model k hδ hη
  set t : Fin 3 → ℝ := Pi.single 2 (ladderCost δ 0 k / η) with ht
  have hcost := ladderCost_nonneg hδ.1 hδ.2 le_rfl k
  have hpay : ∀ a : Fin (k + 1), M.payment t a = if (a : ℕ) = k then ladderCost δ 0 k else 0 := by
    intro a
    rw [ht, payment_single, weights_model, weights]
    split_ifs
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      field_simp [hη.1.ne']
    · simp
  have hLL : Model.LimitedLiability t := fun o => by
    rw [ht, Pi.single_apply]
    split_ifs
    · exact div_nonneg hcost hη.1.le
    · exact le_rfl
  have hU : ∀ a : Fin (k + 1), M.agentUtility t a =
      (if (a : ℕ) = k then ladderCost δ 0 k else 0) - ladderCost δ 0 a := fun a => by
    rw [Model.agentUtility, hpay, cost_model]
  have h0 : M.agentUtility t (Fin.last k) = 0 := by
    rw [hU, Fin.val_last]
    simp only [↓reduceIte, sub_self]
  have hbr : M.BestResponse t (Fin.last k) := by
    intro j
    rw [h0, hU]
    split_ifs with hj
    · rw [hj, sub_self]
    · linarith [ladderCost_nonneg hδ.1 hδ.2 le_rfl (j : ℕ)]
  have hmax : ∀ b, welfare M b ≤ welfare M (Fin.last k) :=
    fun b => (strictMono_welfare_model hδ hη).monotone (Fin.le_last b)
  obtain ⟨-, hpayoff⟩ := implements_of_full_extraction hbr h0 hmax
  rw [welfare_model, Fin.val_last] at hpayoff
  simp only [↓reduceIte] at hpayoff
  rw [← hpayoff]
  exact payoff_le_OPT hLL

end Facts

/-! ### One action (`n = 1`): the auditors' witness -/

section One

/-- One action of cost `0` with law `(1/3, 1/3, 1/3)` on rewards `(0, 1, 2)`. -/
noncomputable def oneModel : Model (Fin 1) (Fin 3) where
  law _ := simplexOfFun ![1 / 3, 1 / 3, 1 / 3] (fun o => by fin_cases o <;> norm_num)
    (by rw [Fin.sum_univ_three]; norm_num)
  cost _ := 0
  cost_nonneg _ := le_rfl
  reward := ![0, 1, 2]

theorem expReward_oneModel (a : Fin 1) : expReward oneModel a = 1 := by
  simp only [expReward, Model.payment, oneModel, expectedUtility_simplexOfFun, Fin.sum_univ_three]
  norm_num

theorem isMLRPSetting_oneModel : IsMLRPSetting oneModel := by
  have hR : StrictMono oneModel.reward := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [oneModel]
  refine ⟨⟨⟨fun j => ?_, ⟨fun a b _ => Subsingleton.elim a b, fun a b h => ?_⟩,
    ⟨0, fun a' => by rw [Subsingleton.elim a' 0], fun b _ => Subsingleton.elim b 0⟩,
    ⟨0, rfl⟩⟩, hR.monotone, fun j => ⟨0, ?_⟩⟩, hR, fun a a' h => ?_⟩
  · fin_cases j <;> simp [oneModel]
  · rw [Subsingleton.elim a b] at h
    exact absurd h (lt_irrefl _)
  · simp only [oneModel, simplexOfFun_weights]
    fin_cases j <;> norm_num
  · exact absurd h (lt_irrefl _)

theorem implements_oneModel : Implements oneModel (linearWage oneModel 0) 0 := by
  refine implements_linearWage_of zero_le_one (fun a b _ => by rw [Subsingleton.elim a b])
    (fun m => by rw [Subsingleton.elim m 0]) (fun m hm => ?_) ?_
  · exact absurd hm (by rw [Subsingleton.elim m 0]; exact lt_irrefl _)
  · rw [expReward_oneModel]
    simp [oneModel]

theorem ALG_oneModel : ALG oneModel = 1 := by
  refine le_antisymm (ALG_le_of_forall_implements zero_le_one fun α hα a _ => ?_) ?_
  · rw [expReward_oneModel]
    linarith
  · have hp := payoff_linearWage_of_implements implements_oneModel
    rw [expReward_oneModel, sub_zero, mul_one] at hp
    rw [← hp]
    exact payoff_le_ALG le_rfl

theorem N_oneModel : N oneModel = 1 := by
  have h : linImpl oneModel = Set.univ := Set.eq_univ_of_forall fun i => by
    rw [Subsingleton.elim i 0]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, implements_oneModel⟩
  rw [N, h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end One

end Theorem7

open Theorem7

section

variable {A O : Type*}

/-- **DRT Theorem 7** (Appendix F.2: Theorem 3 with only `m = 3` outcomes). For every `n` and
`ε > 0` there is a setting with `n` actions and `3` outcomes, satisfying MLRP, where linear
contracts lose a factor of at least `n − ε`.

DRT state "at least `n`", but their proof shows `OPT/ALG → n` along a family of settings, and
Theorem 2 gives `OPT ≤ n · ALG`; the statement is the `n − ε` version the proof establishes. It
also gives DRT's summary claim (d): with `m ≥ 3` outcomes the loss can be arbitrarily large. As
DRT remark, all `n` actions are linearly implementable even with only three outcomes (`N = n`). -/
theorem theorem7 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M ∧ N M = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- One action: `ALG = 1 ≤ OPT`.
    refine ⟨oneModel, isMLRPSetting_oneModel, by rw [ALG_oneModel]; exact one_pos, ?_, N_oneModel⟩
    have hOPT := ALG_le_OPT (M := oneModel) isMLRPSetting_oneModel.1.1.1
    rw [ALG_oneModel] at hOPT ⊢
    push_cast
    linarith
  · -- DRT's parameters: the ladder ratio `δ` and the extra mass `η` of the top action.
    set δ : ℝ := min (1 / 2) (ε / (2 * (k + 1))) with hδdef
    set η : ℝ := min (1 / 4) (ε / (4 * (k + 1))) with hηdef
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη4 : η ≤ 1 / 4 := min_le_left _ _
    have hδε : δ * (k + 1) ≤ ε / 2 :=
      calc δ * (k + 1) ≤ ε / (2 * (k + 1)) * (k + 1) := by gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp
    have hηε : η * (k + 1) ≤ ε / 4 :=
      calc η * (k + 1) ≤ ε / (4 * (k + 1)) * (k + 1) := by gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0, by linarith⟩
    have hη : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη0, by linarith⟩
    have hALG1 := one_le_ALG_model hδ hη hk hδ2 hη4
    have hALG2 := ALG_model_le hδ hη hk hδ2
    have hOPT := welfare_top_le_OPT (k := k) hδ hη
    refine ⟨model k hδ hη, isMLRPSetting_model hδ hη hk, by linarith, ?_,
      N_model hδ hη hδ2 hη4⟩
    push_cast
    have hk' : (0 : ℝ) ≤ k := k.cast_nonneg
    rcases le_or_gt ((k : ℝ) + 1 - ε) 0 with h | h
    · have : ((k : ℝ) + 1 - ε) * ALG (model k hδ hη) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (by linarith)
      nlinarith
    · have e1 : ((k : ℝ) + 1 - ε) * ALG (model k hδ hη) ≤ ((k : ℝ) + 1 - ε) * (1 + 2 * η) :=
        mul_le_mul_of_nonneg_left hALG2 h.le
      have e2 : ((k : ℝ) + 1 - ε) * (1 + 2 * η) ≤ k + 1 - ε / 2 := by nlinarith
      have e3 : (k : ℝ) + 1 - ε / 2 ≤ 1 + k * (1 - δ) + η := by nlinarith
      linarith

end

end LinearContractTheory
