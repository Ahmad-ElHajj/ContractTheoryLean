/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT Theorem 3: the factor n is tight, even under MLRP (§5.1)

Blueprint: `blueprint/Theorem3.md`.
The statement is identical to `theorem3` in `Showcase.lean`.

## The shared construction (`namespace LinearContractTheory.Theorem3`)

Corollaries 6 and 7 and Theorem 7 reuse the construction of this file.

* `pointMassModel x c hc`: action `i` leads to outcome `i` surely, with rewards `x` and costs `c`.
* The *ladder* with ratio `δ ∈ (0, 1)` and cost shift `s ≥ 0`: `R_i = δ⁻¹ ^ i` and
  `ladderCost δ s i = δ⁻¹ ^ i − (i + 1) + δ i + s`, so the welfare is `1 + i (1 − δ) − s`.
  `ladderModel n δ s` is the point-mass model with these rewards and costs.
* Real-number facts about the ladder: `ladderCost_strictMono`, `ladder_step` (the increment of
  `α R_i − c_i`), `ladder_share_bound` (IC against the predecessor gives `(1 − α) R_i ≤ 1`), and
  the behaviour at the share `α_i = 1 − δ ^ i` (`ladder_util_le`, `ladder_util_add_gap_le`,
  `ladder_util_self`).
* Facts about `ladderModel`: `isMLRPSetting_ladderModel`, `ALG_ladderModel_le_one`,
  `implements_ladderModel` (the share `1 − δ ^ i` implements `i` with payoff `1` when
  `s ≤ i (1 − δ)`), `ALG_ladderModel_eq_one`, and `implements_top_ladderModel` (paying the cost of
  the top action on the top outcome extracts its full welfare).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace Theorem3

/-! ### Settings on `Fin n` -/

section FinSettings

/-- Strictly increasing expected rewards and costs give A1. -/
theorem noDominatedActions_of_strictMono {n : ℕ} {R c : Fin n → ℝ} (hR : StrictMono R)
    (hc : StrictMono c) : NoDominatedActions R c :=
  ⟨hR.injective, fun _ _ h => hc (hR.lt_iff_lt.mp h)⟩

/-- A strictly increasing welfare gives A2, with the last action as the maximizer. -/
theorem uniqueWelfareMaximizer_of_strictMono {n : ℕ} (hn : 0 < n) {R c : Fin n → ℝ}
    (h : StrictMono fun i => R i - c i) : UniqueWelfareMaximizer R c := by
  have hle : ∀ j : Fin n, j ≤ ⟨n - 1, by omega⟩ := fun j => by
    rw [Fin.le_iff_val_le_val]
    have := j.isLt
    dsimp only
    omega
  refine ⟨⟨n - 1, by omega⟩, fun a' => h.monotone (hle a'), fun b hb => ?_⟩
  by_contra hne
  exact absurd (hb ⟨n - 1, by omega⟩) (not_le.mpr (h (lt_of_le_of_ne (hle b) hne)))

variable {O : Type*} [Fintype O]

/-- A linear contract `α ≤ 1` implements `i` if `i` maximizes `α R − c`, strictly against every
action above `i`, and `α R_i − c_i ≥ 0`: ties go to `i`, because expected rewards increase. -/
theorem implements_linearWage_of {n : ℕ} {M : Model (Fin n) O} {α : ℝ} (hα : α ≤ 1)
    (hR : Monotone (expReward M)) {i : Fin n}
    (hle : ∀ m, α * expReward M m - M.cost m ≤ α * expReward M i - M.cost i)
    (hlt : ∀ m, i < m → α * expReward M m - M.cost m < α * expReward M i - M.cost i)
    (hIR : 0 ≤ α * expReward M i - M.cost i) :
    Implements M (linearWage M α) i := by
  rw [implements_linearWage_iff]
  refine ⟨⟨hle, fun m hm => ?_⟩, hIR⟩
  have hmi : m ≤ i := by
    by_contra h
    exact absurd (hm i) (not_le.mpr (hlt m (lt_of_not_ge h)))
  exact mul_le_mul_of_nonneg_left (hR hmi) (by linarith)

/-- `ALG ≤ b` if every linear contract `α ≥ 0` gives `(1 − α) R_a ≤ b` at each action `a` that
it implements (a refused contract pays `0 ≤ b`). -/
theorem ALG_le_of_forall_implements {A : Type*} [Fintype A] {M : Model A O} {b : ℝ}
    (hb : 0 ≤ b)
    (h : ∀ α, 0 ≤ α → ∀ a, Implements M (linearWage M α) a → (1 - α) * expReward M a ≤ b) :
    ALG M ≤ b := by
  refine isLUB_ALG.2 ?_
  rintro _ ⟨α, hα, rfl⟩
  by_cases hex : ∃ a, Implements M (linearWage M α) a
  · obtain ⟨a, ha⟩ := hex
    rw [payoff_linearWage_of_implements ha]
    exact h α hα a ha
  · push Not at hex
    rw [payoff_of_forall_not hex]
    exact hb

end FinSettings

/-! ### Point-mass models -/

section PointMass

variable {n : ℕ} (x c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)

/-- The full-information model on `Fin n`: action `i` leads to outcome `i` surely, with rewards
`x` and costs `c`. -/
noncomputable def pointMassModel : Model (Fin n) (Fin n) where
  law i := StdSimplex.single i
  cost := c
  cost_nonneg := hc
  reward := x

theorem payment_pointMassModel (t : Fin n → ℝ) (i : Fin n) :
    (pointMassModel x c hc).payment t i = t i :=
  payment_eq_of_law_eq_single rfl t

theorem expReward_pointMassModel (i : Fin n) : expReward (pointMassModel x c hc) i = x i :=
  payment_pointMassModel x c hc _ i

theorem welfare_pointMassModel (i : Fin n) : welfare (pointMassModel x c hc) i = x i - c i := by
  rw [welfare, expReward_pointMassModel]
  rfl

theorem everyOutcomeReachable_pointMassModel : EveryOutcomeReachable (pointMassModel x c hc) :=
  fun j => ⟨j, by simp [pointMassModel]⟩

/-- Point masses satisfy MLRP as soon as costs increase with the index. -/
theorem mlrp_pointMassModel (hc' : StrictMono c) : MLRP (pointMassModel x c hc) := by
  intro a a' hlt j j' hjj'
  have haa' : a < a' := hc'.lt_iff_lt.mp hlt
  simp only [pointMassModel, StdSimplex.weights_single, Finsupp.single_apply]
  by_cases h1 : a' = j
  · by_cases h2 : a = j'
    · subst h1 h2
      exact absurd (haa'.trans hjj') (lt_irrefl _)
    · simp only [h2, ↓reduceIte, mul_zero]
      positivity
  · simp only [h1, ↓reduceIte, zero_mul]
    positivity

/-- Paying the cost of a welfare-maximizing action `i` on outcome `i` implements `i` and extracts
its full welfare. -/
theorem implements_single_pointMassModel {i : Fin n} (hmax : ∀ j, x j - c j ≤ x i - c i) :
    Implements (pointMassModel x c hc) (Pi.single i (c i)) i ∧
      payoff (pointMassModel x c hc) (Pi.single i (c i)) = x i - c i := by
  have hU : ∀ j, (pointMassModel x c hc).agentUtility (Pi.single i (c i)) j =
      (Pi.single i (c i) : Fin n → ℝ) j - c j := fun j => by
    rw [Model.agentUtility, payment_pointMassModel]
    rfl
  have hbr : (pointMassModel x c hc).BestResponse (Pi.single i (c i)) i := by
    intro j
    rw [hU, hU, Pi.single_eq_same, sub_self]
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same, sub_self]
    · rw [Pi.single_eq_of_ne hj, zero_sub, neg_nonpos]
      exact hc j
  have h0 : (pointMassModel x c hc).agentUtility (Pi.single i (c i)) i = 0 := by
    rw [hU, Pi.single_eq_same, sub_self]
  have hmax' : ∀ j, welfare (pointMassModel x c hc) j ≤ welfare (pointMassModel x c hc) i :=
    fun j => by
      rw [welfare_pointMassModel, welfare_pointMassModel]
      exact hmax j
  obtain ⟨himp, hpay⟩ := implements_of_full_extraction hbr h0 hmax'
  exact ⟨himp, by rw [hpay, welfare_pointMassModel]⟩

/-- The top contract `Pi.single i c_i` has limited liability and is monotone. -/
theorem single_top_limitedLiability_monotone {i : Fin n} (htop : ∀ j, j ≤ i) {v : ℝ}
    (hv : 0 ≤ v) : Model.LimitedLiability (Pi.single i v : Fin n → ℝ) ∧
      Monotone (Pi.single i v : Fin n → ℝ) := by
  have hLL : Model.LimitedLiability (Pi.single i v : Fin n → ℝ) := fun o => by
    by_cases ho : o = i
    · rw [ho, Pi.single_eq_same]
      exact hv
    · rw [Pi.single_eq_of_ne ho]
  refine ⟨hLL, fun a b hab => ?_⟩
  by_cases ha : a = i
  · have hb : b = i := le_antisymm (htop b) (ha ▸ hab)
    rw [ha, hb]
  · rw [Pi.single_eq_of_ne ha]
    exact hLL b

end PointMass

/-! ### The ladder: real-number facts -/

section Ladder

variable {δ : ℝ}

/-- The cost `c_i = δ⁻¹ ^ i − (i + 1) + δ i + s` of the ladder (DRT §5.1, (6)–(8), 0-indexed,
with DRT's `ε` as `δ` and a cost shift `s`). -/
noncomputable def ladderCost (δ s : ℝ) (i : ℕ) : ℝ :=
  δ⁻¹ ^ i - ((i : ℝ) + 1) + δ * i + s

theorem ladderCost_zero (s : ℝ) : ladderCost δ s 0 = s := by
  simp [ladderCost]

theorem inv_pow_eq_mul_inv_pow_succ (hδ : δ ≠ 0) (i : ℕ) : δ⁻¹ ^ i = δ * δ⁻¹ ^ (i + 1) := by
  have h : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
  rw [pow_succ]
  linear_combination (-(δ⁻¹ ^ i)) * h

theorem one_lt_inv_pow (hδ : 0 < δ) (hδ1 : δ < 1) {i : ℕ} (hi : i ≠ 0) : 1 < δ⁻¹ ^ i :=
  one_lt_pow₀ ((one_lt_inv₀ hδ).mpr hδ1) hi

/-- `c_{i+1} − c_i = (1 − δ)(R_{i+1} − 1)`. -/
theorem ladderCost_succ_sub (hδ : δ ≠ 0) (s : ℝ) (i : ℕ) :
    ladderCost δ s (i + 1) - ladderCost δ s i = (1 - δ) * (δ⁻¹ ^ (i + 1) - 1) := by
  have h := inv_pow_eq_mul_inv_pow_succ hδ i
  simp only [ladderCost]
  push_cast
  linear_combination (-1 : ℝ) * h

theorem ladderCost_strictMono (hδ : 0 < δ) (hδ1 : δ < 1) (s : ℝ) :
    StrictMono (ladderCost δ s) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have h := ladderCost_succ_sub hδ.ne' s i
  have h1 : 1 < δ⁻¹ ^ (i + 1) := one_lt_inv_pow hδ hδ1 (Nat.succ_ne_zero i)
  have h2 : 0 < (1 - δ) * (δ⁻¹ ^ (i + 1) - 1) := mul_pos (by linarith) (by linarith)
  linarith

theorem ladderCost_nonneg (hδ : 0 < δ) (hδ1 : δ < 1) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    0 ≤ ladderCost δ s i := by
  have := (ladderCost_strictMono hδ hδ1 s).monotone (Nat.zero_le i)
  rw [ladderCost_zero] at this
  linarith

/-- The welfare of the ladder: `R_i − c_i = 1 + i (1 − δ) − s`. -/
theorem ladder_welfare (s : ℝ) (i : ℕ) :
    δ⁻¹ ^ i - ladderCost δ s i = 1 + i * (1 - δ) - s := by
  simp only [ladderCost]
  ring

/-- **Step identity**: `(α R_{i+1} − c_{i+1}) − (α R_i − c_i) = (1 − δ)(1 − (1 − α) R_{i+1})`. -/
theorem ladder_step (hδ : δ ≠ 0) (s α : ℝ) (i : ℕ) :
    (α * δ⁻¹ ^ (i + 1) - ladderCost δ s (i + 1)) - (α * δ⁻¹ ^ i - ladderCost δ s i) =
      (1 - δ) * (1 - (1 - α) * δ⁻¹ ^ (i + 1)) := by
  have h := inv_pow_eq_mul_inv_pow_succ hδ i
  simp only [ladderCost]
  push_cast
  linear_combination (1 - α) * h

/-- If the agent weakly prefers `i + 1` to `i` under the linear contract `α`, the principal keeps
at most `1` at `i + 1`: `(1 − α) R_{i+1} ≤ 1`. -/
theorem ladder_share_bound (hδ : 0 < δ) (hδ1 : δ < 1) {s α : ℝ} {i : ℕ}
    (h : α * δ⁻¹ ^ i - ladderCost δ s i ≤ α * δ⁻¹ ^ (i + 1) - ladderCost δ s (i + 1)) :
    (1 - α) * δ⁻¹ ^ (i + 1) ≤ 1 := by
  have hstep := ladder_step hδ.ne' s α i
  have h0 : 0 ≤ (1 - δ) * (1 - (1 - α) * δ⁻¹ ^ (i + 1)) := by linarith
  have := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 - δ)).mp h0
  linarith

theorem pow_add_mul_inv_pow (hδ : δ ≠ 0) (j k : ℕ) : δ ^ (j + k) * δ⁻¹ ^ j = δ ^ k := by
  rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hδ, one_pow, one_mul]

theorem pow_mul_inv_pow_add (hδ : δ ≠ 0) (i k : ℕ) : δ ^ i * δ⁻¹ ^ (i + k) = δ⁻¹ ^ k := by
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ, one_pow, one_mul]

/-- The agent's utility at the share `α_i = 1 − δ ^ i` and action `i`: `i (1 − δ) − s`. -/
theorem ladder_util_self (hδ : δ ≠ 0) (s : ℝ) (i : ℕ) :
    (1 - δ ^ i) * δ⁻¹ ^ i - ladderCost δ s i = i * (1 - δ) - s := by
  have h := pow_add_mul_inv_pow hδ i 0
  rw [add_zero, pow_zero] at h
  have hw := ladder_welfare (δ := δ) s i
  linear_combination hw - h

/-- At the share `α_i = 1 − δ ^ i`, no action below `i` is strictly better for the agent. -/
theorem ladder_util_le (hδ : 0 < δ) (hδ1 : δ < 1) (s : ℝ) {i j : ℕ} (hji : j ≤ i) :
    (1 - δ ^ i) * δ⁻¹ ^ j - ladderCost δ s j ≤ (1 - δ ^ i) * δ⁻¹ ^ i - ladderCost δ s i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
  rw [ladder_util_self hδ.ne', sub_mul, pow_add_mul_inv_pow hδ.ne', one_mul]
  have hw := ladder_welfare (δ := δ) s j
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ - 1) k
  rw [add_sub_cancel] at hb
  push_cast
  nlinarith

/-- `δ⁻¹ + δ − 2 = (1 − δ)² / δ > 0`: the margin by which the agent strictly prefers `i` to every
action above it at the share `α_i = 1 − δ ^ i`. -/
theorem ladder_gap_pos (hδ : 0 < δ) (hδ1 : δ < 1) : 0 < δ⁻¹ + δ - 2 := by
  have h : δ⁻¹ + δ - 2 = (1 - δ) ^ 2 * δ⁻¹ := by
    field_simp
    ring
  rw [h]
  have : 0 < 1 - δ := by linarith
  positivity

/-- At the share `α_i = 1 − δ ^ i`, every action above `i` is worse for the agent by at least
`δ⁻¹ + δ − 2 > 0`. -/
theorem ladder_util_add_gap_le (hδ : 0 < δ) (hδ1 : δ < 1) (s : ℝ) {i j : ℕ} (hij : i < j) :
    (1 - δ ^ i) * δ⁻¹ ^ j - ladderCost δ s j + (δ⁻¹ + δ - 2) ≤
      (1 - δ ^ i) * δ⁻¹ ^ i - ladderCost δ s i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  rw [ladder_util_self hδ.ne', sub_mul, one_mul, pow_mul_inv_pow_add hδ.ne']
  have hw := ladder_welfare (δ := δ) s (i + k)
  have hb := one_add_mul_le_pow (by linarith [one_lt_inv₀ hδ |>.mpr hδ1] : (-2 : ℝ) ≤ δ⁻¹ - 1) k
  rw [add_sub_cancel] at hb
  have hgap := ladder_gap_pos hδ hδ1
  have hkg : 0 ≤ ((k : ℝ) - 1) * (δ⁻¹ + δ - 2) := mul_nonneg (by linarith) hgap.le
  push_cast at hw hb ⊢
  nlinarith

/-- At the share `α_i = 1 − δ ^ i`, the principal keeps `(1 − α_i) R_i = 1`. -/
theorem ladder_profit_self (hδ : δ ≠ 0) (i : ℕ) : (1 - (1 - δ ^ i)) * δ⁻¹ ^ i = 1 := by
  rw [sub_sub_cancel]
  have h := pow_add_mul_inv_pow hδ i 0
  rwa [add_zero, pow_zero] at h

end Ladder

/-! ### The ladder model -/

section LadderModel

variable (n : ℕ) {δ : ℝ} (s : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hs : 0 ≤ s)

/-- DRT's construction for Theorem 3 (0-indexed, ratio `δ`, cost shift `s`): `n` actions and `n`
outcomes, action `i` leads to outcome `i` surely, `R_i = δ⁻¹ ^ i`, and
`c_i = δ⁻¹ ^ i − (i + 1) + δ i + s`. -/
noncomputable def ladderModel : Model (Fin n) (Fin n) :=
  pointMassModel (fun i => δ⁻¹ ^ (i : ℕ)) (fun i => ladderCost δ s i)
    (fun i => ladderCost_nonneg hδ.1 hδ.2 hs i)

theorem reward_ladderModel (i : Fin n) : (ladderModel n s hδ hs).reward i = δ⁻¹ ^ (i : ℕ) :=
  rfl

theorem cost_ladderModel (i : Fin n) : (ladderModel n s hδ hs).cost i = ladderCost δ s i :=
  rfl

theorem expReward_ladderModel (i : Fin n) :
    expReward (ladderModel n s hδ hs) i = δ⁻¹ ^ (i : ℕ) :=
  expReward_pointMassModel _ _ _ i

theorem welfare_ladderModel (i : Fin n) :
    welfare (ladderModel n s hδ hs) i = 1 + (i : ℕ) * (1 - δ) - s := by
  rw [welfare, expReward_ladderModel, cost_ladderModel, ladder_welfare]

theorem strictMono_reward_ladderModel : StrictMono (ladderModel n s hδ hs).reward :=
  fun _ _ hij => pow_lt_pow_right₀ ((one_lt_inv₀ hδ.1).mpr hδ.2) hij

theorem strictMono_expReward_ladderModel : StrictMono (expReward (ladderModel n s hδ hs)) := by
  intro i j hij
  rw [expReward_ladderModel, expReward_ladderModel]
  exact strictMono_reward_ladderModel n s hδ hs hij

theorem strictMono_cost_ladderModel : StrictMono (ladderModel n s hδ hs).cost :=
  fun _ _ hij => ladderCost_strictMono hδ.1 hδ.2 s hij

theorem strictMono_welfare_ladderModel :
    StrictMono fun i => expReward (ladderModel n s hδ hs) i - (ladderModel n s hδ hs).cost i := by
  intro i j hij
  have h := welfare_ladderModel n s hδ hs i
  have h' := welfare_ladderModel n s hδ hs j
  rw [welfare] at h h'
  dsimp only
  rw [h, h']
  have hij' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
  have : 0 < 1 - δ := by linarith [hδ.2]
  nlinarith

theorem noDominatedActions_ladderModel :
    NoDominatedActions (expReward (ladderModel n s hδ hs)) (ladderModel n s hδ hs).cost :=
  noDominatedActions_of_strictMono (strictMono_expReward_ladderModel n s hδ hs)
    (strictMono_cost_ladderModel n s hδ hs)

theorem uniqueWelfareMaximizer_ladderModel (hn : 0 < n) :
    UniqueWelfareMaximizer (expReward (ladderModel n s hδ hs)) (ladderModel n s hδ hs).cost :=
  uniqueWelfareMaximizer_of_strictMono hn (strictMono_welfare_ladderModel n s hδ hs)

theorem mlrp_ladderModel : MLRP (ladderModel n s hδ hs) :=
  mlrp_pointMassModel _ _ _ (strictMono_cost_ladderModel n s hδ hs)

theorem everyOutcomeReachable_ladderModel : EveryOutcomeReachable (ladderModel n s hδ hs) :=
  everyOutcomeReachable_pointMassModel _ _ _

theorem reward_nonneg_ladderModel (j : Fin n) : 0 ≤ (ladderModel n s hδ hs).reward j :=
  pow_nonneg (inv_nonneg.mpr hδ.1.le) _

/-- Without a cost shift, the ladder model is an MLRP setting. -/
theorem isMLRPSetting_ladderModel (hn : 0 < n) : IsMLRPSetting (ladderModel n 0 hδ le_rfl) := by
  refine ⟨⟨⟨reward_nonneg_ladderModel n 0 hδ le_rfl,
    noDominatedActions_ladderModel n 0 hδ le_rfl,
    uniqueWelfareMaximizer_ladderModel n 0 hδ le_rfl hn, ⟨⟨0, hn⟩, ladderCost_zero 0⟩⟩,
    (strictMono_reward_ladderModel n 0 hδ le_rfl).monotone,
    everyOutcomeReachable_ladderModel n 0 hδ le_rfl⟩,
    strictMono_reward_ladderModel n 0 hδ le_rfl, mlrp_ladderModel n 0 hδ le_rfl⟩

/-- **Lemma 8 (as used by DRT)**: every linear contract earns at most `1` in the ladder model,
for every cost shift. Only IC against the predecessor of the implemented action is needed. -/
theorem ALG_ladderModel_le_one : ALG (ladderModel n s hδ hs) ≤ 1 := by
  refine ALG_le_of_forall_implements zero_le_one fun α hα i hi => ?_
  rw [expReward_ladderModel]
  obtain ⟨i, hi'⟩ := i
  cases i with
  | zero =>
    simp only [pow_zero, mul_one]
    linarith
  | succ m =>
    have hbr := (implements_linearWage_iff.mp hi).1.1 ⟨m, by omega⟩
    rw [expReward_ladderModel, expReward_ladderModel, cost_ladderModel, cost_ladderModel] at hbr
    exact ladder_share_bound hδ.1 hδ.2 hbr

/-- The share `α_i = 1 − δ ^ i` implements action `i` whenever `s ≤ i (1 − δ)` (so that the agent
participates): the agent is indifferent between `i − 1` and `i`, the tie goes to `i`, and every
action above `i` is strictly worse. -/
theorem implements_ladderModel (i : Fin n) (hsi : s ≤ (i : ℕ) * (1 - δ)) :
    Implements (ladderModel n s hδ hs) (linearWage (ladderModel n s hδ hs) (1 - δ ^ (i : ℕ))) i := by
  have hpow : 0 ≤ δ ^ (i : ℕ) := pow_nonneg hδ.1.le _
  refine implements_linearWage_of (by linarith)
    (strictMono_expReward_ladderModel n s hδ hs).monotone (fun m => ?_) (fun m hm => ?_) ?_
  · simp only [expReward_ladderModel, cost_ladderModel]
    rcases le_or_gt (m : ℕ) i with h | h
    · exact ladder_util_le hδ.1 hδ.2 s h
    · linarith [ladder_util_add_gap_le hδ.1 hδ.2 s h, ladder_gap_pos hδ.1 hδ.2]
  · simp only [expReward_ladderModel, cost_ladderModel]
    linarith [ladder_util_add_gap_le hδ.1 hδ.2 s (show (i : ℕ) < m from hm),
      ladder_gap_pos hδ.1 hδ.2]
  · simp only [expReward_ladderModel, cost_ladderModel]
    rw [ladder_util_self hδ.1.ne']
    linarith

theorem payoff_ladderModel (i : Fin n) (hsi : s ≤ (i : ℕ) * (1 - δ)) :
    payoff (ladderModel n s hδ hs) (linearWage (ladderModel n s hδ hs) (1 - δ ^ (i : ℕ))) = 1 := by
  rw [payoff_linearWage_of_implements (implements_ladderModel n s hδ hs i hsi),
    expReward_ladderModel, ladder_profit_self hδ.1.ne']

/-- `ALG = 1` in the ladder model as soon as some share `1 − δ ^ i` is accepted. -/
theorem ALG_ladderModel_eq_one (i : Fin n) (hsi : s ≤ (i : ℕ) * (1 - δ)) :
    ALG (ladderModel n s hδ hs) = 1 := by
  refine le_antisymm (ALG_ladderModel_le_one n s hδ hs) ?_
  rw [← payoff_ladderModel n s hδ hs i hsi]
  exact payoff_le_ALG (by linarith [pow_le_one₀ (n := (i : ℕ)) hδ.1.le hδ.2.le])

/-- Paying `c_i` on outcome `i` for the top action `i` implements it and extracts its full welfare
`1 + i (1 − δ) − s`. -/
theorem implements_top_ladderModel {i : Fin n} (htop : ∀ j, j ≤ i) :
    Implements (ladderModel n s hδ hs) (Pi.single i (ladderCost δ s i)) i ∧
      payoff (ladderModel n s hδ hs) (Pi.single i (ladderCost δ s i)) =
        1 + (i : ℕ) * (1 - δ) - s := by
  have hmax : ∀ j : Fin n, δ⁻¹ ^ (j : ℕ) - ladderCost δ s j ≤ δ⁻¹ ^ (i : ℕ) - ladderCost δ s i :=
    fun j => by
      rw [ladder_welfare, ladder_welfare]
      have hj : ((j : ℕ) : ℝ) ≤ (i : ℕ) := by exact_mod_cast Fin.le_iff_val_le_val.mp (htop j)
      nlinarith [hδ.2]
  obtain ⟨h1, h2⟩ := implements_single_pointMassModel (fun i : Fin n => δ⁻¹ ^ (i : ℕ))
    (fun i => ladderCost δ s i) (fun i => ladderCost_nonneg hδ.1 hδ.2 hs i) hmax
  exact ⟨h1, h2.trans (ladder_welfare s i)⟩

/-- Without a cost shift, `OPT = MON = n − δ (n − 1)` in the ladder model: the full welfare of the
top action, extracted by the monotone contract `(0, …, 0, c_{n−1})`. -/
theorem OPT_ladderModel (k : ℕ) :
    OPT (ladderModel (k + 1) 0 hδ le_rfl) = 1 + k * (1 - δ) ∧
      MON (ladderModel (k + 1) 0 hδ le_rfl) = OPT (ladderModel (k + 1) 0 hδ le_rfl) := by
  set M := ladderModel (k + 1) 0 hδ le_rfl
  have htop : ∀ j : Fin (k + 1), j ≤ Fin.last k := Fin.le_last
  obtain ⟨-, hpay⟩ := implements_top_ladderModel (k + 1) 0 hδ le_rfl htop
  rw [Fin.val_last, sub_zero] at hpay
  obtain ⟨hLL, hmono⟩ := single_top_limitedLiability_monotone htop
    (ladderCost_nonneg hδ.1 hδ.2 le_rfl (Fin.last k : ℕ))
  have hOPT : OPT M ≤ 1 + k * (1 - δ) := by
    refine OPT_le_of_welfare_le ⟨0, ladderCost_zero 0⟩ fun j => ?_
    rw [welfare_ladderModel, sub_zero]
    have hj : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    nlinarith [hδ.2]
  have hMON : 1 + k * (1 - δ) ≤ MON M := hpay ▸ payoff_le_MON hLL hmono
  have hMO := MON_le_OPT M
  exact ⟨le_antisymm hOPT (hMON.trans hMO), le_antisymm hMO (hOPT.trans hMON)⟩

end LadderModel

end Theorem3

open Theorem3

section

variable {A O : Type*}

/-- **DRT Theorem 3.** For every `n` and `ε > 0` there is a setting with `n` actions and `n`
outcomes (sorted by increasing reward, each reachable), satisfying MLRP, where linear contracts
lose a factor of at least `n − ε`. Moreover, as DRT remark after the theorem, the optimal
contract in this setting is monotone (`MON = OPT`). -/
theorem theorem3 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M ∧ MON M = OPT M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  set δ : ℝ := min (1 / 2) (ε / (2 * (k + 1))) with hδdef
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδε : δ * (k + 1) ≤ ε / 2 := by
    have := min_le_right (1 / 2 : ℝ) (ε / (2 * (k + 1)))
    rw [← hδdef] at this
    calc δ * (k + 1) ≤ ε / (2 * (k + 1)) * (k + 1) := by gcongr
      _ = ε / 2 := by field_simp
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0, hδ1⟩
  have hALG := ALG_ladderModel_eq_one (k + 1) 0 hδ le_rfl ⟨0, by omega⟩ (by simp)
  obtain ⟨hOPT, hMON⟩ := OPT_ladderModel hδ k
  refine ⟨ladderModel (k + 1) 0 hδ le_rfl, isMLRPSetting_ladderModel (k + 1) hδ (by omega),
    by rw [hALG]; exact one_pos, ?_, hMON⟩
  rw [hALG, hOPT, mul_one]
  push_cast
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith

end

end LinearContractTheory
