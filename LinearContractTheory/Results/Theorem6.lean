/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Theorem 6: monotone contracts lose a factor n − 1 (§6, App. G)

Blueprint: `blueprint/Theorem6.md`.
The statement is identical to `theorem6` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

/-! ## The construction

DRT's proof (App. G) with explicit parameters, in namespace `LinearContractTheory.Theorem6`.

* `n = m + 3` (`model m P`): 0-indexed, with `q = ϵ⁻¹ ≥ 2`, `X = q^(m+1)` and rewards
  `x = (0, X, X + 1/2, X + 1)` (DRT's `γ` is fixed to `1/2`). Actions `k ≤ m` have law
  `(1 - q^k/X, q^k/X, 0, 0)` and cost `q^k - 1 - k (1 - q⁻¹)`; action `m + 1` has law
  `(0, 1 - δ, δ, 0)` and the same cost formula; action `m + 2` has law `(0, 0, 0, 1)` and cost `X`.
  Monotone contracts earn at most `1 + 2 (m + 3) δ` (`MON_le`), while paying `c_{m+1}/δ` on
  outcome `2` earns `1 + (m + 1)(1 - q⁻¹) + δ/2` (`OPT_ge`). `ladder_case` picks
  `q = max 2 (2n/ε)` and `δ = min (1/2) (ε/(4n²))`.
* `n = 1, 2` (`model1`, `model2`): DRT's construction degenerates; any MLRP setting with
  `MON > 0` works because `MON ≤ OPT` and `n - 1 - ε < 1` (`small_case`).
-/

namespace LinearContractTheory.Theorem6

/-- A probability vector on `Fin 4`, as a `StdSimplex`. -/
noncomputable def mk4 (p : Fin 4 → ℝ) (h0 : ∀ o, 0 ≤ p o) (h1 : p 0 + p 1 + p 2 + p 3 = 1) :
    StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg o := by simpa using h0 o
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa [Fin.sum_univ_four] using h1

@[simp] theorem mk4_weights (p : Fin 4 → ℝ) (h0 : ∀ o, 0 ≤ p o)
    (h1 : p 0 + p 1 + p 2 + p 3 = 1) (o : Fin 4) : (mk4 p h0 h1).weights o = p o := by
  simp [mk4]

theorem expectedUtility_mk4 (u p : Fin 4 → ℝ) (h0 : ∀ o, 0 ≤ p o)
    (h1 : p 0 + p 1 + p 2 + p 3 = 1) :
    expectedUtility u (mk4 p h0 h1) = p 0 * u 0 + p 1 * u 1 + p 2 * u 2 + p 3 * u 3 := by
  simp [expectedUtility, Fin.sum_univ_four]

/-! ### General facts about `MON` -/

section General

variable {A O : Type*} [Fintype A] [Fintype O] [Preorder O]

/-- `MON ≤ OPT`: monotone limited-liability contracts are limited-liability contracts. -/
theorem MON_le_OPT (M : Model A O) : MON M ≤ OPT M :=
  isLUB_MON.2 fun _ ⟨t, ht, h⟩ => h ▸ isLUB_OPT.1 ⟨t, ht.1, rfl⟩

/-- Under A3, if every expected reward is at least `b`, then `MON ≥ b`: the zero contract is
monotone and leaves the principal the expected reward of the action it implements. -/
theorem le_MON_of_forall_le {M : Model A O} (hz : HasZeroCostAction M.cost) {b : ℝ}
    (hb : ∀ a, b ≤ expReward M a) : b ≤ MON M := by
  have hLL : Model.LimitedLiability (fun _ : O => (0 : ℝ)) := fun _ => le_rfl
  obtain ⟨a, ha⟩ := exists_implements hz hLL
  have h1 : payoff M (fun _ => 0) ≤ MON M :=
    isLUB_MON.1 ⟨_, ⟨hLL, fun _ _ _ => le_rfl⟩, rfl⟩
  rw [payoff_eq ha, Model.profit, M.payment_const] at h1
  have := hb a
  rw [expReward] at this
  linarith

end General

/-! ### The construction for `n = m + 3` -/

/-- Parameters of the construction for `n ≥ 3`: `q = ϵ⁻¹ ≥ 2` and `δ ∈ (0, 1/2]`. -/
structure Params where
  q : ℝ
  δ : ℝ
  two_le_q : 2 ≤ q
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 2

namespace Params

variable (P : Params)

theorem q_pos : 0 < P.q := by linarith [P.two_le_q]

theorem one_le_q : 1 ≤ P.q := by linarith [P.two_le_q]

theorem one_lt_q : 1 < P.q := by linarith [P.two_le_q]

theorem inv_q_pos : 0 < P.q⁻¹ := inv_pos.2 P.q_pos

theorem inv_q_le : P.q⁻¹ ≤ 1 / 2 := by
  rw [inv_le_comm₀ P.q_pos (by norm_num)]
  linarith [P.two_le_q]

theorem q_mul_inv : P.q * P.q⁻¹ = 1 := mul_inv_cancel₀ P.q_pos.ne'

end Params

variable (m : ℕ) (P : Params)

/-- `X = q^(m+1)` (DRT's `ϵ^{-(n-2)}`). -/
noncomputable def bigX : ℝ := P.q ^ (m + 1)

/-- The probability `q^k / X` of outcome `1` under the ladder action `k ≤ m`. -/
noncomputable def prob (k : ℕ) : ℝ := P.q ^ k / bigX m P

/-- The law of action `k`. -/
noncomputable def lawVec (k : ℕ) : Fin 4 → ℝ :=
  if k ≤ m then ![1 - prob m P k, prob m P k, 0, 0]
  else if k = m + 1 then ![0, 1 - P.δ, P.δ, 0]
  else ![0, 0, 0, 1]

/-- The cost of action `k`. -/
noncomputable def costFn (k : ℕ) : ℝ :=
  if k ≤ m + 1 then P.q ^ k - 1 - k * (1 - P.q⁻¹) else bigX m P

/-- The expected reward of action `k`. -/
noncomputable def rewFn (k : ℕ) : ℝ :=
  if k ≤ m then P.q ^ k else if k = m + 1 then bigX m P + P.δ / 2 else bigX m P + 1

theorem bigX_pos : 0 < bigX m P := pow_pos P.q_pos _

theorem q_le_bigX : P.q ≤ bigX m P := le_self_pow₀ P.one_le_q (by omega)

theorem pow_m_eq : P.q ^ m = P.q⁻¹ * bigX m P := by
  rw [bigX, pow_succ, mul_comm (P.q ^ m), ← mul_assoc, inv_mul_cancel₀ P.q_pos.ne', one_mul]

theorem prob_nonneg (k : ℕ) : 0 ≤ prob m P k :=
  div_nonneg (pow_pos P.q_pos _).le (bigX_pos m P).le

theorem prob_pos (k : ℕ) : 0 < prob m P k := div_pos (pow_pos P.q_pos _) (bigX_pos m P)

theorem prob_mono {k k' : ℕ} (h : k ≤ k') : prob m P k ≤ prob m P k' :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ P.one_le_q h) (bigX_pos m P).le

theorem prob_le_one {k : ℕ} (h : k ≤ m + 1) : prob m P k ≤ 1 := by
  rw [prob, div_le_one (bigX_pos m P)]
  exact pow_le_pow_right₀ P.one_le_q h

theorem prob_mul_bigX (k : ℕ) : prob m P k * bigX m P = P.q ^ k :=
  div_mul_cancel₀ _ (bigX_pos m P).ne'

theorem prob_succ (k : ℕ) : prob m P (k + 1) = P.q * prob m P k := by
  rw [prob, prob, pow_succ]
  ring

theorem prob_m : prob m P m = P.q⁻¹ := by
  rw [prob, pow_m_eq, mul_div_assoc, div_self (bigX_pos m P).ne', mul_one]

theorem prob_zero_lt_one : prob m P 0 < 1 := by
  rw [prob, pow_zero, div_lt_one (bigX_pos m P)]
  linarith [q_le_bigX m P, P.one_lt_q]

theorem lawVec_nonneg (k : ℕ) (o : Fin 4) : 0 ≤ lawVec m P k o := by
  unfold lawVec
  split_ifs with h1 h2
  · have := prob_le_one m P (k := k) (by omega)
    have := prob_nonneg m P k
    fin_cases o <;> simp <;> linarith
  · have := P.δ_pos
    have := P.δ_le
    fin_cases o <;> simp <;> linarith
  · fin_cases o <;> simp

theorem lawVec_sum (k : ℕ) :
    lawVec m P k 0 + lawVec m P k 1 + lawVec m P k 2 + lawVec m P k 3 = 1 := by
  unfold lawVec
  split_ifs <;> simp

theorem costFn_nonneg (k : ℕ) : 0 ≤ costFn m P k := by
  unfold costFn
  split_ifs with h
  · have hb := one_add_mul_le_pow (a := P.q - 1) (by linarith [P.two_le_q]) k
    rw [add_sub_cancel] at hb
    have h1 : 1 - P.q⁻¹ ≤ P.q - 1 := by linarith [P.inv_q_pos, P.two_le_q]
    have h2 : (k : ℝ) * (1 - P.q⁻¹) ≤ k * (P.q - 1) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
    linarith
  · exact (bigX_pos m P).le

/-- DRT's setting for `n = m + 3` actions (App. G), 0-indexed: actions `k ≤ m` are the ladder
`(1 - p_k, p_k, 0, 0)`, action `m + 1` is `(0, 1 - δ, δ, 0)` and action `m + 2` is
`(0, 0, 0, 1)`. -/
noncomputable def model : Model (Fin (m + 3)) (Fin 4) where
  law k := mk4 (lawVec m P k) (lawVec_nonneg m P k) (lawVec_sum m P k)
  cost k := costFn m P k
  cost_nonneg k := costFn_nonneg m P k
  reward := ![0, bigX m P, bigX m P + 1 / 2, bigX m P + 1]

theorem law_weights (a : Fin (m + 3)) (o : Fin 4) :
    ((model m P).law a).weights o = lawVec m P a o :=
  mk4_weights (lawVec m P a) (lawVec_nonneg m P a) (lawVec_sum m P a) o

theorem cost_eq (a : Fin (m + 3)) : (model m P).cost a = costFn m P a := rfl

theorem reward_eq : (model m P).reward = ![0, bigX m P, bigX m P + 1 / 2, bigX m P + 1] := rfl

theorem payment_eq (w : Fin 4 → ℝ) (a : Fin (m + 3)) :
    (model m P).payment w a = lawVec m P a 0 * w 0 + lawVec m P a 1 * w 1 +
      lawVec m P a 2 * w 2 + lawVec m P a 3 * w 3 :=
  expectedUtility_mk4 w (lawVec m P a) (lawVec_nonneg m P a) (lawVec_sum m P a)

theorem payment_ladder (w : Fin 4 → ℝ) {a : Fin (m + 3)} (ha : (a : ℕ) ≤ m) :
    (model m P).payment w a = (1 - prob m P a) * w 0 + prob m P a * w 1 := by
  rw [payment_eq, lawVec, ite_eq_left ha]
  simp

theorem payment_mid (w : Fin 4 → ℝ) {a : Fin (m + 3)} (ha : (a : ℕ) = m + 1) :
    (model m P).payment w a = (1 - P.δ) * w 1 + P.δ * w 2 := by
  rw [payment_eq, lawVec, ite_eq_right (by omega), ite_eq_left ha]
  simp

theorem payment_top (w : Fin 4 → ℝ) {a : Fin (m + 3)} (ha : m + 1 < (a : ℕ)) :
    (model m P).payment w a = w 3 := by
  rw [payment_eq, lawVec, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem expReward_eq (a : Fin (m + 3)) : expReward (model m P) a = rewFn m P a := by
  rw [expReward]
  obtain h | h | h : (a : ℕ) ≤ m ∨ (a : ℕ) = m + 1 ∨ m + 1 < (a : ℕ) := by omega
  · rw [payment_ladder m P _ h, rewFn, ite_eq_left h, reward_eq]
    simp [prob_mul_bigX]
  · rw [payment_mid m P _ h, rewFn, ite_eq_right (by omega), ite_eq_left h, reward_eq]
    simp
    ring
  · rw [payment_top m P _ h, rewFn, ite_eq_right (by omega), ite_eq_right (by omega), reward_eq]
    simp

theorem costFn_lt_succ {k : ℕ} (hk : k < m + 2) : costFn m P k < costFn m P (k + 1) := by
  unfold costFn
  by_cases h : k + 1 ≤ m + 1
  · rw [ite_eq_left (by omega), ite_eq_left h, pow_succ]
    push_cast
    have h1 : 1 ≤ P.q ^ k := one_le_pow₀ P.one_le_q
    nlinarith [P.inv_q_pos, P.two_le_q]
  · have hk' : k = m + 1 := by omega
    subst hk'
    rw [ite_eq_left le_rfl, ite_eq_right (by omega), bigX]
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) * (1 - P.q⁻¹) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [P.inv_q_le])
    linarith

theorem rewFn_lt_succ {k : ℕ} (hk : k < m + 2) : rewFn m P k < rewFn m P (k + 1) := by
  unfold rewFn
  by_cases h : k + 1 ≤ m
  · rw [ite_eq_left (by omega), ite_eq_left h]
    exact pow_lt_pow_right₀ P.one_lt_q (by omega)
  · by_cases h' : k = m
    · subst h'
      rw [ite_eq_left le_rfl, ite_eq_right h, ite_eq_left rfl, bigX]
      have := pow_lt_pow_right₀ P.one_lt_q (Nat.lt_add_one k)
      linarith [P.δ_pos]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      linarith [P.δ_le]

theorem cost_strictMono : StrictMono (model m P).cost := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  simp only [cost_eq, Fin.val_castSucc, Fin.val_succ]
  exact costFn_lt_succ m P i.isLt

theorem expReward_strictMono : StrictMono (expReward (model m P)) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  simp only [expReward_eq, Fin.val_castSucc, Fin.val_succ]
  exact rewFn_lt_succ m P i.isLt

theorem costFn_of_le {k : ℕ} (hk : k ≤ m + 1) :
    costFn m P k = P.q ^ k - 1 - k * (1 - P.q⁻¹) := by
  rw [costFn, ite_eq_left hk]

theorem costFn_of_gt {k : ℕ} (hk : m + 1 < k) : costFn m P k = bigX m P := by
  rw [costFn, ite_eq_right (by omega)]

theorem costFn_mid : costFn m P (m + 1) = bigX m P - 1 - (m + 1) * (1 - P.q⁻¹) := by
  rw [costFn_of_le m P le_rfl, bigX]
  push_cast
  ring

theorem rewFn_of_le {k : ℕ} (hk : k ≤ m) : rewFn m P k = P.q ^ k := by
  rw [rewFn, ite_eq_left hk]

theorem rewFn_mid : rewFn m P (m + 1) = bigX m P + P.δ / 2 := by
  rw [rewFn, ite_eq_right (by omega), ite_eq_left rfl]

theorem rewFn_of_gt {k : ℕ} (hk : m + 1 < k) : rewFn m P k = bigX m P + 1 := by
  rw [rewFn, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem hasZeroCost : HasZeroCostAction (model m P).cost :=
  ⟨0, by rw [cost_eq, Fin.val_zero, costFn_of_le m P (by omega)]; simp⟩

theorem welfare_ladder {a : Fin (m + 3)} (ha : (a : ℕ) ≤ m) :
    welfare (model m P) a = 1 + (a : ℕ) * (1 - P.q⁻¹) := by
  rw [welfare, expReward_eq, cost_eq, rewFn_of_le m P ha, costFn_of_le m P (by omega)]
  ring

theorem welfare_mid {a : Fin (m + 3)} (ha : (a : ℕ) = m + 1) :
    welfare (model m P) a = 1 + (m + 1) * (1 - P.q⁻¹) + P.δ / 2 := by
  rw [welfare, expReward_eq, cost_eq, ha, rewFn_mid, costFn_of_le m P le_rfl, bigX]
  push_cast
  ring

theorem welfare_top {a : Fin (m + 3)} (ha : m + 1 < (a : ℕ)) :
    welfare (model m P) a = 1 := by
  rw [welfare, expReward_eq, cost_eq, rewFn_of_gt m P ha, costFn_of_gt m P ha]
  ring

/-- The middle action `m + 1` (DRT's `a_{n-1}`). -/
def mid : Fin (m + 3) := ⟨m + 1, by omega⟩

theorem welfare_lt_mid {a : Fin (m + 3)} (ha : (a : ℕ) ≠ m + 1) :
    welfare (model m P) a < welfare (model m P) (mid m) := by
  rw [welfare_mid m P (a := mid m) rfl]
  have h1 : 0 < 1 - P.q⁻¹ := by linarith [P.inv_q_le]
  have h2 := P.δ_pos
  obtain h | h : (a : ℕ) ≤ m ∨ m + 1 < (a : ℕ) := by omega
  · rw [welfare_ladder m P h]
    have h3 : ((a : ℕ) : ℝ) ≤ m := by exact_mod_cast h
    nlinarith
  · rw [welfare_top m P h]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem uniqueWelfareMaximizer :
    UniqueWelfareMaximizer (expReward (model m P)) (model m P).cost := by
  refine ⟨mid m, fun a' => ?_, fun y hy => ?_⟩
  · change welfare (model m P) a' ≤ welfare (model m P) (mid m)
    by_cases h : (a' : ℕ) = m + 1
    · rw [show a' = mid m from Fin.ext h]
    · exact (welfare_lt_mid m P h).le
  · by_contra hne
    have h : (y : ℕ) ≠ m + 1 := fun h => hne (Fin.ext h)
    exact absurd (hy (mid m)) (not_le.2 (welfare_lt_mid m P h))

theorem reward_strictMono : StrictMono (model m P).reward := by
  rw [Fin.strictMono_iff_lt_succ, reward_eq]
  have := bigX_pos m P
  intro i
  fin_cases i <;> simp <;> linarith

theorem everyOutcomeReachable : EveryOutcomeReachable (model m P) := by
  intro j
  fin_cases j
  · refine ⟨0, ?_⟩
    rw [law_weights, Fin.val_zero, lawVec, ite_eq_left (Nat.zero_le m)]
    simpa using prob_zero_lt_one m P
  · refine ⟨0, ?_⟩
    rw [law_weights, Fin.val_zero, lawVec, ite_eq_left (Nat.zero_le m)]
    simpa using prob_pos m P 0
  · refine ⟨mid m, ?_⟩
    rw [law_weights]
    change 0 < lawVec m P (m + 1) 2
    rw [lawVec, ite_eq_right (by omega), ite_eq_left rfl]
    simpa using P.δ_pos
  · refine ⟨⟨m + 2, by omega⟩, ?_⟩
    rw [law_weights]
    change 0 < lawVec m P (m + 2) 3
    rw [lawVec, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

theorem mlrp : MLRP (model m P) := by
  intro a a' hc j j' hjj'
  have haa' : (a : ℕ) < (a' : ℕ) := (cost_strictMono m P).lt_iff_lt.1 hc
  rw [law_weights, law_weights, law_weights, law_weights]
  have hg := lawVec_nonneg m P a
  obtain h | h | h : (a' : ℕ) ≤ m ∨ (a' : ℕ) = m + 1 ∨ m + 1 < (a' : ℕ) := by omega
  · -- both ladder actions
    have hp := prob_mono m P haa'.le
    have hp0 := prob_nonneg m P a
    have hp1 := prob_le_one m P (k := a') (by omega)
    rw [lawVec, ite_eq_left h, lawVec, ite_eq_left (by omega)]
    fin_cases j <;> fin_cases j' <;> simp at hjj' ⊢
    nlinarith
  · -- `a'` is the middle action, `a` a ladder action
    have hp0 := prob_nonneg m P a
    have hp1 := prob_le_one m P (k := a) (by omega)
    have hδ := P.δ_pos
    have hδ' := P.δ_le
    rw [lawVec, ite_eq_right (by omega), ite_eq_left h, lawVec, ite_eq_left (by omega)]
    fin_cases j <;> fin_cases j' <;> simp at hjj' ⊢ <;> nlinarith
  · -- `a'` is the top action
    rw [lawVec, ite_eq_right (by omega), ite_eq_right (by omega)]
    fin_cases j <;> fin_cases j' <;> simp at hjj' ⊢ <;> exact hg _

theorem isMLRPSetting : IsMLRPSetting (model m P) := by
  have hR := reward_strictMono m P
  refine ⟨⟨⟨fun j => ?_, ⟨(expReward_strictMono m P).injective, fun a a' h => ?_⟩,
    uniqueWelfareMaximizer m P, hasZeroCost m P⟩, hR.monotone, everyOutcomeReachable m P⟩,
    hR, mlrp m P⟩
  · rw [reward_eq]
    have := bigX_pos m P
    fin_cases j <;> simp <;> linarith
  · exact cost_strictMono m P ((expReward_strictMono m P).lt_iff_lt.1 h)

/-! ### Monotone contracts earn at most `1 + 2 (m + 3) δ` -/

/-- A ladder action `j + 1 ≤ m` earns the principal at most `1`: IC against action `j` forces
the expected payment up to `q^(j+1) - 1`. -/
theorem profit_ladder_succ_le {t : Fin 4 → ℝ} (hLL : Model.LimitedLiability t)
    {a : Fin (m + 3)} (ha : Implements (model m P) t a) {j : ℕ} (hj : (a : ℕ) = j + 1)
    (hjm : j + 1 ≤ m) : (model m P).profit t a ≤ 1 := by
  have hb : ((⟨j, by omega⟩ : Fin (m + 3)) : ℕ) ≤ m :=
    show j ≤ m by omega
  have hIC := ha.1.1 ⟨j, by omega⟩
  simp only [Model.agentUtility] at hIC
  rw [payment_ladder m P t hb, payment_ladder m P t (by omega), cost_eq, cost_eq, Fin.val_mk, hj,
    costFn_of_le m P (k := j) (by omega), costFn_of_le m P (k := j + 1) (by omega),
    prob_succ] at hIC
  have hR : (model m P).payment (model m P).reward a = P.q ^ (j + 1) := by
    rw [← expReward, expReward_eq, hj, rewFn_of_le m P hjm]
  rw [Model.profit, hR, payment_ladder m P t (by omega), hj, prob_succ, pow_succ]
  rw [pow_succ] at hIC
  push_cast at hIC
  set p := prob m P j
  have hr := P.q_mul_inv
  have hq1 : 0 < P.q - 1 := by linarith [P.two_le_q]
  have key : 0 ≤ (P.q - 1) * (p * (t 1 - t 0) - P.q ^ j + P.q⁻¹) := by
    linear_combination hIC - hr
  have key2 := (mul_nonneg_iff_of_pos_left hq1).1 key
  have := hLL 0
  nlinarith [mul_nonneg P.q_pos.le key2]

/-- The middle action earns the principal at most `1 + 2 (m + 3) δ` under a monotone contract:
IC against the top action and monotonicity bound `t₂ - t₁`, and IC against action `m` then
forces the expected payment up to about `X - 1`. -/
theorem profit_mid_le {t : Fin 4 → ℝ} (hLL : Model.LimitedLiability t) (hmono : Monotone t)
    {a : Fin (m + 3)} (ha : Implements (model m P) t a) (h : (a : ℕ) = m + 1) :
    (model m P).profit t a ≤ 1 + 2 * (m + 3) * P.δ := by
  have hbm : ((⟨m, by omega⟩ : Fin (m + 3)) : ℕ) ≤ m := le_refl m
  have hbt : m + 1 < ((⟨m + 2, by omega⟩ : Fin (m + 3)) : ℕ) := show m + 1 < m + 2 by omega
  have hIC1 := ha.1.1 ⟨m + 2, by omega⟩
  have hIC2 := ha.1.1 ⟨m, by omega⟩
  simp only [Model.agentUtility] at hIC1 hIC2
  rw [payment_top m P t hbt, payment_mid m P t h, cost_eq, cost_eq, h,
    costFn_of_gt m P (k := m + 2) (by omega), costFn_mid] at hIC1
  rw [payment_ladder m P t hbm, payment_mid m P t h, cost_eq, cost_eq, h, Fin.val_mk,
    costFn_of_le m P (k := m) (by omega), costFn_mid, prob_m, pow_m_eq] at hIC2
  have hR : (model m P).payment (model m P).reward a = bigX m P + P.δ / 2 := by
    rw [← expReward, expReward_eq, h, rewFn_mid]
  rw [Model.profit, hR, payment_mid m P t h]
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
  -- `s = t₂ - t₁` is at most `2 (m + 2)`.
  set s := t 2 - t 1 with hs
  have hs0 : 0 ≤ s := by linarith
  have hs1 : (1 - δ) * s ≤ 1 + (m + 1) * (1 - r) := by linarith
  have hs2 : s ≤ 2 * (m + 2) := by nlinarith
  -- IC against action `m`.
  have hT : (1 - r) * (bigX m P - 1) - r * (δ * s) ≤ (1 - r) * ((1 - δ) * t 1 + δ * t 2) := by
    nlinarith
  have hrds : r * (δ * s) ≤ δ * (m + 2) := by
    have e1 : r * (δ * s) ≤ 1 / 2 * (δ * s) :=
      mul_le_mul_of_nonneg_right hr1 (mul_nonneg hδ0.le hs0)
    have e2 : δ * s ≤ δ * (2 * (m + 2)) := mul_le_mul_of_nonneg_left hs2 hδ0.le
    linarith
  have hD : bigX m P - 1 - 2 * δ * (m + 2) ≤ (1 - δ) * t 1 + δ * t 2 := by
    by_contra hD
    replace hD := not_le.1 hD
    have hneg : (1 - δ) * t 1 + δ * t 2 - (bigX m P - 1) ≤ 0 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) (neg_nonneg.2 hneg)]
  nlinarith

/-- Every monotone limited-liability contract pays the principal at most `1 + 2 (m + 3) δ`. -/
theorem payoff_le_of_monotone {t : Fin 4 → ℝ} (hLL : Model.LimitedLiability t)
    (hmono : Monotone t) : payoff (model m P) t ≤ 1 + 2 * (m + 3) * P.δ := by
  obtain ⟨a, ha⟩ := exists_implements (hasZeroCost m P) hLL
  rw [payoff_eq ha]
  have hη : 0 ≤ 2 * ((m : ℝ) + 3) * P.δ := by have := P.δ_pos; positivity
  by_cases h0 : (a : ℕ) = 0
  · have := profit_le_welfare ha
    rw [welfare_ladder m P (by omega), h0] at this
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    linarith
  by_cases h1 : (a : ℕ) ≤ m
  · obtain ⟨j, hj⟩ : ∃ j, (a : ℕ) = j + 1 := ⟨(a : ℕ) - 1, by omega⟩
    linarith [profit_ladder_succ_le m P hLL ha hj (by omega)]
  by_cases h2 : (a : ℕ) = m + 1
  · exact profit_mid_le m P hLL hmono ha h2
  · have := profit_le_welfare ha
    rw [welfare_top m P (by omega)] at this
    linarith

theorem MON_le : MON (model m P) ≤ 1 + 2 * (m + 3) * P.δ := by
  refine isLUB_MON.2 ?_
  rintro _ ⟨t, ⟨hLL, hmono⟩, rfl⟩
  exact payoff_le_of_monotone m P hLL hmono

/-! ### `MON ≥ 1` and `OPT ≥ 1 + (m + 1) (1 - q⁻¹) + δ / 2` -/

theorem one_le_MON : 1 ≤ MON (model m P) := by
  refine le_MON_of_forall_le (hasZeroCost m P) fun a => ?_
  rw [expReward_eq]
  have hX := q_le_bigX m P
  unfold rewFn
  split_ifs
  · exact one_le_pow₀ P.one_le_q
  · linarith [P.δ_pos, P.two_le_q]
  · linarith [P.two_le_q]

/-- DRT's optimal contract: pay `c_{m+1} / δ` on outcome `2` only. -/
noncomputable def optContract : Fin 4 → ℝ := ![0, 0, costFn m P (m + 1) / P.δ, 0]

theorem optContract_limitedLiability : Model.LimitedLiability (optContract m P) := by
  have := div_nonneg (costFn_nonneg m P (m + 1)) P.δ_pos.le
  intro o
  fin_cases o <;> simp [optContract, this]

theorem payment_optContract_mid :
    (model m P).payment (optContract m P) (mid m) = costFn m P (m + 1) := by
  rw [payment_mid m P _ (a := mid m) rfl]
  simp only [optContract]
  simp
  field_simp [P.δ_pos.ne']

theorem bestResponse_optContract : (model m P).BestResponse (optContract m P) (mid m) := by
  intro b
  simp only [Model.agentUtility]
  rw [payment_optContract_mid, cost_eq]
  change _ ≤ costFn m P (m + 1) - costFn m P (m + 1)
  rw [sub_self]
  have := costFn_nonneg m P b
  obtain h | h | h : (b : ℕ) ≤ m ∨ (b : ℕ) = m + 1 ∨ m + 1 < (b : ℕ) := by omega
  · rw [payment_ladder m P _ h]
    simp [optContract]
    exact this
  · rw [show b = mid m from Fin.ext h, payment_optContract_mid]
    simp [mid]
  · rw [payment_top m P _ h]
    simp [optContract]
    exact this

theorem OPT_ge : 1 + (m + 1) * (1 - P.q⁻¹) + P.δ / 2 ≤ OPT (model m P) := by
  obtain ⟨a, ha⟩ := exists_implements (hasZeroCost m P) (optContract_limitedLiability m P)
  have h1 : payoff (model m P) (optContract m P) ≤ OPT (model m P) :=
    isLUB_OPT.1 ⟨_, optContract_limitedLiability m P, rfl⟩
  have h2 := ha.1.2 (mid m) (bestResponse_optContract m P)
  rw [payoff_eq ha] at h1
  have h3 : (model m P).profit (optContract m P) (mid m) =
      1 + (m + 1) * (1 - P.q⁻¹) + P.δ / 2 := by
    rw [Model.profit, payment_optContract_mid, ← welfare_mid m P (a := mid m) rfl, welfare,
      expReward, cost_eq]
    rfl
  linarith

/-- The construction for `n = m + 3`, with explicit parameters. -/
theorem ladder_case (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin (m + 3)) (Fin 4), IsMLRPSetting M ∧ 0 < MON M ∧
      (((m + 3 : ℕ) : ℝ) - 1 - ε) * MON M ≤ OPT M := by
  set N : ℝ := ((m + 3 : ℕ) : ℝ) with hN
  have hN3 : (3 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN0 : 0 < N := by linarith
  let P : Params :=
    { q := max 2 (2 * N / ε)
      δ := min (1 / 2) (ε / (4 * N ^ 2))
      two_le_q := le_max_left _ _
      δ_pos := lt_min (by norm_num) (by positivity)
      δ_le := min_le_left _ _ }
  have hMON1 := one_le_MON m P
  have hMON2 := MON_le m P
  have hOPT := OPT_ge m P
  refine ⟨model m P, isMLRPSetting m P, lt_of_lt_of_le one_pos hMON1, ?_⟩
  -- the parameters
  have hr0 : 0 < P.q⁻¹ := P.inv_q_pos
  have hr1 : P.q⁻¹ ≤ 1 / 2 := P.inv_q_le
  have hrε : P.q⁻¹ * (2 * N) ≤ ε := by
    have h1 : P.q⁻¹ ≤ (2 * N / ε)⁻¹ :=
      inv_anti₀ (by positivity) (le_max_right (2 : ℝ) (2 * N / ε))
    rw [inv_div] at h1
    exact (le_div_iff₀ (by positivity)).1 h1
  have hδ0 : 0 < P.δ := P.δ_pos
  have hδε : P.δ * (4 * N ^ 2) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 2 : ℝ) (ε / (4 * N ^ 2)))
  have hm : ((m : ℝ) + 1) = N - 2 := by rw [hN]; push_cast; ring
  rw [hm] at hOPT
  -- `OPT ≥ N - 1 - ε / 2`
  have hOPT' : N - 1 - ε / 2 ≤ OPT (model m P) := by
    have : (N - 2) * P.q⁻¹ ≤ N * P.q⁻¹ := by nlinarith
    nlinarith
  by_cases hpos : N - 1 - ε ≤ 0
  · have : (N - 1 - ε) * MON (model m P) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hpos (by linarith)
    have : 0 ≤ OPT (model m P) := by nlinarith
    linarith
  · have h1 : (N - 1 - ε) * MON (model m P) ≤ (N - 1 - ε) * (1 + 2 * (m + 3) * P.δ) :=
      mul_le_mul_of_nonneg_left hMON2 (by linarith)
    have hm3 : ((m : ℝ) + 3) = N := by rw [hN]; push_cast; ring
    rw [hm3] at h1
    have h2 : (N - 1 - ε) * (2 * N * P.δ) ≤ N * (2 * N * P.δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith

/-! ### Witnesses for `n = 1` and `n = 2` -/

/-- The uniform law on `Fin 4`. -/
noncomputable def uniform4 : StdSimplex ℝ (Fin 4) :=
  mk4 ![1 / 4, 1 / 4, 1 / 4, 1 / 4] (by intro o; fin_cases o <;> norm_num) (by norm_num)

/-- The point mass on outcome `3`. -/
noncomputable def top4 : StdSimplex ℝ (Fin 4) :=
  mk4 ![0, 0, 0, 1] (by intro o; fin_cases o <;> norm_num) (by norm_num)

theorem reward4_strictMono : StrictMono (![0, 1, 2, 3] : Fin 4 → ℝ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num

theorem reward4_nonneg (j : Fin 4) : 0 ≤ (![0, 1, 2, 3] : Fin 4 → ℝ) j := by
  fin_cases j <;> norm_num

theorem expectedUtility_uniform4 : expectedUtility ![0, 1, 2, 3] uniform4 = 3 / 2 := by
  rw [uniform4, expectedUtility_mk4]
  norm_num

theorem expectedUtility_top4 : expectedUtility ![0, 1, 2, 3] top4 = 3 := by
  rw [top4, expectedUtility_mk4]
  norm_num

theorem uniform4_pos (j : Fin 4) : 0 < uniform4.weights j := by
  rw [uniform4, mk4_weights]
  fin_cases j <;> norm_num

/-- The witness for `n = 1`: one costless action with the uniform law. -/
noncomputable def model1 : Model (Fin 1) (Fin 4) where
  law _ := uniform4
  cost _ := 0
  cost_nonneg _ := le_rfl
  reward := ![0, 1, 2, 3]

theorem model1_isMLRPSetting : IsMLRPSetting model1 := by
  refine ⟨⟨⟨reward4_nonneg, ⟨fun a b _ => Subsingleton.elim a b, fun a a' h => ?_⟩,
    ⟨0, fun a' => by rw [Subsingleton.elim a' 0], fun y _ => Subsingleton.elim y 0⟩,
    ⟨0, rfl⟩⟩, reward4_strictMono.monotone, fun j => ⟨0, uniform4_pos j⟩⟩,
    reward4_strictMono, fun a a' h => absurd h (lt_irrefl _)⟩
  rw [Subsingleton.elim a a'] at h
  exact absurd h (lt_irrefl _)

theorem model1_MON_pos : 0 < MON model1 := by
  have : (3 / 2 : ℝ) ≤ MON model1 :=
    le_MON_of_forall_le ⟨0, rfl⟩ fun _ => expectedUtility_uniform4.ge
  linarith

/-- The witness for `n = 2`: a costless action with the uniform law and an action of cost `1`
that leads to outcome `3` surely. -/
noncomputable def model2 : Model (Fin 2) (Fin 4) where
  law := ![uniform4, top4]
  cost := ![0, 1]
  cost_nonneg k := by fin_cases k <;> norm_num
  reward := ![0, 1, 2, 3]

theorem model2_expReward (a : Fin 2) : expReward model2 a = ![3 / 2, 3] a := by
  fin_cases a
  · exact expectedUtility_uniform4
  · exact expectedUtility_top4

theorem model2_isMLRPSetting : IsMLRPSetting model2 := by
  have hc : StrictMono model2.cost := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simp [model2]
  have hR : StrictMono (expReward model2) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simp only [model2_expReward]
    norm_num
  refine ⟨⟨⟨reward4_nonneg, ⟨hR.injective, fun a a' h => hc (hR.lt_iff_lt.1 h)⟩,
    ⟨1, fun a' => ?_, fun y hy => ?_⟩, ⟨0, rfl⟩⟩, reward4_strictMono.monotone,
    fun j => ⟨0, uniform4_pos j⟩⟩, reward4_strictMono, fun a a' h j j' hjj' => ?_⟩
  · rw [model2_expReward, model2_expReward]
    fin_cases a' <;> norm_num [model2]
  · have := hy 1
    rw [model2_expReward, model2_expReward] at this
    fin_cases y
    · norm_num [model2] at this
    · rfl
  · have haa' := hc.lt_iff_lt.1 h
    have ha : a = 0 := by omega
    have ha' : a' = 1 := by omega
    subst ha ha'
    simp only [model2, Matrix.cons_val_zero, Matrix.cons_val_one, top4, mk4_weights]
    fin_cases j <;> fin_cases j' <;> simp at hjj' ⊢

theorem model2_MON_pos : 0 < MON model2 := by
  have : (3 / 2 : ℝ) ≤ MON model2 := by
    refine le_MON_of_forall_le ⟨0, rfl⟩ fun a => ?_
    rw [model2_expReward]
    fin_cases a <;> norm_num
  linarith

/-- For `n ≤ 2`, any MLRP setting with `MON > 0` works, since `MON ≤ OPT`. -/
theorem small_case {n : ℕ} (hn : (n : ℝ) ≤ 2) {ε : ℝ} (hε : 0 < ε) (M : Model (Fin n) (Fin 4))
    (hM : IsMLRPSetting M) (hpos : 0 < MON M) :
    ∃ M : Model (Fin n) (Fin 4), IsMLRPSetting M ∧ 0 < MON M ∧ (n - 1 - ε) * MON M ≤ OPT M := by
  refine ⟨M, hM, hpos, ?_⟩
  have h1 : ((n : ℝ) - 1 - ε) * MON M ≤ 1 * MON M :=
    mul_le_mul_of_nonneg_right (by linarith) hpos.le
  linarith [MON_le_OPT M]

end LinearContractTheory.Theorem6

namespace LinearContractTheory

section

variable {A O : Type*}

/-- **DRT Theorem 6.** For every `n` and `ε > 0` there is a setting with `n` actions (and `4`
outcomes, as in DRT's construction), satisfying MLRP, where *monotone* contracts lose a factor of
at least `n − 1 − ε`. (DRT: the loss "approaches `n − 1`".) -/
theorem theorem6 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin 4),
      IsMLRPSetting M ∧
        0 < MON M ∧ (n - 1 - ε) * MON M ≤ OPT M := by
  by_cases h3 : 3 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact Theorem6.ladder_case m ε hε
  · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · exact Theorem6.small_case (by norm_num) hε Theorem6.model1 Theorem6.model1_isMLRPSetting
        Theorem6.model1_MON_pos
    · exact Theorem6.small_case (by norm_num) hε Theorem6.model2 Theorem6.model2_isMLRPSetting
        Theorem6.model2_MON_pos

end

end LinearContractTheory
