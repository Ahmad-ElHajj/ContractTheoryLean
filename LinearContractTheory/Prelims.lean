/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# Shared preliminaries for the proofs of DRT's claims

Basic lemmas about the definitions of `Definition.lean` that several result files use: payments
of linear, affine and point-mass contracts, implementation by linear contracts in terms of
`(R, c)`, invariance of implementation and payoff, bounds on `OPT`, `ALG` and `MON`, and facts
about MLR and first-order dominance. See `blueprint/README.md` for the list.

## Main sections

* Expectations: `expectedUtility_add`, `expectedUtility_duple`, `simplexOfFun`, `twoPoint`
  (the point-mass case is atlas-lean's `expectedUtility_single`).
* Payments: `payment_add`, `payment_smul`, `payment_add_smul`, `payment_affineWage`,
  `payment_single`, `payment_eq_of_law_eq_single`, `expReward_nonneg`.
* Linear contracts: `bestResponse_linearWage_iff`, `implements_linearWage_iff`,
  `implements_linearWage_iff_onUpperEnvelope`, `payoff_linearWage_nonneg`.
* Bounds: `payoff_le_ALG`, `ALG_nonneg`, `ALG_le_OPT`, `MON_le_OPT`, `OPT_le_of_welfare_le`,
  `OPT_le_max_zero_welfare`, `profit_le_payoff`, `implements_of_full_extraction`.
* Invariance: `implements_congr`, `payoff_congr` (and `…_equiv` versions across a bijection of
  actions), `payoff_le_of_payment_shift`.
* Assumptions: `NoDominatedActions.cost_lt_iff`, `NoDominatedActions.cost_injective`,
  `expReward_le_of_cost_eq_zero`, `eq_of_cost_eq_zero`.
* Envelope and `I_N`: `exists_onUpperEnvelope`, `OnUpperEnvelope.eq_of_injective`, `N_pos`,
  `IsLinImplEnum.mem_linImpl`, `minShare_mem_Icc`, `minShare_le`, `mem_linImpl_of_welfare_max`.
* Ambiguous settings: `AmbiguousSetting.expReward_toModel`, `AmbiguousSetting.isSetting_toModel`,
  `AmbiguousSetting.exists_extreme_outcomes`, and the independence of the payoff of linear and
  affine contracts from the compatible distributions
  (`AmbiguousSetting.payoff_affineContract_congr`).
* Order: `LikelihoodRatioMonotone.mul_le_of_isTop`, `LikelihoodRatioMonotone.weights_top_pos`,
  `LikelihoodRatioMonotone.eq_of_weights_top_eq`, `FirstOrderDominates.apply_top`,
  `weights_mul_payment_le`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

variable {A O : Type*}

/-! ## Expectations -/

section Expectation

variable {X : Type*} [Fintype X]

/-- Expected utility is additive in the utility function. -/
theorem expectedUtility_add (u v : X → ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (u + v) p = expectedUtility u p + expectedUtility v p := by
  simp only [expectedUtility, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Expected utility is homogeneous in the utility function. -/
theorem expectedUtility_smul (θ : ℝ) (u : X → ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (θ • u) p = θ * expectedUtility u p := by
  simp only [expectedUtility, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The expected utility of a constant is that constant. -/
theorem expectedUtility_const (k : ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (fun _ => k) p = k := by
  rw [expectedUtility, ← Finset.sum_mul, p.total_of_fintype, one_mul]

/-- Expected utility is monotone in the utility function. -/
theorem expectedUtility_mono {u v : X → ℝ} (h : ∀ x, u x ≤ v x) (p : StdSimplex ℝ X) :
    expectedUtility u p ≤ expectedUtility v p :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.weights_nonneg x)

/-- A utility bounded above by `k` has expected utility at most `k`. -/
theorem expectedUtility_le_of_forall_le {u : X → ℝ} {k : ℝ} (h : ∀ x, u x ≤ k)
    (p : StdSimplex ℝ X) : expectedUtility u p ≤ k :=
  (expectedUtility_mono h p).trans_eq (expectedUtility_const k p)

/-- A utility bounded below by `k` has expected utility at least `k`. -/
theorem le_expectedUtility_of_forall_le {u : X → ℝ} {k : ℝ} (h : ∀ x, k ≤ u x)
    (p : StdSimplex ℝ X) : k ≤ expectedUtility u p :=
  (expectedUtility_const k p).symm.trans_le (expectedUtility_mono h p)

/-- Expected utility under the two-point law `duple x y` is `s u(x) + r u(y)` (also if `x = y`). -/
theorem expectedUtility_duple (u : X → ℝ) (x y : X) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : s + r = 1) : expectedUtility u (StdSimplex.duple x y hs hr h) = s * u x + r * u y := by
  classical
  simp [expectedUtility, StdSimplex.weights_duple, Finsupp.single_apply, add_mul,
    Finset.sum_add_distrib, ite_mul]

/-- The law on a finite type with the prescribed weights `p`. -/
noncomputable def simplexOfFun (p : X → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg x := by
    change 0 ≤ Finsupp.equivFunOnFinite.symm p x
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact h0 x
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa only [Finsupp.equivFunOnFinite_symm_apply_apply] using h1

/-- The weights of `simplexOfFun p` are `p`. -/
@[simp]
theorem simplexOfFun_weights (p : X → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (x : X) :
    (simplexOfFun p h0 h1).weights x = p x :=
  Finsupp.equivFunOnFinite_symm_apply_apply p x

/-- Expected utility under `simplexOfFun p` is `∑ x, p x * u x`. -/
theorem expectedUtility_simplexOfFun (u p : X → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    expectedUtility u (simplexOfFun p h0 h1) = ∑ x, p x * u x := by
  simp only [expectedUtility, simplexOfFun_weights]

end Expectation

/-! ### Two-point laws with a prescribed mean -/

section TwoPoint

variable {X : Type*}

/-- The law on `{o, o'}` whose mean of `x` is `R`, for `x o < x o'` and `R ∈ [x o, x o']`:
weights `(x o' − R) / (x o' − x o)` on `o` and `(R − x o) / (x o' − x o)` on `o'`. -/
noncomputable def twoPoint (x : X → ℝ) (o o' : X) (R : ℝ) (hlt : x o < x o') (h₁ : x o ≤ R)
    (h₂ : R ≤ x o') : StdSimplex ℝ X :=
  StdSimplex.duple o o' (s := (x o' - R) / (x o' - x o)) (t := (R - x o) / (x o' - x o))
    (div_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 hlt.le))
    (div_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 hlt.le))
    (by rw [← add_div, div_eq_one_iff_eq (sub_pos.2 hlt).ne']; ring)

/-- The weights of `twoPoint`. -/
theorem twoPoint_weights (x : X → ℝ) (o o' : X) (R : ℝ) (hlt : x o < x o') (h₁ : x o ≤ R)
    (h₂ : R ≤ x o') :
    (twoPoint x o o' R hlt h₁ h₂).weights =
      Finsupp.single o ((x o' - R) / (x o' - x o)) +
        Finsupp.single o' ((R - x o) / (x o' - x o)) :=
  rfl

/-- `twoPoint` puts no weight outside `{o, o'}`. -/
theorem twoPoint_weights_eq_zero (x : X → ℝ) {o o' o'' : X} (R : ℝ) (hlt : x o < x o')
    (h₁ : x o ≤ R) (h₂ : R ≤ x o') (h : o'' ≠ o) (h' : o'' ≠ o') :
    (twoPoint x o o' R hlt h₁ h₂).weights o'' = 0 := by
  rw [twoPoint_weights, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne h', add_zero]

variable [Fintype X]

/-- Expected utility under `twoPoint`: the chord of `u` through `(x o, u o)` and `(x o', u o')`,
evaluated at `R`. -/
theorem expectedUtility_twoPoint (u x : X → ℝ) (o o' : X) (R : ℝ) (hlt : x o < x o')
    (h₁ : x o ≤ R) (h₂ : R ≤ x o') :
    expectedUtility u (twoPoint x o o' R hlt h₁ h₂) =
      ((x o' - R) * u o + (R - x o) * u o') / (x o' - x o) := by
  rw [twoPoint, expectedUtility_duple]
  field_simp

/-- `twoPoint x o o' R` has mean `R`. -/
theorem expectedUtility_twoPoint_mean (x : X → ℝ) (o o' : X) (R : ℝ) (hlt : x o < x o')
    (h₁ : x o ≤ R) (h₂ : R ≤ x o') : expectedUtility x (twoPoint x o o' R hlt h₁ h₂) = R := by
  rw [expectedUtility_twoPoint, div_eq_iff (sub_pos.2 hlt).ne']
  ring

end TwoPoint

/-! ## Payments -/

section Payment

variable [Fintype O] (M : Model A O)

/-- The expected payment is additive in the contract. -/
theorem payment_add (t t' : O → ℝ) (a : A) :
    M.payment (t + t') a = M.payment t a + M.payment t' a :=
  expectedUtility_add t t' (M.law a)

/-- The expected payment is homogeneous in the contract. -/
theorem payment_smul (θ : ℝ) (t : O → ℝ) (a : A) : M.payment (θ • t) a = θ * M.payment t a :=
  expectedUtility_smul θ t (M.law a)

/-- The expected payment is linear in the contract. -/
theorem payment_add_smul (t d : O → ℝ) (θ : ℝ) (a : A) :
    M.payment (t + θ • d) a = M.payment t a + θ * M.payment d a := by
  rw [payment_add, payment_smul]

/-- The expected payment of a difference of contracts. -/
theorem payment_sub (t t' : O → ℝ) (a : A) :
    M.payment (t - t') a = M.payment t a - M.payment t' a := by
  simp only [Model.payment, expectedUtility, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Adding a constant `k` to a contract adds `k` to its expected payment. -/
theorem payment_const_add (k : ℝ) (t : O → ℝ) (a : A) :
    M.payment (fun o => k + t o) a = k + M.payment t a := by
  rw [show (fun o => k + t o) = (fun _ => k) + t from rfl, payment_add, M.payment_const]

/-- The zero contract pays nothing. -/
theorem payment_zero (a : A) : M.payment 0 a = 0 :=
  M.payment_const 0 a

/-- The expected payment is monotone in the contract. -/
theorem payment_mono {t t' : O → ℝ} (h : ∀ o, t o ≤ t' o) (a : A) :
    M.payment t a ≤ M.payment t' a :=
  expectedUtility_mono h (M.law a)

/-- With nonnegative rewards, every expected reward is nonnegative. -/
theorem expReward_nonneg {M : Model A O} (hr : ∀ j, 0 ≤ M.reward j) (a : A) :
    0 ≤ expReward M a :=
  M.payment_nonneg hr a

/-- In a setting, every expected reward is nonnegative. -/
theorem IsSetting.expReward_nonneg {M : Model A O} (hM : IsSetting M) (a : A) :
    0 ≤ expReward M a :=
  LinearContractTheory.expReward_nonneg hM.1 a

/-- The principal's profit is the welfare minus the agent's utility. -/
theorem profit_eq_welfare_sub_agentUtility (t : O → ℝ) (a : A) :
    M.profit t a = welfare M a - M.agentUtility t a := by
  simp only [Model.profit, Model.agentUtility, welfare, expReward]
  ring

omit [Fintype O] in
/-- The linear contract with share `0` is the zero contract. -/
theorem linearWage_zero : linearWage M 0 = 0 := by
  funext o
  simp [linearWage]

/-- The affine contract `(α₀, α₁)` pays `α₀ + α₁ R_a` in expectation. -/
theorem payment_affineWage (α₀ α₁ : ℝ) (a : A) :
    M.payment (affineWage M α₀ α₁) a = α₀ + α₁ * expReward M a := by
  rw [show affineWage M α₀ α₁ = fun o => α₀ + linearWage M α₁ o from rfl, payment_const_add,
    payment_linearWage, expReward]

/-- The agent's utility under the affine contract `(α₀, α₁)`. -/
theorem agentUtility_affineWage (α₀ α₁ : ℝ) (a : A) :
    M.agentUtility (affineWage M α₀ α₁) a = α₀ + α₁ * expReward M a - M.cost a := by
  rw [Model.agentUtility, payment_affineWage]

/-- The principal's profit under the affine contract `(α₀, α₁)`. -/
theorem profit_affineWage (α₀ α₁ : ℝ) (a : A) :
    M.profit (affineWage M α₀ α₁) a = (1 - α₁) * expReward M a - α₀ := by
  rw [Model.profit, payment_affineWage, ← expReward]
  ring

omit [Fintype O] in
/-- The affine contract with intercept `0` is the linear contract. -/
theorem affineWage_zero_left (α₁ : ℝ) : affineWage M 0 α₁ = linearWage M α₁ := by
  funext o
  simp [affineWage, linearWage]

omit [Fintype O] in
/-- An affine contract with nonnegative coefficients has limited liability. -/
theorem limitedLiability_affineWage {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁)
    (hr : ∀ j, 0 ≤ M.reward j) : Model.LimitedLiability (affineWage M α₀ α₁) :=
  fun j => add_nonneg h₀ (mul_nonneg h₁ (hr j))

/-- The contract `Pi.single j v` (pay `v` at outcome `j` only) pays `F_a(j) v` in expectation. -/
theorem payment_single [DecidableEq O] (j : O) (v : ℝ) (a : A) :
    M.payment (Pi.single j v) a = (M.law a).weights j * v := by
  simp [Model.payment, expectedUtility, Pi.single_apply]

/-- Under a point-mass law at `o`, the expected payment is the payment at `o`. -/
theorem payment_eq_of_law_eq_single {M : Model A O} {a : A} {o : O}
    (h : M.law a = StdSimplex.single o) (t : O → ℝ) : M.payment t a = t o := by
  rw [Model.payment, h, expectedUtility_single]

/-- Under a point-mass law at `o`, the expected reward is the reward at `o`. -/
theorem expReward_eq_of_law_eq_single {M : Model A O} {a : A} {o : O}
    (h : M.law a = StdSimplex.single o) : expReward M a = M.reward o :=
  payment_eq_of_law_eq_single h M.reward

/-- One-constraint dual certificate: if `F_a(j) F_b(k) ≤ F_a(k) F_b(j)` for all `j`, then every
limited-liability contract satisfies `F_b(k) T_a ≤ F_a(k) T_b`. -/
theorem weights_mul_payment_le {M : Model A O} {t : O → ℝ} (ht : Model.LimitedLiability t)
    {a b : A} {k : O}
    (hk : ∀ j, (M.law a).weights j * (M.law b).weights k ≤
      (M.law a).weights k * (M.law b).weights j) :
    (M.law b).weights k * M.payment t a ≤ (M.law a).weights k * M.payment t b := by
  simp only [Model.payment, expectedUtility, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (M.law b).weights k * ((M.law a).weights j * t j)
      = ((M.law a).weights j * (M.law b).weights k) * t j := by ring
    _ ≤ ((M.law a).weights k * (M.law b).weights j) * t j :=
      mul_le_mul_of_nonneg_right (hk j) (ht j)
    _ = (M.law a).weights k * ((M.law b).weights j * t j) := by ring

end Payment

/-! ## Shifting payments by a constant -/

section Shift

variable [Fintype O] {M : Model A O}

/-- Shifting all expected payments by the same constant preserves best responses. -/
theorem bestResponse_iff_of_payment_eq_add {s t : O → ℝ} (k : ℝ)
    (h : ∀ a, M.payment t a = M.payment s a + k) {a : A} :
    M.BestResponse t a ↔ M.BestResponse s a := by
  simp only [Model.BestResponse, Model.agentUtility, h]
  exact forall_congr' fun j => by constructor <;> intro hj <;> linarith

/-- Shifting all expected payments by the same constant preserves the selected actions. -/
theorem selected_iff_of_payment_eq_add {s t : O → ℝ} (k : ℝ)
    (h : ∀ a, M.payment t a = M.payment s a + k) {a : A} :
    M.Selected t a ↔ M.Selected s a := by
  simp only [Model.Selected, bestResponse_iff_of_payment_eq_add k h, Model.profit, h]
  exact and_congr_right fun _ => forall_congr' fun j =>
    imp_congr_right fun _ => by constructor <;> intro hj <;> linarith

end Shift

/-! ## Linear contracts in terms of `(R, c)` -/

section Linear

variable [Fintype O] {M : Model A O}

/-- `a` is a best response to the linear contract `α` iff its line `α R_a − c_a` is highest. -/
theorem bestResponse_linearWage_iff {α : ℝ} {a : A} :
    M.BestResponse (linearWage M α) a ↔
      ∀ b, α * expReward M b - M.cost b ≤ α * expReward M a - M.cost a := by
  simp only [Model.BestResponse, agentUtility_linearWage]

/-- The agent accepts the linear contract `α` at `a` iff `α R_a − c_a ≥ 0`. -/
theorem participates_linearWage_iff {α : ℝ} {a : A} :
    M.Participates 0 (linearWage M α) a ↔ 0 ≤ α * expReward M a - M.cost a := by
  simp only [Model.Participates, agentUtility_linearWage]

/-- Implementation by the linear contract `α`, in terms of expected rewards and costs only (the
grouping mirrors `Selected ∧ Participates`). -/
theorem implements_linearWage_iff {α : ℝ} {a : A} :
    Implements M (linearWage M α) a ↔
      ((∀ b, α * expReward M b - M.cost b ≤ α * expReward M a - M.cost a) ∧
        (∀ b, (∀ b', α * expReward M b' - M.cost b' ≤ α * expReward M b - M.cost b) →
          (1 - α) * expReward M b ≤ (1 - α) * expReward M a)) ∧
      0 ≤ α * expReward M a - M.cost a := by
  simp only [Implements, Model.Selected, Model.BestResponse, Model.Participates,
    agentUtility_linearWage, profit_linearWage]

/-- For `α < 1`, the linear contract `α` implements exactly the upper-envelope action `u(α)`
(no assumptions on the setting). -/
theorem implements_linearWage_iff_onUpperEnvelope {α : ℝ} (hα : α < 1) {a : A} :
    Implements M (linearWage M α) a ↔ OnUpperEnvelope (expReward M) M.cost α a := by
  rw [implements_linearWage_iff]
  have h1 : 0 < 1 - α := sub_pos.2 hα
  constructor
  · rintro ⟨⟨hbr, hsel⟩, hir⟩
    exact ⟨hir, hbr, fun b hb =>
      le_of_mul_le_mul_left (hsel b fun b' => (hbr b').trans hb.ge) h1⟩
  · rintro ⟨hir, hbr, htie⟩
    exact ⟨⟨hbr, fun b hb =>
      mul_le_mul_of_nonneg_left (htie b (le_antisymm (hbr b) (hb a))) h1.le⟩, hir⟩

/-- The linear contract `1` implements exactly the welfare maximizers of nonnegative welfare. -/
theorem implements_linearWage_one_iff {a : A} :
    Implements M (linearWage M 1) a ↔ (∀ b, welfare M b ≤ welfare M a) ∧ 0 ≤ welfare M a := by
  simp [implements_linearWage_iff, welfare]

/-- The payoff of the linear contract `α` at an implemented action `a` is `(1 − α) R_a`. -/
theorem payoff_linearWage_of_implements {α : ℝ} {a : A}
    (ha : Implements M (linearWage M α) a) :
    payoff M (linearWage M α) = (1 - α) * expReward M a := by
  rw [payoff_eq ha, profit_linearWage]

/-- Comparative statics: a best response to a strictly larger share has a weakly larger expected
reward. -/
theorem expReward_le_of_bestResponse_linearWage {α α' : ℝ} (hαα' : α < α') {a a' : A}
    (ha : M.BestResponse (linearWage M α) a) (ha' : M.BestResponse (linearWage M α') a') :
    expReward M a ≤ expReward M a' := by
  have h := ha a'
  have h' := ha' a
  rw [agentUtility_linearWage, agentUtility_linearWage] at h h'
  have : 0 ≤ (α' - α) * (expReward M a' - expReward M a) := by linarith
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (by linarith) (sub_pos.2 hαα'))

/-- If every action that `t` implements gives a nonnegative profit, the payoff is nonnegative. -/
theorem payoff_nonneg_of_forall {t : O → ℝ} (h : ∀ a, Implements M t a → 0 ≤ M.profit t a) :
    0 ≤ payoff M t := by
  by_cases ht : ∃ a, Implements M t a
  · obtain ⟨a, ha⟩ := ht
    rw [payoff_eq ha]
    exact h a ha
  · simp only [not_exists] at ht
    rw [payoff_of_forall_not ht]

/-- If every action that `t` implements gives a nonpositive profit, the payoff is nonpositive. -/
theorem payoff_nonpos_of_forall {t : O → ℝ} (h : ∀ a, Implements M t a → M.profit t a ≤ 0) :
    payoff M t ≤ 0 := by
  by_cases ht : ∃ a, Implements M t a
  · obtain ⟨a, ha⟩ := ht
    rw [payoff_eq ha]
    exact h a ha
  · simp only [not_exists] at ht
    rw [payoff_of_forall_not ht]

/-- With nonnegative rewards, a linear contract with share `β ≤ 1` has nonnegative payoff (no
A1–A3 and no `0 ≤ β` needed). -/
theorem payoff_linearWage_nonneg (hr : ∀ j, 0 ≤ M.reward j) {β : ℝ} (h1 : β ≤ 1) :
    0 ≤ payoff M (linearWage M β) :=
  payoff_nonneg_of_forall fun a _ => by
    rw [profit_linearWage]
    exact mul_nonneg (sub_nonneg.2 h1) (expReward_nonneg hr a)

/-- With nonnegative rewards, a linear contract with share `β ≥ 1` has nonpositive payoff. -/
theorem payoff_linearWage_nonpos (hr : ∀ j, 0 ≤ M.reward j) {β : ℝ} (h1 : 1 ≤ β) :
    payoff M (linearWage M β) ≤ 0 :=
  payoff_nonpos_of_forall fun a _ => by
    rw [profit_linearWage]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (expReward_nonneg hr a)

end Linear

/-! ## Payoffs, `OPT`, `ALG` and `MON` -/

section Bounds

variable [Fintype O] {M : Model A O}

/-- A best response to `t` gives at most the payoff of `t`, if `t` implements some action. -/
theorem Implements.profit_le_payoff {t : O → ℝ} {d b : A} (hd : Implements M t d)
    (hb : M.BestResponse t b) : M.profit t b ≤ payoff M t := by
  rw [payoff_eq hd]
  exact hd.1.2 b hb

/-- Under A3, a best response to a limited-liability contract gives at most its payoff. -/
theorem profit_le_payoff [Finite A] (hz : HasZeroCostAction M.cost) {t : O → ℝ}
    (ht : Model.LimitedLiability t) {b : A} (hb : M.BestResponse t b) :
    M.profit t b ≤ payoff M t := by
  obtain ⟨d, hd⟩ := exists_implements hz ht
  exact hd.profit_le_payoff hb

/-- A contract that leaves the agent zero utility at a welfare-maximizing best response `a`
implements `a` and extracts the full welfare. -/
theorem implements_of_full_extraction {t : O → ℝ} {a : A} (hbr : M.BestResponse t a)
    (h0 : M.agentUtility t a = 0) (hmax : ∀ b, welfare M b ≤ welfare M a) :
    Implements M t a ∧ payoff M t = welfare M a := by
  have hP : ∀ b, M.profit t b = welfare M b - M.agentUtility t b :=
    profit_eq_welfare_sub_agentUtility M t
  have ha : Implements M t a := by
    refine ⟨⟨hbr, fun b hb => ?_⟩, h0.ge⟩
    rw [hP, hP, h0]
    linarith [hb a, hmax b]
  exact ⟨ha, by rw [payoff_eq ha, hP, h0, sub_zero]⟩

/-- The payoff of any contract is at most `max 0 v` if every welfare is at most `v` (no
assumptions: a refused contract has payoff `0`). -/
theorem payoff_le_max_of_welfare_le (t : O → ℝ) {v : ℝ} (h : ∀ a, welfare M a ≤ v) :
    payoff M t ≤ max 0 v := by
  by_cases ht : ∃ a, Implements M t a
  · obtain ⟨a, ha⟩ := ht
    rw [payoff_eq ha]
    exact ((profit_le_welfare ha).trans (h a)).trans (le_max_right _ _)
  · simp only [not_exists] at ht
    rw [payoff_of_forall_not ht]
    exact le_max_left _ _

/-- Some action maximizes welfare. -/
theorem exists_welfare_max [Finite A] [Nonempty A] (M : Model A O) :
    ∃ a, ∀ b, welfare M b ≤ welfare M a := by
  have := Fintype.ofFinite A
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (welfare M) Finset.univ_nonempty
  exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩

variable [Fintype A]

/-- The payoff of a linear contract with `α ≥ 0` is at most `ALG`. -/
theorem payoff_le_ALG {α : ℝ} (hα : 0 ≤ α) : payoff M (linearWage M α) ≤ ALG M :=
  isLUB_ALG.1 ⟨α, hα, rfl⟩

/-- The payoff of a limited-liability contract is at most `OPT`. -/
theorem payoff_le_OPT {t : O → ℝ} (ht : Model.LimitedLiability t) : payoff M t ≤ OPT M :=
  isLUB_OPT.1 ⟨t, ht, rfl⟩

/-- The payoff of a monotone limited-liability contract is at most `MON`. -/
theorem payoff_le_MON [Preorder O] {t : O → ℝ} (ht : Model.LimitedLiability t)
    (hm : Monotone t) : payoff M t ≤ MON M :=
  isLUB_MON.1 ⟨t, ⟨ht, hm⟩, rfl⟩

/-- With nonnegative rewards, `ALG ≥ 0` (no A3 needed). -/
theorem ALG_nonneg (hr : ∀ j, 0 ≤ M.reward j) : 0 ≤ ALG M :=
  (payoff_linearWage_nonneg hr zero_le_one).trans (payoff_le_ALG le_rfl)

/-- With nonnegative rewards, `ALG ≤ OPT`. -/
theorem ALG_le_OPT (hr : ∀ j, 0 ≤ M.reward j) : ALG M ≤ OPT M :=
  isLUB_ALG.2 <| by
    rintro _ ⟨α, hα, rfl⟩
    exact payoff_le_OPT (limitedLiability_linearWage M hα hr)

/-- With nonnegative rewards, `OPT ≥ 0`. -/
theorem OPT_nonneg (hr : ∀ j, 0 ≤ M.reward j) : 0 ≤ OPT M :=
  (ALG_nonneg hr).trans (ALG_le_OPT hr)

/-- `MON ≤ OPT`. -/
theorem MON_le_OPT [Preorder O] (M : Model A O) : MON M ≤ OPT M :=
  isLUB_MON.2 <| by
    rintro _ ⟨t, ⟨ht, -⟩, rfl⟩
    exact payoff_le_OPT ht

/-- With nonnegative rewards, `MON ≥ 0` (no A3 needed: the zero contract has payoff `≥ 0`). -/
theorem MON_nonneg [Preorder O] (hr : ∀ j, 0 ≤ M.reward j) : 0 ≤ MON M :=
  (payoff_linearWage_nonneg hr zero_le_one).trans
    (payoff_le_MON (limitedLiability_linearWage M le_rfl hr) fun i j _ => by
      simp [linearWage])

/-- With nonnegative and monotone rewards, `ALG ≤ MON`. -/
theorem ALG_le_MON [Preorder O] (hr : ∀ j, 0 ≤ M.reward j) (hm : Monotone M.reward) :
    ALG M ≤ MON M :=
  isLUB_ALG.2 <| by
    rintro _ ⟨α, hα, rfl⟩
    exact payoff_le_MON (limitedLiability_linearWage M hα hr) fun i j hij =>
      mul_le_mul_of_nonneg_left (hm hij) hα

/-- Under A3, `OPT ≤ v` whenever every welfare is at most `v`. -/
theorem OPT_le_of_welfare_le (hz : HasZeroCostAction M.cost) {v : ℝ}
    (h : ∀ a, welfare M a ≤ v) : OPT M ≤ v :=
  isLUB_OPT.2 <| by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha⟩ := exists_implements hz ht
    rw [payoff_eq ha]
    exact (profit_le_welfare ha).trans (h a)

/-- Without assumptions, `OPT ≤ max 0 v` whenever every welfare is at most `v`. -/
theorem OPT_le_max_of_welfare_le {v : ℝ} (h : ∀ a, welfare M a ≤ v) : OPT M ≤ max 0 v :=
  isLUB_OPT.2 <| by
    rintro _ ⟨t, -, rfl⟩
    exact payoff_le_max_of_welfare_le t h

/-- Some welfare maximizer `a` has `OPT ≤ max 0 (R_a − c_a)` (no assumptions). -/
theorem OPT_le_max_zero_welfare [Nonempty A] (M : Model A O) :
    ∃ a, (∀ b, welfare M b ≤ welfare M a) ∧ OPT M ≤ max 0 (welfare M a) := by
  obtain ⟨a, ha⟩ := exists_welfare_max M
  exact ⟨a, ha, OPT_le_max_of_welfare_le ha⟩

end Bounds

/-! ## Invariance and comparison -/

section Congr

variable {A' O' : Type*} [Fintype O] [Fintype O'] {M : Model A O} {M' : Model A' O'}

/-- Implementation depends only on costs, expected rewards and expected payments: across a
bijection `e` of actions that preserves them, `t` and `t'` implement corresponding actions. -/
theorem implements_congr_equiv (e : A ≃ A') {t : O → ℝ} {t' : O' → ℝ}
    (hc : ∀ a, M.cost a = M'.cost (e a)) (hR : ∀ a, expReward M a = expReward M' (e a))
    (hp : ∀ a, M.payment t a = M'.payment t' (e a)) (a : A) :
    Implements M t a ↔ Implements M' t' (e a) := by
  have hU : ∀ a, M.agentUtility t a = M'.agentUtility t' (e a) := fun a => by
    simp only [Model.agentUtility, hp, hc]
  have hP : ∀ a, M.profit t a = M'.profit t' (e a) := fun a => by
    change expReward M a - M.payment t a = expReward M' (e a) - M'.payment t' (e a)
    rw [hR, hp]
  have hBR : ∀ a, M.BestResponse t a ↔ M'.BestResponse t' (e a) := fun a => by
    simp only [Model.BestResponse, hU]
    exact e.forall_congr_right (q := fun b => M'.agentUtility t' b ≤ M'.agentUtility t' (e a))
  simp only [Implements, Model.Selected, Model.Participates, hBR, hP, hU]
  refine and_congr (and_congr Iff.rfl ?_) Iff.rfl
  exact e.forall_congr_right
    (q := fun b => M'.BestResponse t' b → M'.profit t' b ≤ M'.profit t' (e a))

/-- The payoff depends only on costs, expected rewards and expected payments (across a bijection
of actions). -/
theorem payoff_congr_equiv (e : A ≃ A') {t : O → ℝ} {t' : O' → ℝ}
    (hc : ∀ a, M.cost a = M'.cost (e a)) (hR : ∀ a, expReward M a = expReward M' (e a))
    (hp : ∀ a, M.payment t a = M'.payment t' (e a)) : payoff M t = payoff M' t' := by
  have hI := implements_congr_equiv e hc hR hp
  by_cases h : ∃ a, Implements M t a
  · obtain ⟨a, ha⟩ := h
    rw [payoff_eq ha, payoff_eq ((hI a).1 ha)]
    change expReward M a - M.payment t a = expReward M' (e a) - M'.payment t' (e a)
    rw [hR, hp]
  · simp only [not_exists] at h
    rw [payoff_of_forall_not h, payoff_of_forall_not]
    intro a' ha'
    exact h (e.symm a') ((hI (e.symm a')).2 (by rwa [e.apply_symm_apply]))

/-- Implementation depends only on costs, expected rewards and expected payments (two models with
the same actions; the outcome types may differ). -/
theorem implements_congr {M' : Model A O'} {t : O → ℝ} {t' : O' → ℝ}
    (hc : ∀ a, M.cost a = M'.cost a) (hR : ∀ a, expReward M a = expReward M' a)
    (hp : ∀ a, M.payment t a = M'.payment t' a) (a : A) :
    Implements M t a ↔ Implements M' t' a :=
  implements_congr_equiv (Equiv.refl A) hc hR hp a

/-- The payoff depends only on costs, expected rewards and expected payments (two models with the
same actions; the outcome types may differ). -/
theorem payoff_congr {M' : Model A O'} {t : O → ℝ} {t' : O' → ℝ}
    (hc : ∀ a, M.cost a = M'.cost a) (hR : ∀ a, expReward M a = expReward M' a)
    (hp : ∀ a, M.payment t a = M'.payment t' a) : payoff M t = payoff M' t' :=
  payoff_congr_equiv (Equiv.refl A) hc hR hp

end Congr

section PaymentShift

variable [Fintype O] {M : Model A O}

/-- Payment-shift comparison: let `s` implement `a`, and let the payment difference
`Δ_k = T^t_k − T^s_k` be largest at `a` and nonnegative there. Then a best response `b` to `t`
gives the principal at most the profit of `s` at `a`. -/
theorem profit_le_of_payment_shift {s t : O → ℝ} {a b : A} (hs : Implements M s a)
    (hb : M.BestResponse t b)
    (hΔ : ∀ k, M.payment t k - M.payment s k ≤ M.payment t a - M.payment s a)
    (h0 : 0 ≤ M.payment t a - M.payment s a) : M.profit t b ≤ M.profit s a := by
  have h1 := hb a
  have h2 := hΔ b
  have hbs : M.BestResponse s b := fun k => by
    have := hs.1.1 k
    unfold Model.agentUtility at *
    linarith
  have h3 := hs.1.2 b hbs
  have h4 := hs.1.1 b
  unfold Model.agentUtility Model.profit at *
  linarith

/-- Payment-shift comparison of payoffs: under A3, if `s` implements `a` and the payment difference
`T^t − T^s` of a limited-liability contract `t` is largest at `a` and nonnegative there, then
`payoff t ≤ payoff s`. -/
theorem payoff_le_of_payment_shift [Finite A] (hz : HasZeroCostAction M.cost) {s t : O → ℝ}
    {a : A} (hs : Implements M s a) (ht : Model.LimitedLiability t)
    (hΔ : ∀ k, M.payment t k - M.payment s k ≤ M.payment t a - M.payment s a)
    (h0 : 0 ≤ M.payment t a - M.payment s a) : payoff M t ≤ payoff M s := by
  obtain ⟨b, hb⟩ := exists_implements hz ht
  rw [payoff_eq hb, payoff_eq hs]
  exact profit_le_of_payment_shift hs hb.1.1 hΔ h0

end PaymentShift

/-! ## Assumptions -/

namespace NoDominatedActions

variable {R c : A → ℝ}

/-- Under A1, costs and expected rewards are ordered alike. -/
theorem cost_lt_iff (h : NoDominatedActions R c) {a b : A} : c a < c b ↔ R a < R b := by
  refine ⟨fun hc => ?_, h.2 a b⟩
  rcases lt_trichotomy (R a) (R b) with hR | hR | hR
  · exact hR
  · rw [h.1 hR] at hc
    exact absurd hc (lt_irrefl _)
  · exact absurd (h.2 b a hR) hc.asymm

/-- Under A1, costs and expected rewards are ordered alike (non-strict form). -/
theorem cost_le_iff (h : NoDominatedActions R c) {a b : A} : c a ≤ c b ↔ R a ≤ R b := by
  rw [← not_lt, ← not_lt, h.cost_lt_iff]

/-- Under A1, distinct actions have distinct costs. -/
theorem cost_injective (h : NoDominatedActions R c) : Function.Injective c := fun _ _ hab =>
  h.1 (le_antisymm (h.cost_le_iff.1 hab.le) (h.cost_le_iff.1 hab.ge))

/-- Under A1 with nonnegative costs, a zero-cost action has the lowest expected reward. -/
theorem reward_le_of_cost_eq_zero (h : NoDominatedActions R c) (hc : ∀ a, 0 ≤ c a) {z : A}
    (hz : c z = 0) (b : A) : R z ≤ R b :=
  h.cost_le_iff.1 (hz ▸ hc b)

end NoDominatedActions

section Assumptions

variable [Fintype O] {M : Model A O}

/-- Under A1, a zero-cost action has the lowest expected reward. -/
theorem expReward_le_of_cost_eq_zero (h1 : NoDominatedActions (expReward M) M.cost) {z : A}
    (hz : M.cost z = 0) (b : A) : expReward M z ≤ expReward M b :=
  h1.reward_le_of_cost_eq_zero M.cost_nonneg hz b

/-- Under A1, the zero-cost action is unique. -/
theorem eq_of_cost_eq_zero (h1 : NoDominatedActions (expReward M) M.cost) {z z' : A}
    (hz : M.cost z = 0) (hz' : M.cost z' = 0) : z = z' :=
  h1.cost_injective (hz.trans hz'.symm)

/-- The rewards of a setting are nonnegative. -/
theorem IsSetting.reward_nonneg (hM : IsSetting M) (j : O) : 0 ≤ M.reward j :=
  hM.1 j

/-- A setting satisfies A1. -/
theorem IsSetting.noDominatedActions (hM : IsSetting M) :
    NoDominatedActions (expReward M) M.cost :=
  hM.2.1

/-- A setting satisfies A2. -/
theorem IsSetting.uniqueWelfareMaximizer (hM : IsSetting M) :
    UniqueWelfareMaximizer (expReward M) M.cost :=
  hM.2.2.1

/-- A setting satisfies A3. -/
theorem IsSetting.hasZeroCostAction (hM : IsSetting M) : HasZeroCostAction M.cost :=
  hM.2.2.2

end Assumptions

/-! ## The upper envelope and `I_N` -/

/-- If some line `α R_a − c_a` is nonnegative, some action is on the upper envelope at `α`. -/
theorem exists_onUpperEnvelope [Finite A] {R c : A → ℝ} {α : ℝ}
    (h : ∃ a, 0 ≤ α * R a - c a) : ∃ a, OnUpperEnvelope R c α a := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨a₀, ha₀⟩ := h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun b => α * R b - c b)
    ⟨a₀, Finset.mem_univ _⟩
  obtain ⟨a, haS, ha⟩ := Finset.exists_max_image
    (Finset.univ.filter fun b => α * R b - c b = α * R m - c m) R
    ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have haeq : α * R a - c a = α * R m - c m := (Finset.mem_filter.1 haS).2
  refine ⟨a, ?_, fun b => ?_, fun b hb => ?_⟩
  · rw [haeq]
    exact ha₀.trans (hm a₀ (Finset.mem_univ _))
  · rw [haeq]
    exact hm b (Finset.mem_univ _)
  · exact ha b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.trans haeq⟩)

/-- With injective `R`, the upper-envelope action at `α` is unique. -/
theorem OnUpperEnvelope.eq_of_injective {R c : A → ℝ} (hR : Function.Injective R) {α : ℝ}
    {a b : A} (ha : OnUpperEnvelope R c α a) (hb : OnUpperEnvelope R c α b) : a = b :=
  hR (le_antisymm (hb.2.2 a (le_antisymm (hb.2.1 a) (ha.2.1 b)))
    (ha.2.2 b (le_antisymm (ha.2.1 b) (hb.2.1 a))))

section LinImpl

variable [Fintype O] {M : Model A O}

/-- In a setting, the action implemented by a linear contract has an expected reward that is
weakly increasing in the share `α ≤ 1` (A1 settles ties for `α < 1`, A2 for `α = 1`). -/
theorem expReward_le_of_implements_linearWage (hM : IsSetting M) {α α' : ℝ} (hαα' : α ≤ α')
    (hα' : α' ≤ 1) {a a' : A} (ha : Implements M (linearWage M α) a)
    (ha' : Implements M (linearWage M α') a') : expReward M a ≤ expReward M a' := by
  rcases hαα'.lt_or_eq with hlt | rfl
  · exact expReward_le_of_bestResponse_linearWage hlt ha.1.1 ha'.1.1
  rcases hα'.lt_or_eq with hlt1 | rfl
  · have h := ((implements_linearWage_iff_onUpperEnvelope hlt1).1 ha).eq_of_injective hM.2.1.1
      ((implements_linearWage_iff_onUpperEnvelope hlt1).1 ha')
    rw [h]
  · have h : a = a' := hM.2.2.1.unique (implements_linearWage_one_iff.1 ha).1
      (implements_linearWage_one_iff.1 ha').1
    rw [h]

/-- A welfare maximizer of nonnegative welfare is linearly implementable (by `α = 1`). -/
theorem mem_linImpl_of_welfare_max {a : A} (ha : ∀ b, welfare M b ≤ welfare M a)
    (h0 : 0 ≤ welfare M a) : a ∈ linImpl M :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, implements_linearWage_one_iff.2 ⟨ha, h0⟩⟩

/-- If `I_N` is nonempty, then `N > 0`. -/
theorem N_pos_of_mem [Finite A] {a : A} (ha : a ∈ linImpl M) : 0 < N M :=
  (Set.ncard_pos (Set.toFinite _)).2 ⟨a, ha⟩

/-- In a setting, some action is linearly implementable, so `N > 0`. -/
theorem N_pos [Finite A] (hM : IsSetting M) : 0 < N M := by
  obtain ⟨a, ha⟩ := exists_implements hM.2.2.2 (limitedLiability_linearWage M zero_le_one hM.1)
  exact N_pos_of_mem ⟨1, ⟨zero_le_one, le_rfl⟩, ha⟩

/-- `N` is at most the number of actions. -/
theorem N_le_card [Fintype A] (M : Model A O) : N M ≤ Fintype.card A := by
  rw [← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- `α_a ≥ 0` (also when `a ∉ I_N`, where `α_a = sInf ∅ = 0`). -/
theorem minShare_nonneg (M : Model A O) (a : A) : 0 ≤ minShare M a := by
  unfold minShare
  exact Real.sInf_nonneg fun _ hβ => hβ.1.1

/-- `α_a` is at most every share in `[0, 1]` that implements `a`. -/
theorem minShare_le {a : A} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ha : Implements M (linearWage M α) a) : minShare M a ≤ α :=
  csInf_le ⟨0, fun _ hβ => hβ.1.1⟩ ⟨hα, ha⟩

/-- For `a ∈ I_N`, `α_a ∈ [0, 1]`. -/
theorem minShare_mem_Icc {a : A} (ha : a ∈ linImpl M) : minShare M a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨α, hα, hαa⟩ := ha
  exact ⟨minShare_nonneg M a, (minShare_le hα hαa).trans hα.2⟩

/-- For `a ∈ I_N`, a lower bound of every implementing share in `[0, 1]` is at most `α_a`. -/
theorem le_minShare {a : A} (ha : a ∈ linImpl M) {β : ℝ}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, Implements M (linearWage M α) a → β ≤ α) :
    β ≤ minShare M a := by
  obtain ⟨α, hα, hαa⟩ := ha
  exact le_csInf ⟨α, hα, hαa⟩ fun γ hγ => h γ hγ.1 hγ.2

namespace IsLinImplEnum

variable {e : ℕ → A}

/-- The enumeration lands in `I_N`. -/
theorem mem_linImpl (he : IsLinImplEnum M e) {i : ℕ} (hi : i < N M) : e i ∈ linImpl M :=
  he.2 ▸ ⟨i, hi, rfl⟩

/-- Every action of `I_N` is enumerated. -/
theorem exists_eq (he : IsLinImplEnum M e) {a : A} (ha : a ∈ linImpl M) :
    ∃ k < N M, e k = a := by
  rw [← he.2] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact ⟨k, hk, rfl⟩

/-- Expected rewards increase strictly along the enumeration. -/
theorem expReward_lt (he : IsLinImplEnum M e) {i j : ℕ} (hij : i < j) (hj : j < N M) :
    expReward M (e i) < expReward M (e j) :=
  he.1 (hij.trans hj) hj hij

/-- Expected rewards along the enumeration compare like the indices. -/
theorem expReward_lt_iff (he : IsLinImplEnum M e) {i j : ℕ} (hi : i < N M) (hj : j < N M) :
    expReward M (e i) < expReward M (e j) ↔ i < j :=
  he.1.lt_iff_lt hi hj

/-- Expected rewards along the enumeration compare like the indices (non-strict form). -/
theorem expReward_le_iff (he : IsLinImplEnum M e) {i j : ℕ} (hi : i < N M) (hj : j < N M) :
    expReward M (e i) ≤ expReward M (e j) ↔ i ≤ j :=
  he.1.le_iff_le hi hj

/-- The enumeration is injective on `[0, N)`. -/
theorem injOn (he : IsLinImplEnum M e) : Set.InjOn e (Set.Iio (N M)) :=
  fun _ hi _ hj h => he.1.injOn hi hj (congrArg (expReward M) h)

end IsLinImplEnum

end LinImpl

/-! ## Ambiguous settings -/

namespace AmbiguousSetting

variable (S : AmbiguousSetting A O)

/-- The costs of `S.toModel F` are those of `S`. -/
@[simp]
theorem cost_toModel (F : A → StdSimplex ℝ O) : (S.toModel F).cost = S.cost :=
  rfl

/-- The rewards of `S.toModel F` are those of `S`. -/
@[simp]
theorem reward_toModel (F : A → StdSimplex ℝ O) : (S.toModel F).reward = S.reward :=
  rfl

/-- The linear contract `α` is the affine contract `(0, α)`. -/
theorem linearContract_eq_affineContract (α : ℝ) : S.linearContract α = S.affineContract 0 α := by
  funext j
  simp [linearContract, affineContract]

/-- The laws of `S.toModel F` are `F`. -/
@[simp]
theorem law_toModel (F : A → StdSimplex ℝ O) : (S.toModel F).law = F :=
  rfl

variable [Fintype O]

/-- The expected payment in `S.toModel F` is the expected utility under `F`. -/
theorem payment_toModel (F : A → StdSimplex ℝ O) (t : O → ℝ) (a : A) :
    (S.toModel F).payment t a = expectedUtility t (F a) :=
  rfl

variable {S}

/-- Under compatible distributions, the expected rewards are those of `S`. -/
theorem expReward_toModel {F : A → StdSimplex ℝ O} (hF : S.Compatible F) :
    LinearContractTheory.expReward (S.toModel F) = S.expReward :=
  funext hF

/-- An ambiguous setting with compatible distributions is a setting. -/
theorem isSetting_toModel (hS : S.IsAmbiguous) {F : A → StdSimplex ℝ O} (hF : S.Compatible F) :
    IsSetting (S.toModel F) := by
  refine ⟨hS.2.1, ?_⟩
  rw [expReward_toModel hF]
  exact hS.2.2.2.2.1

/-- Under compatible distributions, the affine contract `(α₀, α₁)` pays `α₀ + α₁ R_a`. -/
theorem payment_affineContract {F : A → StdSimplex ℝ O} (hF : S.Compatible F) (α₀ α₁ : ℝ)
    (a : A) : (S.toModel F).payment (S.affineContract α₀ α₁) a = α₀ + α₁ * S.expReward a := by
  rw [← S.affineWage_toModel F, payment_affineWage, expReward_toModel hF]

/-- Under compatible distributions, the linear contract `α` pays `α R_a`. -/
theorem payment_linearContract {F : A → StdSimplex ℝ O} (hF : S.Compatible F) (α : ℝ) (a : A) :
    (S.toModel F).payment (S.linearContract α) a = α * S.expReward a := by
  rw [← S.linearWage_toModel F, payment_linearWage]
  exact congrArg (α * ·) (hF a)

/-- Implementation by an affine contract does not depend on the compatible distributions. -/
theorem implements_affineContract_congr {F G : A → StdSimplex ℝ O} (hF : S.Compatible F)
    (hG : S.Compatible G) (α₀ α₁ : ℝ) (a : A) :
    Implements (S.toModel F) (S.affineContract α₀ α₁) a ↔
      Implements (S.toModel G) (S.affineContract α₀ α₁) a :=
  implements_congr (M := S.toModel F) (M' := S.toModel G) (fun _ => rfl)
    (fun b => (hF b).trans (hG b).symm)
    (fun b => (payment_affineContract hF α₀ α₁ b).trans (payment_affineContract hG α₀ α₁ b).symm) a

/-- The payoff of an affine contract does not depend on the compatible distributions. -/
theorem payoff_affineContract_congr {F G : A → StdSimplex ℝ O} (hF : S.Compatible F)
    (hG : S.Compatible G) (α₀ α₁ : ℝ) :
    payoff (S.toModel F) (S.affineContract α₀ α₁) =
      payoff (S.toModel G) (S.affineContract α₀ α₁) :=
  payoff_congr (M := S.toModel F) (M' := S.toModel G) (fun _ => rfl)
    (fun b => (hF b).trans (hG b).symm)
    (fun b => (payment_affineContract hF α₀ α₁ b).trans (payment_affineContract hG α₀ α₁ b).symm)

/-- Implementation by a linear contract does not depend on the compatible distributions. -/
theorem implements_linearContract_congr {F G : A → StdSimplex ℝ O} (hF : S.Compatible F)
    (hG : S.Compatible G) (α : ℝ) (a : A) :
    Implements (S.toModel F) (S.linearContract α) a ↔
      Implements (S.toModel G) (S.linearContract α) a :=
  implements_congr (M := S.toModel F) (M' := S.toModel G) (fun _ => rfl)
    (fun b => (hF b).trans (hG b).symm)
    (fun b => (payment_linearContract hF α b).trans (payment_linearContract hG α b).symm) a

/-- The payoff of a linear contract does not depend on the compatible distributions. -/
theorem payoff_linearContract_congr {F G : A → StdSimplex ℝ O} (hF : S.Compatible F)
    (hG : S.Compatible G) (α : ℝ) :
    payoff (S.toModel F) (S.linearContract α) = payoff (S.toModel G) (S.linearContract α) :=
  payoff_congr (M := S.toModel F) (M' := S.toModel G) (fun _ => rfl)
    (fun b => (hF b).trans (hG b).symm)
    (fun b => (payment_linearContract hF α b).trans (payment_linearContract hG α b).symm)

/-- An ambiguous setting has an outcome `o₁` of reward `0` and an outcome `oₘ` of largest,
positive reward, which bounds every expected reward. -/
theorem exists_extreme_outcomes (hS : S.IsAmbiguous) :
    ∃ o₁ oₘ, S.reward o₁ = 0 ∧ 0 < S.reward oₘ ∧ (∀ o, S.reward o ≤ S.reward oₘ) ∧
      ∀ a, S.expReward a ≤ S.reward oₘ := by
  obtain ⟨hcard, hr, hinj, ⟨F, hF⟩, -, ⟨o₁, ho₁⟩⟩ := hS
  obtain ⟨oₘ, -, hm⟩ := Finset.exists_max_image Finset.univ S.reward ⟨o₁, Finset.mem_univ _⟩
  obtain ⟨o, ho⟩ := Fintype.exists_ne_of_one_lt_card (by omega) o₁
  have hpos : 0 < S.reward o :=
    (hr o).lt_of_ne fun h => ho (hinj (h.symm.trans ho₁.symm))
  refine ⟨o₁, oₘ, ho₁, hpos.trans_le (hm o (Finset.mem_univ _)),
    fun o => hm o (Finset.mem_univ _), fun a => ?_⟩
  rw [← hF a]
  exact expectedUtility_le_of_forall_le (fun o => hm o (Finset.mem_univ _)) (F a)

end AmbiguousSetting

/-! ## Likelihood ratios and first-order dominance -/

section Order

variable [LinearOrder O]

/-- With `k` the top outcome, MLR gives `f_j g_k ≤ f_k g_j` for every `j`. -/
theorem LikelihoodRatioMonotone.mul_le_of_isTop {f g : O → ℝ} (h : LikelihoodRatioMonotone f g)
    {k : O} (hk : IsTop k) (j : O) : f j * g k ≤ f k * g j := by
  rcases (hk j).lt_or_eq with hjk | rfl
  · exact h j k hjk
  · exact le_rfl

variable [Fintype O]

/-- If `F` has an increasing likelihood ratio over `G` and `G` charges the top outcome, so does
`F`. -/
theorem LikelihoodRatioMonotone.weights_top_pos {F G : StdSimplex ℝ O}
    (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
    (hG : 0 < G.weights k) : 0 < F.weights k := by
  refine (F.weights_nonneg k).lt_of_ne fun hF => ?_
  have hzero : ∀ j, F.weights j = 0 := fun j => by
    have hj := h.mul_le_of_isTop hk j
    rw [← hF, zero_mul] at hj
    exact le_antisymm (nonpos_of_mul_nonpos_left hj hG) (F.weights_nonneg j)
  have htot := F.total_of_fintype
  simp [hzero] at htot

/-- If `F` has an increasing likelihood ratio over `G`, and both put the same positive weight on
the top outcome, then `F = G` (as weights). -/
theorem LikelihoodRatioMonotone.eq_of_weights_top_eq {F G : StdSimplex ℝ O}
    (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
    (hpos : 0 < F.weights k) (heq : G.weights k = F.weights k) :
    ∀ j, F.weights j = G.weights j := by
  have hterm : ∀ j ∈ Finset.univ,
      0 ≤ F.weights k * G.weights j - F.weights j * G.weights k :=
    fun j _ => sub_nonneg.2 (h.mul_le_of_isTop hk j)
  have hsum : ∑ j, (F.weights k * G.weights j - F.weights j * G.weights k) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, G.total_of_fintype,
      F.total_of_fintype, heq]
    ring
  intro j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum j (Finset.mem_univ _)
  rw [heq] at hj
  have hmul : F.weights k * (G.weights j - F.weights j) = 0 := by linear_combination hj
  rcases mul_eq_zero.1 hmul with h0 | h0
  · exact absurd h0 hpos.ne'
  · linarith

/-- First-order dominance compares the masses of the top outcome. -/
theorem FirstOrderDominates.apply_top {f g : O → ℝ} (h : FirstOrderDominates f g) {k : O}
    (hk : IsTop k) : g k ≤ f k := by
  have hset : (Finset.univ.filter fun j => k ≤ j) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => le_antisymm (hk j) hj, fun hj => hj ▸ le_rfl⟩
  have := h k
  rwa [hset, Finset.sum_singleton, Finset.sum_singleton] at this

end Order

end LinearContractTheory
