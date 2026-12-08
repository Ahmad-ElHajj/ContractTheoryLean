/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Lemma7

/-!
# Port of DRT Lemma 7

Source: DRT Lemma 7 (PORTING #44, group G2); with the variant `port_lemma7_a_strict` (fix pass 2,
not in DRT).
Blueprint: `blueprint/curved/PortLemma7.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma7_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_lemma7_a_strict`: true (likely) (companion/variant table; auditors' analysis).
* `port_lemma7_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortLemma7

/-! ### Copies of facts from `CurvedContracts.DefinitionTests`

`DefinitionTests` cannot be imported from a `Results` file, so the few facts used here are
restated (privately) with the same proofs. -/

private theorem curvedTransform_strictMono (lam : ℝ) : StrictMono (curvedTransform lam) := by
  intro y y' hyy'
  rcases lt_trichotomy lam 0 with h | h | h
  · simp only [curvedTransform, h.ne, ↓reduceIte]
    rw [div_lt_div_right_of_neg h]
    have : Real.exp (lam * y') < Real.exp (lam * y) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left hyy' h)
    linarith
  · subst h; simpa [curvedTransform] using hyy'
  · simp only [curvedTransform, h.ne', ↓reduceIte]
    rw [div_lt_div_iff_of_pos_right h]
    have : Real.exp (lam * y) < Real.exp (lam * y') :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hyy' h)
    linarith

private theorem curvedTransform_nonneg {lam y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  have h0 : curvedTransform lam 0 = 0 := by by_cases h : lam = 0 <;> simp [curvedTransform, h]
  simpa [h0] using (curvedTransform_strictMono lam).monotone hy

private theorem limitedLiability_curvedWage {A O : Type*} (M : Model A O) {α : ℝ} (lam : ℝ)
    (hα : 0 ≤ α) (hr : ∀ j, 0 ≤ M.reward j) : Model.LimitedLiability (curvedWage M α lam) :=
  fun j => mul_nonneg hα (curvedTransform_nonneg (hr j))

private theorem payment_curvedWage {A O : Type*} [Fintype O] (M : Model A O) (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a := by
  simp only [Model.payment, expectedUtility, curvedWage, expTransfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem agentUtility_curvedWage {A O : Type*} [Fintype O] (M : Model A O) (α lam : ℝ)
    (a : A) : M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage]

/-! ### Private copies of the top-limit lemmas of `MlrpGap`

`CurvedContracts.MlrpGap` has the public versions; they are duplicated here so that this file
does not depend on `MlrpGap`. -/

/-- The scaled transfer `λ e^{−λ x_ℓ} Φ_b(λ)` tends to `F_{b,ℓ}` when `ℓ` is the unique top
outcome and `x_ℓ > 0`. -/
private theorem tendsto_scaled_expTransfer {A O : Type*} [Fintype O] (M : Model A O) {ℓ : O}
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
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hℓpos))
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


/-- **Top-limit approximation.** If `ℓ` is the unique top outcome (`x_ℓ > 0`), `a` puts more mass
on `ℓ` than every rival, and `V ≥ (c_a − c_b) F_{a,ℓ}/(F_{a,ℓ} − F_{b,ℓ})` for every rival `b`,
then for every `η > 0` some curved contract makes `a` a best response at expected payment
`V + η`. -/
private theorem exists_bestResponse_curvedWage_payment_eq {A O : Type*} [Finite A] [Fintype O]
    {M : Model A O} {a : A} {ℓ : O}
    (hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ) (hℓpos : 0 < M.reward ℓ)
    (hapos : 0 < (M.law a).weights ℓ)
    {V : ℝ} (hV0 : 0 ≤ V)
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
  · rw [agentUtility_curvedWage, agentUtility_curvedWage]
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
the top outcome unless the laws coincide. -/
private theorem weights_top_lt {O : Type*} [Fintype O] [LinearOrder O] {F G : StdSimplex ℝ O}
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

/-! ### Witness T (tied top rewards)

Outcomes `x = (0, 1, 1)`; action `0` has law `(1/2, 1/4, 1/4)` and cost `0`, action `1` has law
`(1/4, 1/4, 1/2)` and cost `1/20`. Rewards are `Monotone` but not `StrictMono`. Curved contracts
pay `β = α φ_λ(1)` on both top outcomes, so making action `1` a best response needs `β ≥ 1/5` and
costs `(3/4) β ≥ 3/20`, while the top-only bonus `(0, 0, 1/5)` implements it at payment `1/10`. -/

/-- The outcome distributions of witness T. -/
noncomputable def TWeights : Fin 2 → Fin 3 → ℝ := ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]

theorem TWeights_nonneg (i : Fin 2) (o : Fin 3) : 0 ≤ TWeights i o := by
  fin_cases i <;> fin_cases o <;> norm_num [TWeights]

theorem TWeights_sum (i : Fin 2) : ∑ o, TWeights i o = 1 := by
  fin_cases i <;> simp [TWeights, Fin.sum_univ_three] <;> norm_num

/-- **Witness T**: rewards `(0, 1, 1)`, laws `(1/2, 1/4, 1/4)` and `(1/4, 1/4, 1/2)`, costs
`(0, 1/20)`. -/
noncomputable def TModel : Model (Fin 2) (Fin 3) where
  law i := simplexOfFun (TWeights i) (TWeights_nonneg i) (TWeights_sum i)
  cost := ![0, 1 / 20]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 1, 1]

theorem TModel_reward : TModel.reward = ![0, 1, 1] := rfl
theorem TModel_cost : TModel.cost = ![0, 1 / 20] := rfl

theorem TModel_weights (i : Fin 2) (o : Fin 3) : (TModel.law i).weights o = TWeights i o :=
  simplexOfFun_weights (TWeights i) (TWeights_nonneg i) (TWeights_sum i) o

theorem payment_TModel_zero (t : Fin 3 → ℝ) :
    TModel.payment t 0 = t 0 / 2 + t 1 / 4 + t 2 / 4 := by
  simp only [Model.payment, TModel, expectedUtility_simplexOfFun, Fin.sum_univ_three, TWeights]
  simp
  ring

theorem payment_TModel_one (t : Fin 3 → ℝ) :
    TModel.payment t 1 = t 0 / 4 + t 1 / 4 + t 2 / 2 := by
  simp only [Model.payment, TModel, expectedUtility_simplexOfFun, Fin.sum_univ_three, TWeights]
  simp
  ring

theorem expReward_TModel_zero : expReward TModel 0 = 1 / 2 := by
  rw [expReward, payment_TModel_zero]; simp [TModel_reward]; norm_num

theorem expReward_TModel_one : expReward TModel 1 = 3 / 4 := by
  rw [expReward, payment_TModel_one]; simp [TModel_reward]; norm_num

theorem expReward_TModel (i : Fin 2) : expReward TModel i = ![1 / 2, 3 / 4] i := by
  fin_cases i
  · simpa using expReward_TModel_zero
  · simpa using expReward_TModel_one

theorem isOrderedSetting_TModel : IsOrderedSetting TModel := by
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [TModel_reward]
  · intro a b hab
    simp only [expReward_TModel] at hab
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num at hab)
  · intro a b hab
    simp only [expReward_TModel] at hab
    fin_cases a <;> fin_cases b <;> first | (norm_num at hab; done) | norm_num [TModel_cost]
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> norm_num [expReward_TModel, TModel_cost]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · norm_num [expReward_TModel, TModel_cost] at h1
      · rfl
  · exact ⟨0, by simp [TModel_cost]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | (norm_num at hij; done) | norm_num [TModel_reward]
  · intro j
    refine ⟨0, ?_⟩
    rw [TModel_weights]
    fin_cases j <;> norm_num [TWeights]

theorem mlrp_TModel : MLRP TModel := by
  intro a a' hc j j' hjj'
  simp only [TModel_weights]
  fin_cases a <;> fin_cases a' <;> norm_num [TModel_cost] at hc
  fin_cases j <;> fin_cases j' <;> first | (norm_num at hjj'; done) | norm_num [TWeights]

/-- Curved contracts on witness T pay `β = α φ_λ(1)` on both top outcomes and `0` at the bottom. -/
theorem curvedWage_TModel (α lam : ℝ) :
    curvedWage TModel α lam = ![0, α * curvedTransform lam 1, α * curvedTransform lam 1] := by
  funext o
  fin_cases o <;> simp [curvedWage, TModel_reward, curvedTransform]

theorem payment_curvedWage_TModel_one (α lam : ℝ) :
    TModel.payment (curvedWage TModel α lam) 1 = 3 / 4 * (α * curvedTransform lam 1) := by
  rw [payment_TModel_one, curvedWage_TModel]
  simp
  ring

/-- Action `1` of witness T is a best response to the curved contract `(α, λ)` iff
`α φ_λ(1) ≥ 1/5`. -/
theorem bestResponse_curvedWage_TModel_one_iff (α lam : ℝ) :
    TModel.BestResponse (curvedWage TModel α lam) 1 ↔ 1 / 5 ≤ α * curvedTransform lam 1 := by
  have h0 : TModel.payment (curvedWage TModel α lam) 0 = 1 / 2 * (α * curvedTransform lam 1) := by
    rw [payment_TModel_zero, curvedWage_TModel]
    simp
    ring
  constructor
  · intro h
    have := h 0
    simp only [Model.agentUtility, h0, payment_curvedWage_TModel_one, TModel_cost] at this
    norm_num at this
    linarith
  · intro h j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Model.agentUtility, h0, payment_curvedWage_TModel_one, TModel_cost]
      norm_num
      linarith
    · exact le_rfl

/-! ### Witness X2 (DRT Example 2)

Ported from auditor C's scratch `AuditC.port_lemma7_b_false`. -/

/-- DRT Example 2: `x = (1, 3)`, action `i` leads to outcome `i`, `c = (0, 4/3)`. -/
noncomputable def X2M : Model (Fin 2) (Fin 2) where
  law i := StdSimplex.single i
  cost := ![0, 4/3]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![1, 3]

theorem X2M_reward : X2M.reward = ![1, 3] := rfl
theorem X2M_cost : X2M.cost = ![0, 4/3] := rfl

theorem payment_X2M (w : Fin 2 → ℝ) (a : Fin 2) : X2M.payment w a = w a := by
  simp [Model.payment, X2M, expectedUtility_single]

theorem expReward_X2M (a : Fin 2) : expReward X2M a = ![1, 3] a := by
  simp [expReward, payment_X2M, X2M_reward]

theorem curvedTransform_one_pos (lam : ℝ) : 0 < curvedTransform lam 1 := by
  unfold curvedTransform
  split_ifs with h
  · norm_num
  · rcases lt_or_gt_of_ne h with hl | hl
    · exact div_pos_of_neg_of_neg (by rw [mul_one]; linarith [Real.exp_lt_one_iff.mpr hl]) hl
    · exact div_pos (by rw [mul_one]; linarith [Real.one_lt_exp_iff.mpr hl]) hl

theorem X2M_ordered : IsOrderedSetting X2M := by
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [X2M_reward]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [expReward_X2M]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [expReward_X2M, X2M_cost]
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> norm_num [expReward_X2M, X2M_cost]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [expReward_X2M, X2M_cost] at h1; norm_num at h1
      · rfl
  · exact ⟨0, by simp [X2M_cost]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [X2M_reward]
  · intro j; exact ⟨j, by simp [X2M]⟩

theorem X2M_mlrp : MLRP X2M := by
  intro a a' hc j j' hjj'
  fin_cases a <;> fin_cases a' <;> fin_cases j <;> fin_cases j' <;> simp_all [X2M]
  norm_num at hc

end PortLemma7

-- EXPECTED FALSE: witness T (PORTING §4; tied top rewards, which `IsOrderedSetting` allows): the
-- minimum payment is `1/10`, the curved infimum `3/20`. (Likely true under
-- `StrictMono M.reward`: that variant is `port_lemma7_a_strict`.)
/-- **Port of DRT Lemma 7 (sup over λ; infimum).** (PORTING #44(a); orchestrator decisions 5
and 8.) Under MLRP, if the highest-cost action `a` is implementable, curved contracts reach its
minimum payment in the limit: the infimum of the payments of the curved contracts (`α ≥ 0`, any
`λ`) that make `a` a best response with participation equals the payment of a min-pay contract
for `a`. (The infimum is written directly, not via `minCurvedPayment`.) -/
def port_lemma7_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ t, M.IsMinPay 0 t a ∧
          sInf {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
            (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
              M.Participates 0 (curvedWage M α lam) a)} = M.payment t a

theorem port_lemma7_a_verdict : ¬ port_lemma7_a := by
  intro h
  -- the top-only bonus `(0, 0, 1/5)` implements action `1` at payment `1/10`
  have hpay₀ : PortLemma7.TModel.payment (Pi.single 2 (1 / 5)) 1 = 1 / 10 := by
    rw [PortLemma7.payment_TModel_one]; simp; norm_num
  have hLL₀ : Model.LimitedLiability (Pi.single (2 : Fin 3) (1 / 5 : ℝ)) := by
    intro o; fin_cases o <;> simp
  have hBR₀ : PortLemma7.TModel.BestResponse (Pi.single (2 : Fin 3) (1 / 5 : ℝ)) 1 := by
    intro j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Model.agentUtility, PortLemma7.payment_TModel_zero,
        PortLemma7.payment_TModel_one, PortLemma7.TModel_cost]
      simp
      norm_num
    · exact le_rfl
  have hIR₀ : PortLemma7.TModel.Participates 0 (Pi.single (2 : Fin 3) (1 / 5 : ℝ)) 1 := by
    simp only [Model.Participates, Model.agentUtility, hpay₀, PortLemma7.TModel_cost]
    norm_num
  obtain ⟨t, hmin, hinf⟩ := h PortLemma7.TModel PortLemma7.isOrderedSetting_TModel
    PortLemma7.mlrp_TModel 1 (by intro b; fin_cases b <;> norm_num [PortLemma7.TModel_cost])
    ⟨_, hLL₀, hBR₀⟩
  have hle : PortLemma7.TModel.payment t 1 ≤ 1 / 10 := hpay₀ ▸ hmin.2 _ hLL₀ hBR₀ hIR₀
  -- every curved contract making `1` a best response pays at least `3/20`
  have hge : 3 / 20 ≤ sInf {PortLemma7.TModel.payment (curvedWage PortLemma7.TModel α lam) 1 |
      (α : ℝ) (lam : ℝ)
      (_ : 0 ≤ α ∧ PortLemma7.TModel.BestResponse (curvedWage PortLemma7.TModel α lam) 1 ∧
        PortLemma7.TModel.Participates 0 (curvedWage PortLemma7.TModel α lam) 1)} := by
    refine le_csInf ⟨_, 1 / 5, 0, ⟨by norm_num, ?_, ?_⟩, rfl⟩ ?_
    · rw [PortLemma7.bestResponse_curvedWage_TModel_one_iff]
      simp [curvedTransform]
    · simp only [Model.Participates, Model.agentUtility,
        PortLemma7.payment_curvedWage_TModel_one, PortLemma7.TModel_cost]
      simp [curvedTransform]
      norm_num
    · rintro _ ⟨α, lam, ⟨-, hbr, -⟩, rfl⟩
      rw [PortLemma7.bestResponse_curvedWage_TModel_one_iff] at hbr
      rw [PortLemma7.payment_curvedWage_TModel_one]
      linarith
  rw [hinf] at hge
  linarith

/-- **Variant of port `port_lemma7_a`; not in DRT.** As `port_lemma7_a`, plus
`StrictMono M.reward` (`IsOrderedSetting` gives only `Monotone M.reward`). It excludes the
counterexample of auditors C and E (round 1, witness T): tied top rewards `x = (0, 1, 1)`, where
curved contracts must pay equally on the two top outcomes (minimum payment `1/10`, curved
infimum `3/20`). -/
def port_lemma7_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ t, M.IsMinPay 0 t a ∧
          sInf {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
            (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
              M.Participates 0 (curvedWage M α lam) a)} = M.payment t a

theorem port_lemma7_a_strict_verdict : port_lemma7_a_strict := by
  intro A O _ _ _ M hM hstrict hmlrp a htop ha
  obtain ⟨⟨hr, hA1, -, z, hz⟩, -, hreach⟩ := hM
  have hO : Nonempty O := (M.law a).nonempty
  obtain ⟨ℓ, hℓmax⟩ := Finite.exists_max (id : O → O)
  have hℓtop : IsTop ℓ := hℓmax
  have hinj := hA1.cost_injective
  have hlower : ∀ b, b ≠ a → M.cost b < M.cost a := fun b hb =>
    lt_of_le_of_ne (htop b) (fun h => hb (hinj h))
  have hpos : (∃ b, M.cost b < M.cost a) → 0 < (M.law a).weights ℓ := by
    intro _
    obtain ⟨a', ha'⟩ := hreach ℓ
    by_cases h : a' = a
    · exact h ▸ ha'
    · exact Lemma7.weights_top_pos (hmlrp a' a (hlower a' h)) hℓtop ha'
  obtain ⟨w, hw, hbr⟩ := ha
  obtain ⟨v, hv, hriv, hmin, -⟩ := Lemma7.exists_topOnly_lowerIC hℓtop
    (fun b hb => hmlrp b a hb) hpos ⟨w, hw, fun b _ => hbr b⟩
  have hLL : Model.LimitedLiability (Pi.single ℓ v : O → ℝ) := fun o => by
    by_cases ho : o = ℓ
    · subst ho; simp [hv]
    · simp [ho]
  have hBR : M.BestResponse (Pi.single ℓ v) a := by
    intro b
    by_cases hb : b = a
    · rw [hb]
    · exact hriv b (hlower b hb)
  have hpayt : M.payment (Pi.single ℓ v) a = (M.law a).weights ℓ * v :=
    Lemma7.payment_single M ℓ v a
  refine ⟨Pi.single ℓ v, ⟨⟨hLL, hBR, M.participates_of_zero_cost hLL hz hBR⟩,
    fun t ht htb _ => ?_⟩, ?_⟩
  · rw [hpayt]; exact hmin t ht fun b _ => htb b
  rw [hpayt]
  set V := (M.law a).weights ℓ * v with hVdef
  set S := {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
    (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
      M.Participates 0 (curvedWage M α lam) a)} with hS
  have hlb : ∀ s ∈ S, V ≤ s := by
    rintro _ ⟨α, lam, ⟨hα, hb, -⟩, rfl⟩
    exact hmin _ (PortLemma7.limitedLiability_curvedWage M lam hα hr) fun b _ => hb b
  have hV0 : 0 ≤ V := by
    have := hmin w hw fun b _ => hbr b
    exact mul_nonneg ((M.law a).nonneg ℓ) hv
  -- elements `≤ V + η`
  have hmem : ∀ η, 0 < η → ∃ s ∈ S, s ≤ V + η := by
    intro η hη
    by_cases hriv' : ∃ b, b ≠ a
    · obtain ⟨b₀, hb₀⟩ := hriv'
      have hpos' := hpos ⟨b₀, hlower b₀ hb₀⟩
      have hgap : ∀ b, b ≠ a → (M.law b).weights ℓ < (M.law a).weights ℓ := by
        intro b hb
        refine PortLemma7.weights_top_lt (hmlrp b a (hlower b hb)) hℓtop hpos' ?_
        by_contra hall
        push Not at hall
        have : expReward M a = expReward M b := by
          simp only [expReward, Model.payment, expectedUtility, hall]
        exact ((hA1.cost_lt_iff).1 (hlower b hb)).ne' this
      have hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ := fun j hj =>
        hstrict (lt_of_le_of_ne (hℓtop j) hj)
      have hℓpos : 0 < M.reward ℓ := by
        have hz1 : (M.law b₀).weights ℓ < 1 := (hgap b₀ hb₀).trans_le
          (by have := (M.law a).total_of_fintype
              exact this ▸ Finset.single_le_sum (fun j _ => (M.law a).nonneg j)
                (Finset.mem_univ ℓ))
        obtain ⟨j, hj⟩ : ∃ j, j ≠ ℓ := by
          by_contra hno
          push Not at hno
          have := (M.law b₀).total_of_fintype
          rw [Finset.sum_eq_single ℓ (fun j _ hj => absurd (hno j) hj) (by simp)] at this
          linarith
        exact (hr j).trans_lt (hℓ j hj)
      have hV : ∀ b, b ≠ a → (M.cost a - M.cost b) * (M.law a).weights ℓ ≤
          V * ((M.law a).weights ℓ - (M.law b).weights ℓ) := by
        intro b hb
        have h := hriv b (hlower b hb)
        simp only [Model.agentUtility, Lemma7.payment_single] at h
        rw [hVdef]
        nlinarith
      obtain ⟨α, lam, hα, hbrc, hpayc⟩ :=
        PortLemma7.exists_bestResponse_curvedWage_payment_eq hℓ hℓpos hpos' hV0 hV hgap hη
      refine ⟨_, ⟨α, lam, ⟨hα.le, hbrc, M.participates_of_zero_cost
        (PortLemma7.limitedLiability_curvedWage M lam hα.le hr) hz hbrc⟩, rfl⟩, ?_⟩
      rw [PortLemma7.payment_curvedWage, hpayc]
    · push Not at hriv'
      have hza : z = a := hriv' z
      refine ⟨_, ⟨0, 0, ⟨le_rfl, fun j => by rw [hriv' j], ?_⟩, rfl⟩, ?_⟩
      · simp [Model.Participates, PortLemma7.agentUtility_curvedWage, ← hza, hz]
      · rw [PortLemma7.payment_curvedWage]; linarith
  have hne : S.Nonempty := by
    obtain ⟨s, hs, -⟩ := hmem 1 one_pos
    exact ⟨s, hs⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη => ?_) (le_csInf hne hlb)
  obtain ⟨s, hs, hsle⟩ := hmem (η / 2) (by linarith)
  have := csInf_le ⟨V, hlb⟩ hs
  linarith

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): the minimum payment `4/3` for `a₂` is
-- never attained, since curved contracts pay `φ_λ(1) α > 0` at `x = 1`.
/-- **Port of DRT Lemma 7 (sup over λ; attained).** (PORTING #44(b); orchestrator decision 5.)
Under MLRP, if the highest-cost action `a` is implementable, some curved contract (`α ≥ 0`) is a
min-pay contract for `a`. -/
def port_lemma7_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ α lam : ℝ, 0 ≤ α ∧ M.IsMinPay 0 (curvedWage M α lam) a

theorem port_lemma7_b_verdict : ¬ port_lemma7_b := by
  intro h
  have hw : PortLemma7.X2M.WeaklyImplementable 1 := by
    refine ⟨![0, 4/3], ?_, ?_⟩
    · intro o; fin_cases o <;> norm_num
    · intro j; fin_cases j <;>
        simp [Model.agentUtility, PortLemma7.payment_X2M, PortLemma7.X2M_cost]
  obtain ⟨α, lam, hα, hmin⟩ := h PortLemma7.X2M PortLemma7.X2M_ordered PortLemma7.X2M_mlrp 1
    (by intro b; fin_cases b <;> norm_num [PortLemma7.X2M_cost]) hw
  -- best response against action 0
  have hbr := hmin.1.2.1 0
  -- minimality against the contract (0, 4/3)
  have hle := hmin.2 ![0, 4/3] (by intro o; fin_cases o <;> norm_num)
    (by intro j; fin_cases j <;>
      simp [Model.agentUtility, PortLemma7.payment_X2M, PortLemma7.X2M_cost])
    (by simp [Model.Participates, Model.agentUtility, PortLemma7.payment_X2M,
      PortLemma7.X2M_cost])
  simp only [Model.agentUtility, PortLemma7.payment_X2M, curvedWage, PortLemma7.X2M_reward,
    PortLemma7.X2M_cost] at hbr hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbr hle
  have h1 := PortLemma7.curvedTransform_one_pos lam
  -- hbr : α φ(1) - 0 ≤ α φ(3) - 4/3 ;  hle : α φ(3) ≤ 4/3
  rcases hα.lt_or_eq with hpos | hzero
  · nlinarith [mul_pos hpos h1]
  · subst hzero; norm_num at hbr

end CurvedContracts
