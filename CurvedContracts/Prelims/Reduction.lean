/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Proposition3

/-!
# Shared preliminaries: the agent side of curved contracts and the contract API

The curved contract `(α, λ)` on `M` is the linear contract `α` on `G_λ = transformedModel M λ`
(main.tex §4). The agent's problem is the same in both models; the principal's is not (revenue
`R_a` on `M`, `Φ_a(λ)` on `G_λ`). This file collects the API built on that reduction, shared by the
Stage C Results files.

* **Reduction** (`blueprint/curved/Sec4Reduction.md` §2, `R1`–`R19`): the `transformedModel`
  lemmas, the payment, utility and profit of a curved contract, best responses, the curvature
  set `Λ_a` (including the Farkas characterization `notMem_curvatureSet_iff`), the indirect utility
  `agentValue`, the ordered case (`mem_curvatureSet_iff_pairwise`,
  `minCurvedShare_eq_sup_of_strictMono`), and `convexOn_ciSup`.
* **Copied from `DefinitionTests`** (which Results and Prelims files must not import):
  `isLUB_CURat`, `isLUB_CUR`, `ALG_le_CUR`, `CUR_le_OPT`, `CUR_le_MON`, `payoff_le_CUR`,
  `isLeast_minCurvedShare`, `minCurvedPayment_eq`, `curvatureThreshold_coe`,
  `onLowerHullIncreasing_of_mem_curvatureSet`, `limitedLiability_curvedWage`, `expTransfer_nonneg`,
  `expTransfer_eq_zero_iff`, the `OnUpperEnvelopeWelfare` lemmas and the `λ = 0` reductions of the
  port objects.
* **Ports** (bpD): the `minShareCurved` and `IsCurvedImplEnum` APIs, attainment of `CURat`
  (`exists_isGreatest_payoff_curvedWage`), `cost_eq_of_bestResponse_curvedWage`,
  `onUpperEnvelope_lt_of_cost_injective`, `payoff_const_add_le`, and the ambiguous-setting payments.
* **`EqPayment`** (`P-MAX`, `P-EQ1`–`P-EQ4`) and the **shrink** lemmas of `RemSmallMLoss`.
* **Scaling** (`G_k = (k c, F, k x)`) and generic payoff bounds (bpE).

Only trivial facts about `φ_λ` are used; they are proved here as private lemmas, so that this file
does not depend on `CurvedContracts.Prelims.Phi`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology

namespace CurvedContracts

variable {A O : Type*}

/-! ## Private facts about `φ_λ` -/

private theorem phi_zero_left (y : ℝ) : curvedTransform 0 y = y := by
  simp [curvedTransform]

private theorem phi_of_ne {lam : ℝ} (h : lam ≠ 0) (y : ℝ) :
    curvedTransform lam y = (Real.exp (lam * y) - 1) / lam := by
  simp [curvedTransform, h]

private theorem phi_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

private theorem phi_strictMono (lam : ℝ) : StrictMono (curvedTransform lam) := by
  intro y y' hyy'
  rcases lt_trichotomy lam 0 with h | h | h
  · rw [phi_of_ne h.ne, phi_of_ne h.ne, div_lt_div_right_of_neg h]
    have : Real.exp (lam * y') < Real.exp (lam * y) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left hyy' h)
    linarith
  · subst h; simpa [phi_zero_left] using hyy'
  · rw [phi_of_ne h.ne', phi_of_ne h.ne', div_lt_div_iff_of_pos_right h]
    have : Real.exp (lam * y) < Real.exp (lam * y') :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hyy' h)
    linarith

private theorem phi_nonneg {lam y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  simpa [phi_zero_right] using (phi_strictMono lam).monotone hy

/-- `φ_λ(k x) = k φ_{kλ}(x)` for `k ≠ 0`. -/
private theorem phi_mul_left (lam : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    curvedTransform lam (k * x) = k * curvedTransform (k * lam) x := by
  by_cases h : lam = 0
  · subst h; simp [curvedTransform]
  · have hkl : k * lam ≠ 0 := mul_ne_zero hk h
    simp only [curvedTransform, h, hkl, ↓reduceIte]
    rw [show lam * (k * x) = k * lam * x by ring]
    field_simp

/-! ## The reduction `G_λ` (Sec4Reduction `R1`–`R10`) -/

section Transformed

/-- `R1`. -/
theorem transformedModel_law (M : Model A O) (lam : ℝ) : (transformedModel M lam).law = M.law :=
  rfl

/-- `R1`. -/
theorem transformedModel_cost (M : Model A O) (lam : ℝ) :
    (transformedModel M lam).cost = M.cost :=
  rfl

/-- `R1`. -/
theorem transformedModel_reward (M : Model A O) (lam : ℝ) (j : O) :
    (transformedModel M lam).reward j = curvedTransform lam (M.reward j) :=
  rfl

/-- `R2`: the curved contract `(α, λ)` on `M` is the linear contract `α` on `G_λ`. -/
theorem curvedWage_eq_linearWage (M : Model A O) (α lam : ℝ) :
    curvedWage M α lam = linearWage (transformedModel M lam) α :=
  rfl

/-- At `λ = 0` the curved contract is the linear contract. -/
theorem curvedWage_zero (M : Model A O) (α : ℝ) : curvedWage M α 0 = linearWage M α := by
  funext j; simp [curvedWage, linearWage, phi_zero_left]

/-- The curved contract with share `0` is the zero contract. -/
theorem curvedWage_zero_share (M : Model A O) (lam : ℝ) : curvedWage M 0 lam = 0 := by
  funext j; simp [curvedWage]

/-- With nonnegative rewards and `α ≥ 0`, the curved contract has limited liability. -/
theorem limitedLiability_curvedWage (M : Model A O) {α : ℝ} (lam : ℝ) (hα : 0 ≤ α)
    (hr : ∀ j, 0 ≤ M.reward j) : Model.LimitedLiability (curvedWage M α lam) :=
  fun j => mul_nonneg hα (phi_nonneg (hr j))

/-- With rewards increasing in the outcome order and `α ≥ 0`, the curved contract is monotone. -/
theorem monotone_curvedWage [Preorder O] (M : Model A O) {α : ℝ} (lam : ℝ) (hα : 0 ≤ α)
    (hm : Monotone M.reward) : Monotone (curvedWage M α lam) :=
  fun _ _ hjj' => mul_le_mul_of_nonneg_left ((phi_strictMono lam).monotone (hm hjj')) hα

/-- `R10`: with nonnegative rewards, `G_λ` has nonnegative rewards. -/
theorem reward_nonneg_transformedModel (M : Model A O) (lam : ℝ) (hr : ∀ j, 0 ≤ M.reward j)
    (j : O) : 0 ≤ (transformedModel M lam).reward j :=
  phi_nonneg (hr j)

variable [Fintype O] (M : Model A O) (lam : ℝ)

/-- `R3`. -/
theorem payment_transformedModel (t : O → ℝ) (a : A) :
    (transformedModel M lam).payment t a = M.payment t a :=
  rfl

/-- `R3`. -/
theorem agentUtility_transformedModel (t : O → ℝ) (a : A) :
    (transformedModel M lam).agentUtility t a = M.agentUtility t a :=
  rfl

/-- `R4`. -/
theorem bestResponse_transformedModel_iff {t : O → ℝ} {a : A} :
    (transformedModel M lam).BestResponse t a ↔ M.BestResponse t a :=
  Iff.rfl

/-- `R4`. -/
theorem participates_transformedModel_iff {u : ℝ} {t : O → ℝ} {a : A} :
    (transformedModel M lam).Participates u t a ↔ M.Participates u t a :=
  Iff.rfl

/-- `R4`. -/
theorem strictlyImplements_transformedModel_iff {t : O → ℝ} {a : A} :
    (transformedModel M lam).StrictlyImplements t a ↔ M.StrictlyImplements t a :=
  Iff.rfl

/-- `R5`: the expected reward on `G_λ` is `Φ(λ)`. -/
theorem expReward_transformedModel (a : A) :
    expReward (transformedModel M lam) a = expTransfer M lam a :=
  rfl

end Transformed

/-! ## Payment, utility and profit of a curved contract (`R6`, `R7`) -/

section Transfer

variable [Fintype O] (M : Model A O)

/-- `R6`: the curved contract pays `α Φ_a(λ)` in expectation at `a`. -/
theorem payment_curvedWage (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a := by
  simp only [Model.payment, expectedUtility, curvedWage, expTransfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `R6`. -/
theorem agentUtility_curvedWage (α lam : ℝ) (a : A) :
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage]

/-- `R6`: the principal's profit is `R_a − α Φ_a(λ)` (not `(1 − α) Φ_a(λ)`, its value on `G_λ`). -/
theorem profit_curvedWage (α lam : ℝ) (a : A) :
    M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a := by
  rw [Model.profit, payment_curvedWage, expReward]

/-- The affine-curved contract pays `α₀ + α₁ Φ_a(λ)` in expectation at `a`. -/
theorem payment_affineCurvedWage (α₀ α₁ lam : ℝ) (a : A) :
    M.payment (affineCurvedWage M α₀ α₁ lam) a = α₀ + α₁ * expTransfer M lam a := by
  have h := payment_const_add M α₀ (curvedWage M α₁ lam) a
  rw [payment_curvedWage] at h
  exact h

/-- `Φ_a(0) = R_a`. -/
theorem expTransfer_zero (a : A) : expTransfer M 0 a = expReward M a := by
  simp [expTransfer, expReward, phi_zero_left]

/-- `F1`: with nonnegative rewards, `Φ_a(λ) ≥ 0`. -/
theorem expTransfer_nonneg (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) (a : A) :
    0 ≤ expTransfer M lam a :=
  Finset.sum_nonneg fun j _ => mul_nonneg ((M.law a).nonneg j) (phi_nonneg (hr j))

private theorem payment_eq_zero_iff' {f : O → ℝ} (hf : ∀ j, 0 ≤ f j) (a : A) :
    M.payment f a = 0 ↔ ∀ j, (M.law a).weights j = 0 ∨ f j = 0 := by
  simp only [Model.payment, expectedUtility]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg ((M.law a).nonneg j) (hf j)]
  simp [mul_eq_zero]

/-- `F2`: with nonnegative rewards, `Φ_a(λ) = 0 ↔ R_a = 0`, for every `λ`. -/
theorem expTransfer_eq_zero_iff (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) (a : A) :
    expTransfer M lam a = 0 ↔ expReward M a = 0 := by
  rw [expTransfer, expReward, payment_eq_zero_iff' M (fun j => phi_nonneg (hr j)),
    payment_eq_zero_iff' M hr]
  simp only [(phi_strictMono lam).injective.eq_iff' (phi_zero_right lam)]

/-- `R7`: best responses to a curved contract are maximizers of the lines `α Φ_b(λ) − c_b`. -/
theorem bestResponse_curvedWage_iff (lam : ℝ) {α : ℝ} {a : A} :
    M.BestResponse (curvedWage M α lam) a ↔
      ∀ b, α * expTransfer M lam b - M.cost b ≤ α * expTransfer M lam a - M.cost a := by
  simp only [Model.BestResponse, agentUtility_curvedWage]

/-- Best responses to the same curvature (any shares) with equal `Φ` have equal costs. -/
theorem cost_eq_of_bestResponse_curvedWage {M : Model A O} {lam α β : ℝ} {a b : A}
    (ha : M.BestResponse (curvedWage M α lam) a) (hb : M.BestResponse (curvedWage M β lam) b)
    (hΦ : expTransfer M lam a = expTransfer M lam b) : M.cost a = M.cost b := by
  have h1 := ha b
  have h2 := hb a
  rw [agentUtility_curvedWage, agentUtility_curvedWage, hΦ] at h1 h2
  linarith

/-- `R9` (Stage B's `expReward_le_of_bestResponse_linearWage` on `G_λ`): best responses move up
in `Φ(λ)` as the share increases. -/
theorem expTransfer_le_of_bestResponse_curvedWage {M : Model A O} {lam α α' : ℝ} (h : α < α')
    {a a' : A} (ha : M.BestResponse (curvedWage M α lam) a)
    (ha' : M.BestResponse (curvedWage M α' lam) a') :
    expTransfer M lam a ≤ expTransfer M lam a' :=
  expReward_le_of_bestResponse_linearWage (M := transformedModel M lam) h ha ha'

/-- `R12`: `Implements` of the curved contract `(α, λ)` is exactly the welfare-tie-break upper
envelope with slopes `Φ(λ)`, for every `α`, `λ`, with no hypothesis on the setting. -/
theorem implements_curvedWage_iff_onUpperEnvelopeWelfare (α lam : ℝ) (a : A) :
    Implements M (curvedWage M α lam) a ↔
      OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a := by
  simp only [Implements, Model.Selected, Model.BestResponse, Model.Participates,
    agentUtility_curvedWage, profit_curvedWage, OnUpperEnvelopeWelfare]
  constructor
  · rintro ⟨⟨hbr, hsel⟩, hpart⟩
    refine ⟨hpart, hbr, fun b hb => ?_⟩
    have := hsel b fun j => (hbr j).trans hb.ge
    linarith
  · rintro ⟨hpart, hbr, htie⟩
    refine ⟨⟨hbr, fun b hb => ?_⟩, hpart⟩
    have heq := le_antisymm (hbr b) (hb a)
    have := htie b heq
    linarith

/-- At `λ = 0`: the principal's tie-break among linear best responses. -/
theorem implements_linearWage_iff_onUpperEnvelopeWelfare (α : ℝ) (a : A) :
    Implements M (linearWage M α) a ↔
      OnUpperEnvelopeWelfare (expReward M) (expReward M) M.cost α a := by
  have := implements_curvedWage_iff_onUpperEnvelopeWelfare M α 0 a
  rwa [curvedWage_zero, show expTransfer M 0 = expReward M from funext (expTransfer_zero M)]
    at this

/-- At `λ = 0` and `α < 1`: `OnUpperEnvelopeWelfare` with `Φ(0)` is DRT's `OnUpperEnvelope`. -/
theorem onUpperEnvelopeWelfare_zero_iff {α : ℝ} (hα : α < 1) (a : A) :
    OnUpperEnvelopeWelfare (expTransfer M 0) (expReward M) M.cost α a ↔
      OnUpperEnvelope (expReward M) M.cost α a := by
  rw [show expTransfer M 0 = expReward M from funext (expTransfer_zero M)]
  unfold OnUpperEnvelopeWelfare OnUpperEnvelope
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun b => imp_congr_right fun h => ?_
  have key : (expReward M b - M.cost b) - (expReward M a - M.cost a) =
      (1 - α) * (expReward M b - expReward M a) := by linear_combination h
  have h1 : 0 < 1 - α := sub_pos.2 hα
  constructor
  · intro h'
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos h1 (sub_pos.2 hlt)]
  · intro h'
    nlinarith [mul_nonneg h1.le (sub_nonneg.2 h')]

end Transfer

/-! ## `OnUpperEnvelopeWelfare` (generic) -/

section Envelope

/-- For `α < 1`, with slopes equal to revenues (DRT, i.e. `λ = 0`), the welfare tie-break is DRT's
highest-`R` tie-break: at a tie, `W_b − W_a = (1 − α)(R_b − R_a)`. -/
theorem onUpperEnvelopeWelfare_iff_onUpperEnvelope {R c : A → ℝ} {α : ℝ} (hα : α < 1) (a : A) :
    OnUpperEnvelopeWelfare R R c α a ↔ OnUpperEnvelope R c α a := by
  unfold OnUpperEnvelopeWelfare OnUpperEnvelope
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun b => imp_congr_right fun h => ?_
  have key : (R b - c b) - (R a - c a) = (1 - α) * (R b - R a) := by linear_combination h
  have h1 : 0 < 1 - α := sub_pos.2 hα
  constructor
  · intro h'
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos h1 (sub_pos.2 hlt)]
  · intro h'
    nlinarith [mul_nonneg h1.le (sub_nonneg.2 h')]

/-- At `α = 1` the two tie-breaks agree under A2. -/
theorem onUpperEnvelopeWelfare_one_iff {R c : A → ℝ} (h2 : UniqueWelfareMaximizer R c) (a : A) :
    OnUpperEnvelopeWelfare R R c 1 a ↔ OnUpperEnvelope R c 1 a := by
  unfold OnUpperEnvelopeWelfare OnUpperEnvelope
  refine and_congr_right fun _ => and_congr_right fun henv =>
    forall_congr' fun b => imp_congr_right fun h => ?_
  obtain ⟨w, -, huniq⟩ := h2
  have ha : a = w := huniq a fun a' => by simpa using henv a'
  have hb : b = w := huniq b fun a' => by have := henv a'; simp only [one_mul] at h this; linarith
  rw [ha, hb]
  simp

/-- Lemma 1(b) core (adapted from `Lemma1.onUpperEnvelope_lt`: A1 on `(T, c)` replaced by
injective `c` and `0 ≤ α`): moving up the envelope from `α` to `α' ∈ (α, 1]` strictly raises the
slope and the cost, and weakly raises `T − c`. -/
theorem onUpperEnvelope_lt_of_cost_injective {T c : A → ℝ} (hc : Function.Injective c)
    {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α < α') (hα' : α' ≤ 1) {a a' : A}
    (ha : OnUpperEnvelope T c α a) (ha' : OnUpperEnvelope T c α' a') :
    a' = a ∨ (T a < T a' ∧ c a < c a' ∧ T a - c a ≤ T a' - c a') := by
  by_cases heq : a' = a
  · exact Or.inl heq
  refine Or.inr ?_
  have h₁ := ha.2.1 a'
  have h₂ := ha'.2.1 a
  have hle : T a ≤ T a' := by
    by_contra hlt
    have : 0 < (α' - α) * (T a - T a') := mul_pos (sub_pos.2 hαα') (sub_pos.2 (not_le.1 hlt))
    nlinarith
  have hlt : T a < T a' := by
    refine lt_of_le_of_ne hle fun h => heq (hc ?_).symm
    rw [h] at h₁ h₂
    linarith
  have hcle : c a ≤ c a' := by nlinarith [mul_nonneg hα (sub_nonneg.2 hle)]
  have hcost : c a < c a' := lt_of_le_of_ne hcle fun h => heq (hc h).symm
  refine ⟨hlt, hcost, ?_⟩
  have : α' * (T a' - T a) ≤ 1 * (T a' - T a) :=
    mul_le_mul_of_nonneg_right hα' (sub_nonneg.2 hle)
  linarith

end Envelope

/-! ## The curvature set `Λ_a` (`R8`, `R13`–`R16`) -/

section CurvatureSet

variable [Fintype O] (M : Model A O)

/-- `λ ∈ Λ_a` iff the line `α Φ_a(λ) − c_a` is highest at some `α ≥ 0` (agent side only: no
tie-break, no participation constraint, no cap on `α`). -/
theorem mem_curvatureSet_iff {lam : ℝ} {a : A} :
    lam ∈ curvatureSet M a ↔
      ∃ α : ℝ, 0 ≤ α ∧
        ∀ b, α * expTransfer M lam b - M.cost b ≤ α * expTransfer M lam a - M.cost a := by
  simp only [curvatureSet, Set.mem_ofPred_eq, Model.BestResponse, agentUtility_curvedWage]

/-- At `λ = 0`, `Λ_a` asks for a best response to a *linear* contract (no cap on `α`). -/
theorem zero_mem_curvatureSet_iff {a : A} :
    (0 : ℝ) ∈ curvatureSet M a ↔ ∃ α : ℝ, 0 ≤ α ∧ M.BestResponse (linearWage M α) a := by
  simp only [curvatureSet, Set.mem_ofPred_eq, curvedWage_zero]

/-- Every linearly implementable action is `0`-implementable. -/
theorem zero_mem_curvatureSet_of_mem_linImpl {a : A} (ha : a ∈ linImpl M) :
    (0 : ℝ) ∈ curvatureSet M a := by
  obtain ⟨α, hα, himp⟩ := ha
  exact (zero_mem_curvatureSet_iff M).2 ⟨α, hα.1, himp.1.1⟩

variable (lam : ℝ)

/-- `R8`: `λ`-implementability on `M` is linear implementability on `G_λ`. -/
theorem mem_curvatureSet_iff_zero_mem_transformedModel {a : A} :
    lam ∈ curvatureSet M a ↔ (0 : ℝ) ∈ curvatureSet (transformedModel M lam) a := by
  simp only [curvatureSet, Set.mem_ofPred_eq]
  refine exists_congr fun α => and_congr_right fun _ => ?_
  have : curvedWage (transformedModel M lam) α 0 = curvedWage M α lam := by
    funext j; simp [curvedWage, curvedTransform, transformedModel]
  rw [this]; rfl

/-- `R13`: some action is a best response to every curved contract. -/
theorem exists_bestResponse_curvedWage [Finite A] [Nonempty A] (α : ℝ) :
    ∃ a, M.BestResponse (curvedWage M α lam) a := by
  obtain ⟨a, ha⟩ := M.exists_selected (curvedWage M α lam)
  exact ⟨a, ha.1⟩

/-- `R14`: every line is below the indirect utility `V(α, λ)`. -/
theorem le_agentValue [Finite A] (α : ℝ) (a : A) :
    α * expTransfer M lam a - M.cost a ≤ agentValue M α lam :=
  le_ciSup (f := fun b => α * expTransfer M lam b - M.cost b) (Finite.bddAbove_range _) a

/-- `R14`: the best responses are the actions whose line touches `V(α, λ)`. -/
theorem bestResponse_curvedWage_iff_eq_agentValue [Finite A] [Nonempty A] {α : ℝ} {a : A} :
    M.BestResponse (curvedWage M α lam) a ↔
      α * expTransfer M lam a - M.cost a = agentValue M α lam := by
  rw [bestResponse_curvedWage_iff]
  constructor
  · intro h
    exact le_antisymm (le_agentValue M lam α a) (ciSup_le h)
  · intro h b
    rw [h]
    exact le_agentValue M lam α b

open Classical in
/-- `R15` (main.tex Prop 13(d), the port of DRT Prop 2, hypothesis-free): `λ ∉ Λ_a` iff some
mixture of the rivals has at least `a`'s transfer `Φ_a(λ)` at a strictly lower cost. Proof by
`Proposition3.farkas_of_rowSum_eq_zero` (rows: the rivals and the row `−α ≤ 0`; columns `Fin 2`,
`α = w 0 − w 1`). -/
theorem notMem_curvatureSet_iff [Fintype A] (a : A) :
    lam ∉ curvatureSet M a ↔
      ∃ μ : StdSimplex ℝ {j : A // j ≠ a},
        expTransfer M lam a ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
          expectedUtility (fun j => M.cost j.val) μ < M.cost a := by
  constructor
  · intro hnot
    by_contra hno
    let D : Option {j : A // j ≠ a} → Fin 2 → ℝ := fun r =>
      r.elim ![-1, 1] (fun k => ![expTransfer M lam k.val - expTransfer M lam a,
        -(expTransfer M lam k.val - expTransfer M lam a)])
    let d : Option {j : A // j ≠ a} → ℝ := fun r => r.elim 0 (fun k => M.cost k.val - M.cost a)
    have hD : ∀ r, ∑ o, D r o = 0 := by
      rintro (_ | k) <;> simp [D, Fin.sum_univ_two]
    have H : ∀ y : Option {j : A // j ≠ a} → ℝ, (∀ r, 0 ≤ y r) →
        (∀ o, ∑ r, D r o * y r = 0) → 0 ≤ ∑ r, d r * y r := by
      intro y hy hcol
      by_contra hneg
      push Not at hneg
      set ys : {j : A // j ≠ a} → ℝ := fun k => y (some k) with hys
      have hd : ∑ r, d r * y r = ∑ k, (M.cost k.val - M.cost a) * ys k := by
        rw [Fintype.sum_option]; simp [d, ys]
      have h0 := hcol 0
      rw [Fintype.sum_option] at h0
      simp only [D, Option.elim_none, Option.elim_some, Matrix.cons_val_zero] at h0
      have hΦsum : 0 ≤ ∑ k, (expTransfer M lam k.val - expTransfer M lam a) * ys k := by
        have := hy none; simp only [ys]; linarith
      have hpos : 0 < ∑ k, ys k := by
        rcases (Finset.sum_nonneg fun k _ => hy (some k) : 0 ≤ ∑ k, ys k).lt_or_eq with h | h
        · exact h
        · exfalso
          have hz : ∀ k, ys k = 0 := fun k =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hy (some k))).1 h.symm k
              (Finset.mem_univ _)
          rw [hd] at hneg
          simp [hz] at hneg
      obtain ⟨μ, hμ⟩ := Proposition3.exists_stdSimplex_normalize ys (fun k => hy (some k)) hpos
      refine hno ⟨μ, ?_, ?_⟩
      · rw [hμ, le_div_iff₀ hpos]
        have : ∑ k, (expTransfer M lam k.val - expTransfer M lam a) * ys k =
            ∑ k, ys k * expTransfer M lam k.val - expTransfer M lam a * ∑ k, ys k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
      · rw [hμ, div_lt_iff₀ hpos]
        have : ∑ k, (M.cost k.val - M.cost a) * ys k =
            ∑ k, ys k * M.cost k.val - M.cost a * ∑ k, ys k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
    obtain ⟨w, hw0, hw⟩ := Proposition3.farkas_of_rowSum_eq_zero D d hD H
    apply hnot
    show ∃ α : ℝ, 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a
    refine ⟨w 0 - w 1, ?_, (bestResponse_curvedWage_iff M lam).2 fun b => ?_⟩
    · have := hw none
      simp [D, d, Fin.sum_univ_two] at this
      linarith
    · by_cases hb : b = a
      · rw [hb]
      · have := hw (some ⟨b, hb⟩)
        simp only [D, d, Option.elim_some, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at this
        nlinarith
  · rintro ⟨μ, h1, h2⟩ ⟨α, hα, hbr⟩
    have hb := (bestResponse_curvedWage_iff M lam).1 hbr
    have hle : expectedUtility (fun j : {j : A // j ≠ a} =>
        α * expTransfer M lam j.val - M.cost j.val) μ ≤ α * expTransfer M lam a - M.cost a := by
      apply expectedUtility_le_of_forall_le
      intro j
      exact hb j.val
    have hlin : expectedUtility (fun j : {j : A // j ≠ a} =>
        α * expTransfer M lam j.val - M.cost j.val) μ =
        α * expectedUtility (fun j => expTransfer M lam j.val) μ -
          expectedUtility (fun j => M.cost j.val) μ := by
      simp only [expectedUtility, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have := mul_le_mul_of_nonneg_left h1 hα
    linarith

/-- `R16`: under A1 on `G` (only cost injectivity is used), two `λ`-implementable actions with the
same `Φ(λ)` are equal. -/
theorem eq_of_mem_curvatureSet_of_expTransfer_eq (hM : IsSetting M) {a b : A}
    (ha : lam ∈ curvatureSet M a) (hb : lam ∈ curvatureSet M b)
    (h : expTransfer M lam a = expTransfer M lam b) : a = b := by
  obtain ⟨α, -, hα⟩ := ha
  obtain ⟨β, -, hβ⟩ := hb
  exact hM.noDominatedActions.cost_injective (cost_eq_of_bestResponse_curvedWage hα hβ h)

/-- `λ̄_a = −∞` exactly when `Λ_a = ∅`. -/
theorem curvatureThreshold_eq_bot_iff {a : A} :
    curvatureThreshold M a = ⊥ ↔ curvatureSet M a = ∅ := by
  simp only [curvatureThreshold, sSup_eq_bot, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, EReal.coe_ne_bot, Set.eq_empty_iff_forall_notMem]

omit lam in
theorem le_curvatureThreshold {lam : ℝ} {a : A} (h : lam ∈ curvatureSet M a) :
    (lam : EReal) ≤ curvatureThreshold M a :=
  le_sSup (Set.mem_image_of_mem _ h)

/-- For a nonempty `Λ_a` bounded above, `λ̄_a` is the real supremum (no `EReal` junk). -/
theorem curvatureThreshold_coe {a : A} (hne : (curvatureSet M a).Nonempty)
    (hbdd : BddAbove (curvatureSet M a)) :
    curvatureThreshold M a = ((sSup (curvatureSet M a) : ℝ) : EReal) := by
  refine IsLUB.sSup_eq ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    exact EReal.coe_le_coe_iff.2 (le_csSup hbdd hl)
  · induction b using EReal.rec with
    | bot =>
      obtain ⟨l, hl⟩ := hne
      exact absurd (hb ⟨l, hl, rfl⟩) (by simp)
    | coe r =>
      exact EReal.coe_le_coe_iff.2
        (csSup_le hne fun l hl => EReal.coe_le_coe_iff.1 (hb ⟨l, hl, rfl⟩))
    | top => exact le_top

/-- `λ`-implementability puts `(Φ_a, c_a)` on the increasing part of the lower convex hull. -/
theorem onLowerHullIncreasing_of_mem_curvatureSet {lam : ℝ} {a : A}
    (h : lam ∈ curvatureSet M a) :
    OnLowerHullIncreasing (fun b => (expTransfer M lam b, M.cost b)) a := by
  obtain ⟨α, hα, hbr⟩ := (mem_curvatureSet_iff M).1 h
  intro p hp hp1
  have hsub : convexHull ℝ (Set.range fun b => (expTransfer M lam b, M.cost b)) ⊆
      {q : ℝ × ℝ | α * q.1 - q.2 ≤ α * expTransfer M lam a - M.cost a} := by
    refine convexHull_min ?_ (convex_halfSpace_le ⟨fun x y => ?_, fun c x => ?_⟩ _)
    · rintro _ ⟨b, rfl⟩; exact hbr b
    · simp only [Prod.fst_add, Prod.snd_add]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have := hsub hp
  simp only [Set.mem_ofPred_eq] at this
  nlinarith [mul_le_mul_of_nonneg_left hp1 hα]

end CurvatureSet

/-! ## The implementing share and the minimal payment -/

section MinShare

variable [Fintype O] (M : Model A O)

theorem minCurvedShare_nonneg (lam : ℝ) (a : A) : 0 ≤ minCurvedShare M lam a :=
  Real.sInf_nonneg fun _ h => h.1

theorem isClosed_bestResponseShares (lam : ℝ) (a : A) :
    IsClosed {α : ℝ | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a} := by
  simp only [Model.BestResponse, agentUtility_curvedWage]
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun b => isClosed_le (by fun_prop) (by fun_prop))

/-- On `Λ_a` the infimum `minCurvedShare` is attained: it is the least best-response share. -/
theorem isLeast_minCurvedShare {lam : ℝ} {a : A} (h : lam ∈ curvatureSet M a) :
    IsLeast {α : ℝ | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a} (minCurvedShare M lam a) :=
  ⟨(isClosed_bestResponseShares M lam a).csInf_mem h ⟨0, fun _ h => h.1⟩,
    fun _ hα => csInf_le ⟨0, fun _ h => h.1⟩ hα⟩

/-- With nonnegative rewards, on `Λ_a`, `P_a(λ) = α_min · Φ_a(λ)`. -/
theorem minCurvedPayment_eq (hr : ∀ j, 0 ≤ M.reward j) {lam : ℝ} {a : A}
    (h : lam ∈ curvatureSet M a) :
    minCurvedPayment M lam a = minCurvedShare M lam a * expTransfer M lam a := by
  have hl := isLeast_minCurvedShare M h
  refine IsLeast.csInf_eq ⟨⟨_, hl.1, rfl⟩, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  exact mul_le_mul_of_nonneg_right (hl.2 hα) (expTransfer_nonneg M hr lam a)

/-- `P-EQ4`: an explicit least best-response share computes both `minCurvedShare` and `P_a(λ)`. -/
theorem minCurvedPayment_eq_of_isLeast (hr : ∀ j, 0 ≤ M.reward j) {lam α₀ : ℝ} {a : A}
    (h : IsLeast {α : ℝ | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a} α₀) :
    minCurvedShare M lam a = α₀ ∧ minCurvedPayment M lam a = α₀ * expTransfer M lam a := by
  have hs : minCurvedShare M lam a = α₀ := h.csInf_eq
  refine ⟨hs, ?_⟩
  rw [minCurvedPayment_eq M hr ⟨α₀, h.1⟩, hs]

/-- Off `Λ_a`, both `P_a(λ)` and the implementing share are the junk value `0`. -/
theorem minCurvedPayment_of_notMem {lam : ℝ} {a : A} (h : lam ∉ curvatureSet M a) :
    minCurvedPayment M lam a = 0 ∧ minCurvedShare M lam a = 0 := by
  have h' : ∀ α, ¬ (0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a) :=
    fun α hα => h ⟨α, hα⟩
  constructor
  · have hE : {α * expTransfer M lam a |
        (α : ℝ) (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a)} = (∅ : Set ℝ) :=
      Set.eq_empty_of_forall_notMem (by rintro _ ⟨α, hα, -⟩; exact h' α hα)
    rw [minCurvedPayment, hE, Real.sInf_empty]
  · have hE : {α : ℝ | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a} = ∅ :=
      Set.eq_empty_of_forall_notMem h'
    rw [minCurvedShare, hE, Real.sInf_empty]

theorem curvedUtility_of_notMem {lam : ℝ} {a : A} (h : lam ∉ curvatureSet M a) :
    curvedUtility M lam a = expReward M a := by
  rw [curvedUtility, (minCurvedPayment_of_notMem M h).1, sub_zero]

theorem indiffShareCurved_of_eq {lam : ℝ} {a a' : A}
    (h : expTransfer M lam a = expTransfer M lam a') : indiffShareCurved M lam a a' = 0 := by
  rw [indiffShareCurved, h, sub_self, div_zero]

/-- `UniqueBindingConstraint` makes `i` a best response at `α₀ = α_{k,i}(λ)` and at no smaller
share: `α₀` is the implementing share `minCurvedShare`. -/
theorem UniqueBindingConstraint.minCurvedShare_eq {M : Model A O} {lam : ℝ} {i k : A}
    (h : UniqueBindingConstraint M lam i k) :
    M.BestResponse (curvedWage M (indiffShareCurved M lam k i) lam) i ∧
      lam ∈ curvatureSet M i ∧ minCurvedShare M lam i = indiffShareCurved M lam k i := by
  obtain ⟨hΦ, hc, hj⟩ := h
  set α₀ := indiffShareCurved M lam k i with hα₀
  have hd : 0 < expTransfer M lam i - expTransfer M lam k := sub_pos.2 hΦ
  have htie : α₀ * expTransfer M lam k - M.cost k = α₀ * expTransfer M lam i - M.cost i := by
    rw [hα₀, indiffShareCurved]; field_simp; ring
  have hpos : 0 ≤ α₀ := div_nonneg (sub_nonneg.2 hc.le) hd.le
  have hbr : M.BestResponse (curvedWage M α₀ lam) i := by
    intro j
    rw [agentUtility_curvedWage, agentUtility_curvedWage]
    by_cases hji : j = i
    · rw [hji]
    by_cases hjk : j = k
    · rw [hjk, htie]
    · exact (hj j hji hjk).le
  refine ⟨hbr, ⟨α₀, hpos, hbr⟩, IsLeast.csInf_eq ⟨⟨hpos, hbr⟩, fun α hα => ?_⟩⟩
  refine le_of_not_gt fun hlt => ?_
  have := hα.2 k
  rw [agentUtility_curvedWage, agentUtility_curvedWage] at this
  have : α * (expTransfer M lam i - expTransfer M lam k) <
      α₀ * (expTransfer M lam i - expTransfer M lam k) :=
    mul_lt_mul_of_pos_right hlt hd
  linarith

end MinShare

/-! ## Ordered slopes and costs (`R18`, `R19`) -/

section Ordered

variable [Fintype O]

/-- The share `max_{k < i} (c_i − c_k)/(Φ_i − Φ_k)` makes `i` a best response, under the pairwise
condition of `R18` (ordered slopes and costs). -/
private theorem bestResponse_iSup_of_pairwise {n : ℕ} (M : Model (Fin n) O) (lam : ℝ)
    (hΦ : StrictMono fun i => expTransfer M lam i) (hc : StrictMono M.cost) {i : Fin n}
    (hi : ∃ k, k < i)
    (h : ∀ k l : Fin n, k < i → i < l →
      (expTransfer M lam l - expTransfer M lam i) /
          (expTransfer M lam i - expTransfer M lam k) ≤
        (M.cost l - M.cost i) / (M.cost i - M.cost k)) :
    0 ≤ (⨆ k : {k : Fin n // k < i},
        (M.cost i - M.cost k) / (expTransfer M lam i - expTransfer M lam k)) ∧
      M.BestResponse (curvedWage M (⨆ k : {k : Fin n // k < i},
        (M.cost i - M.cost k) / (expTransfer M lam i - expTransfer M lam k)) lam) i := by
  obtain ⟨k₀, hk₀⟩ := hi
  have : Nonempty {k : Fin n // k < i} := ⟨⟨k₀, hk₀⟩⟩
  set g : {k : Fin n // k < i} → ℝ :=
    fun k => (M.cost i - M.cost k) / (expTransfer M lam i - expTransfer M lam k) with hg
  have hgpos : ∀ k, 0 < g k := fun k =>
    div_pos (sub_pos.2 (hc k.2)) (sub_pos.2 (hΦ k.2))
  have hle : ∀ k, g k ≤ ⨆ k, g k := le_ciSup (Finite.bddAbove_range g)
  obtain ⟨ks, hks⟩ := exists_eq_ciSup_of_finite (f := g)
  refine ⟨(hgpos ⟨k₀, hk₀⟩).le.trans (hle _), (bestResponse_curvedWage_iff M lam).2 fun b => ?_⟩
  rcases lt_trichotomy b i with hb | rfl | hb
  · have h1 := hle ⟨b, hb⟩
    have d : 0 < expTransfer M lam i - expTransfer M lam b := sub_pos.2 (hΦ hb)
    have h2 : g ⟨b, hb⟩ * (expTransfer M lam i - expTransfer M lam b) =
        M.cost i - M.cost b := by
      simp only [hg]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 d.le]
  · exact le_rfl
  · have h1 := h ks b ks.2 hb
    have dk : 0 < expTransfer M lam i - expTransfer M lam ks := sub_pos.2 (hΦ ks.2)
    have ck : 0 < M.cost i - M.cost ks := sub_pos.2 (hc ks.2)
    rw [div_le_div_iff₀ dk ck] at h1
    rw [← hks]
    have key : g ks * (expTransfer M lam b - expTransfer M lam i) ≤ M.cost b - M.cost i := by
      simp only [hg]
      rw [div_mul_eq_mul_div, div_le_iff₀ dk]
      linarith
    linarith

/-- `R18`: with strictly increasing slopes `Φ(λ)` and costs, `λ ∈ Λ_i` iff every triple
`k < i < l` satisfies the cross-ratio condition. -/
theorem mem_curvatureSet_iff_pairwise {n : ℕ} (M : Model (Fin n) O) (lam : ℝ)
    (hΦ : StrictMono fun i => expTransfer M lam i) (hc : StrictMono M.cost) (i : Fin n) :
    lam ∈ curvatureSet M i ↔
      ∀ k l : Fin n, k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) /
            (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k) := by
  constructor
  · intro h k l hki hil
    obtain ⟨α, -, hbr⟩ := (mem_curvatureSet_iff M).1 h
    have h1 := hbr k
    have h2 := hbr l
    have dk : 0 < expTransfer M lam i - expTransfer M lam k := sub_pos.2 (hΦ hki)
    have dl : 0 < expTransfer M lam l - expTransfer M lam i := sub_pos.2 (hΦ hil)
    have ck : 0 < M.cost i - M.cost k := sub_pos.2 (hc hki)
    rw [div_le_div_iff₀ dk ck]
    have e1 : M.cost i - M.cost k ≤ α * (expTransfer M lam i - expTransfer M lam k) := by
      linarith
    have e2 : α * (expTransfer M lam l - expTransfer M lam i) ≤ M.cost l - M.cost i := by
      linarith
    calc (expTransfer M lam l - expTransfer M lam i) * (M.cost i - M.cost k)
        ≤ (expTransfer M lam l - expTransfer M lam i) *
            (α * (expTransfer M lam i - expTransfer M lam k)) :=
          mul_le_mul_of_nonneg_left e1 dl.le
      _ = α * (expTransfer M lam l - expTransfer M lam i) *
            (expTransfer M lam i - expTransfer M lam k) := by ring
      _ ≤ (M.cost l - M.cost i) * (expTransfer M lam i - expTransfer M lam k) :=
          mul_le_mul_of_nonneg_right e2 dk.le
  · intro h
    by_cases hi : ∃ k, k < i
    · obtain ⟨h0, hbr⟩ := bestResponse_iSup_of_pairwise M lam hΦ hc hi h
      exact ⟨_, h0, hbr⟩
    · push Not at hi
      refine ⟨0, le_rfl, (bestResponse_curvedWage_iff M lam).2 fun b => ?_⟩
      simp only [zero_mul, zero_sub, neg_le_neg_iff]
      exact hc.monotone (hi b)

/-- `R19`: under the hypotheses of `R18`, the implementing share is the largest lower crossing
`max_{k < i} (c_i − c_k)/(Φ_i − Φ_k)`. -/
theorem minCurvedShare_eq_sup_of_strictMono {n : ℕ} (M : Model (Fin n) O) (lam : ℝ)
    (hΦ : StrictMono fun i => expTransfer M lam i) (hc : StrictMono M.cost) {i : Fin n}
    (hi : ∃ k, k < i) (h : lam ∈ curvatureSet M i) :
    minCurvedShare M lam i =
      ⨆ k : {k : Fin n // k < i},
        (M.cost i - M.cost k) / (expTransfer M lam i - expTransfer M lam k) := by
  obtain ⟨h0, hbr⟩ := bestResponse_iSup_of_pairwise M lam hΦ hc hi
    ((mem_curvatureSet_iff_pairwise M lam hΦ hc i).1 h)
  refine IsLeast.csInf_eq ⟨⟨h0, hbr⟩, fun α hα => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hi
  have : Nonempty {k : Fin n // k < i} := ⟨⟨k₀, hk₀⟩⟩
  refine ciSup_le fun k => ?_
  have := hα.2 k
  rw [agentUtility_curvedWage, agentUtility_curvedWage] at this
  rw [div_le_iff₀ (sub_pos.2 (hΦ k.2))]
  linarith

end Ordered

/-! ## Generic (`X1`) -/

/-- `X1`: a finite supremum of convex functions is convex. -/
theorem convexOn_ciSup {ι : Type*} [Finite ι] [Nonempty ι] {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hs : Convex ℝ s) (hf : ∀ i, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x => ⨆ i, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ciSup_le fun i => ?_⟩
  calc f i (a • x + b • y) ≤ a • f i x + b • f i y := (hf i).2 hx hy ha hb hab
    _ ≤ a • (⨆ i, f i x) + b • (⨆ i, f i y) := by
      simp only [smul_eq_mul]
      gcongr
      · exact le_ciSup (f := fun i => f i x) (Finite.bddAbove_range _) i
      · exact le_ciSup (f := fun i => f i y) (Finite.bddAbove_range _) i

/-- `P-MAX`: `max (⨆ k, g k) 0 ≤ a` for a finite family, with Lean's empty `⨆ = 0`. -/
theorem max_iSup_le_iff {ι : Type*} [Finite ι] (g : ι → ℝ) (a : ℝ) :
    max (⨆ k, g k) 0 ≤ a ↔ 0 ≤ a ∧ ∀ k, g k ≤ a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [max_le_iff, ciSup_le_iff (Finite.bddAbove_range g)]; tauto

/-! ## Generic payoff lemmas -/

section Payoff

variable [Fintype O] {M : Model A O}

/-- Strict IC and a zero-cost action give implementation (ties are vacuous). -/
theorem implements_of_strict_of_zero_cost {t : O → ℝ} {a z : A}
    (ht : Model.LimitedLiability t) (hz : M.cost z = 0)
    (h : ∀ j, j ≠ a → M.agentUtility t j < M.agentUtility t a) : Implements M t a :=
  ⟨M.selected_of_strict h, M.participates_of_zero_cost ht hz (M.selected_of_strict h).1⟩

/-- An upper bound `B ≥ 0` on the profit at every implemented action bounds the payoff (if no
action is implemented, the payoff is `0 ≤ B`). -/
theorem payoff_le_of_forall_implements {t : O → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a, Implements M t a → M.profit t a ≤ B) : payoff M t ≤ B := by
  by_cases hex : ∃ a, Implements M t a
  · obtain ⟨a, ha⟩ := hex
    rw [payoff_eq ha]
    exact h a ha
  · push Not at hex
    rw [payoff_of_forall_not hex]
    exact hB

/-- Without A3: the profit at a participating best response is at most the payoff. -/
theorem profit_le_payoff_of_bestResponse_participates [Finite A] {t : O → ℝ} {a : A}
    (hbr : M.BestResponse t a) (hp : M.Participates 0 t a) : M.profit t a ≤ payoff M t := by
  have : Nonempty A := ⟨a⟩
  obtain ⟨d, hd⟩ := M.exists_selected t
  have hdI : Implements M t d := ⟨hd, hp.trans (hd.1 a)⟩
  exact hdI.profit_le_payoff hbr

/-- Generic Obs 5: adding a nonnegative constant to a limited-liability contract never helps. -/
theorem payoff_const_add_le [Finite A] (hz : HasZeroCostAction M.cost) {t : O → ℝ}
    (ht : Model.LimitedLiability t) {k : ℝ} (hk : 0 ≤ k) :
    payoff M (fun j => k + t j) ≤ payoff M t := by
  have hpay : ∀ a, M.payment (fun j => k + t j) a = M.payment t a + k := fun a => by
    rw [payment_const_add]; ring
  obtain ⟨b, hb⟩ := exists_implements (t := fun j => k + t j) hz (fun j => add_nonneg hk (ht j))
  have hsel : M.Selected t b := (selected_iff_of_payment_eq_add k hpay).1 hb.1
  obtain ⟨z, hz⟩ := hz
  have hlin : Implements M t b := ⟨hsel, M.participates_of_zero_cost ht hz hsel.1⟩
  rw [payoff_eq hb, payoff_eq hlin, Model.profit, Model.profit, hpay]
  linarith

/-- `R17`: under `IsSetting`, the profit at any best response to a curved contract with `α ≥ 0` is
at most its payoff. -/
theorem profit_le_payoff_curvedWage [Finite A] (M : Model A O) (lam : ℝ) (hM : IsSetting M)
    {α : ℝ} (hα : 0 ≤ α) {b : A} (hb : M.BestResponse (curvedWage M α lam) b) :
    expReward M b - α * expTransfer M lam b ≤ payoff M (curvedWage M α lam) := by
  rw [← profit_curvedWage]
  exact profit_le_payoff hM.hasZeroCostAction (limitedLiability_curvedWage M lam hα hM.1) hb

/-- Under `IsSetting`, every curved contract with `α ≥ 0` implements some action. -/
theorem exists_implements_curvedWage [Finite A] (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α)
    (lam : ℝ) : ∃ a, Implements M (curvedWage M α lam) a :=
  exists_implements hM.hasZeroCostAction (limitedLiability_curvedWage M lam hα hM.1)

/-- The payoff of a curved contract at an implemented action is `R_a − α Φ_a(λ)`. -/
theorem payoff_curvedWage_of_implements {α lam : ℝ} {a : A}
    (h : Implements M (curvedWage M α lam) a) :
    payoff M (curvedWage M α lam) = expReward M a - α * expTransfer M lam a := by
  rw [payoff_eq h, profit_curvedWage]

end Payoff

/-! ## `CURat`, `CUR` (`X2`) -/

section Values

variable [Fintype O] (M : Model A O)

/-- At `λ = 0`, the best curved payoff is `ALG`. -/
theorem CURat_zero : CURat M 0 = ALG M := by
  simp only [CURat, ALG, curvedWage_zero]

variable [Fintype A]

theorem bddAbove_CUR :
    BddAbove {payoff M (curvedWage M α lam) | (α : ℝ) (lam : ℝ) (_ : 0 ≤ α)} :=
  ⟨∑ a, |welfare M a|, by rintro _ ⟨α, lam, -, rfl⟩; exact payoff_le _⟩

/-- `CUR` is a genuine supremum (not `sSup` junk) for finite actions. -/
theorem isLUB_CUR :
    IsLUB {payoff M (curvedWage M α lam) | (α : ℝ) (lam : ℝ) (_ : 0 ≤ α)} (CUR M) :=
  isLUB_csSup ⟨_, 0, 0, le_rfl, rfl⟩ (bddAbove_CUR M)

/-- `CURat` is a genuine supremum for finite actions. -/
theorem isLUB_CURat (lam : ℝ) :
    IsLUB {payoff M (curvedWage M α lam) | (α : ℝ) (_ : 0 ≤ α)} (CURat M lam) :=
  isLUB_csSup ⟨_, 0, le_rfl, rfl⟩
    ⟨∑ a, |welfare M a|, by rintro _ ⟨α, -, rfl⟩; exact payoff_le _⟩

theorem payoff_le_CURat {α : ℝ} (lam : ℝ) (hα : 0 ≤ α) :
    payoff M (curvedWage M α lam) ≤ CURat M lam :=
  (isLUB_CURat M lam).1 ⟨α, hα, rfl⟩

theorem payoff_le_CUR {α : ℝ} (lam : ℝ) (hα : 0 ≤ α) :
    payoff M (curvedWage M α lam) ≤ CUR M :=
  (isLUB_CUR M).1 ⟨α, lam, hα, rfl⟩

theorem CURat_le_CUR (lam : ℝ) : CURat M lam ≤ CUR M :=
  (isLUB_CURat M lam).2 (by rintro _ ⟨α, hα, rfl⟩; exact payoff_le_CUR M lam hα)

/-- `LIN ≤ CUR` (no hypothesis beyond finiteness). -/
theorem ALG_le_CUR : ALG M ≤ CUR M := CURat_zero M ▸ CURat_le_CUR M 0

/-- `CUR ≤ OPT` for nonnegative rewards (curved contracts then have limited liability). -/
theorem CUR_le_OPT (hr : ∀ j, 0 ≤ M.reward j) : CUR M ≤ OPT M :=
  (isLUB_CUR M).2 (by
    rintro _ ⟨α, lam, hα, rfl⟩
    exact payoff_le_OPT (limitedLiability_curvedWage M lam hα hr))

/-- `CUR ≤ MON` for nonnegative rewards that increase in the outcome order. -/
theorem CUR_le_MON [Preorder O] (hr : ∀ j, 0 ≤ M.reward j) (hm : Monotone M.reward) :
    CUR M ≤ MON M :=
  (isLUB_CUR M).2 (by
    rintro _ ⟨α, lam, hα, rfl⟩
    exact payoff_le_MON (limitedLiability_curvedWage M lam hα hr)
      (monotone_curvedWage M lam hα hm))

/-- `0 ≤ CUR` for nonnegative rewards. -/
theorem CUR_nonneg (hr : ∀ j, 0 ≤ M.reward j) : 0 ≤ CUR M :=
  (ALG_nonneg hr).trans (ALG_le_CUR M)

/-- `CUR = sup_λ CURat λ` (main.tex §6: `CUR = sup_λ U*(λ)`). -/
theorem CUR_eq_iSup_CURat : CUR M = ⨆ lam : ℝ, CURat M lam := by
  have hb : BddAbove (Set.range fun lam => CURat M lam) :=
    ⟨CUR M, by rintro _ ⟨lam, rfl⟩; exact CURat_le_CUR M lam⟩
  refine le_antisymm ((isLUB_CUR M).2 ?_) (ciSup_le fun lam => CURat_le_CUR M lam)
  rintro _ ⟨α, lam, hα, rfl⟩
  exact ((isLUB_CURat M lam).1 ⟨α, hα, rfl⟩).trans (le_ciSup hb lam)

/-- `LIN ≤ CUR ≤ OPT` in a setting. -/
theorem ALG_le_CUR_le_OPT (hM : IsSetting M) : ALG M ≤ CUR M ∧ CUR M ≤ OPT M :=
  ⟨ALG_le_CUR M, CUR_le_OPT M hM.1⟩

/-- `LIN ≤ CUR ≤ MON ≤ OPT` in an ordered setting (outcomes indexed by increasing reward). -/
theorem ALG_le_CUR_le_MON_le_OPT [Preorder O] (hM : IsOrderedSetting M) :
    ALG M ≤ CUR M ∧ CUR M ≤ MON M ∧ MON M ≤ OPT M :=
  ⟨ALG_le_CUR M, CUR_le_MON M hM.1.1 hM.2.1, MON_le_OPT M⟩

end Values

/-! ## Attainment of `CURat`, and `EqPayment` (`P-EQ1`–`P-EQ3`) -/

section EqPayment

variable [Fintype O] {M : Model A O}

/-- **`CURat` is attained** (no `IsSetting`: nonnegative rewards and A3). -/
theorem exists_isGreatest_payoff_curvedWage [Finite A] (hr : ∀ j, 0 ≤ M.reward j)
    (hz : HasZeroCostAction M.cost) (lam : ℝ) :
    ∃ α, 0 ≤ α ∧ ∀ β, 0 ≤ β → payoff M (curvedWage M β lam) ≤ payoff M (curvedWage M α lam) := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨z, hz0⟩ := hz
  set R := expReward M
  set Φ := expTransfer M lam
  set K : ℝ := ∑ a, R a / Φ a
  have hΦ0 : ∀ a, 0 ≤ Φ a := expTransfer_nonneg M hr lam
  have hR0 : ∀ a, 0 ≤ R a := expReward_nonneg hr
  have hK : ∀ a, R a / Φ a ≤ K := fun a =>
    Finset.single_le_sum (f := fun a => R a / Φ a) (fun b _ => div_nonneg (hR0 b) (hΦ0 b))
      (Finset.mem_univ a)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun b _ => div_nonneg (hR0 b) (hΦ0 b)
  let u (a : A) (α : ℝ) := α * Φ a - M.cost a
  let v (a : A) (α : ℝ) := R a - α * Φ a
  have hu (a : A) : Continuous (u a) := (continuous_id.mul continuous_const).sub continuous_const
  have hv (a : A) : Continuous (v a) := continuous_const.sub (continuous_id.mul continuous_const)
  let feasible (a : A) : Set ℝ := Set.Icc 0 K ∩ ⋂ b, {α | u b α ≤ u a α}
  have mem_feasible (a : A) (α : ℝ) : α ∈ feasible a ↔
      α ∈ Set.Icc (0 : ℝ) K ∧ M.BestResponse (curvedWage M α lam) a := by
    simp only [feasible, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, u,
      Model.BestResponse, agentUtility_curvedWage, Φ]
  have hc (a : A) : IsCompact (feasible a) :=
    isCompact_Icc.inter_right (isClosed_iInter fun b => isClosed_le (hu b) (hu a))
  let profits : Set ℝ := ⋃ a, v a '' feasible a
  have hc' : IsCompact profits := isCompact_iUnion fun a => (hc a).image (hv a)
  have hzbr : M.BestResponse (curvedWage M 0 lam) z := fun b => by
    rw [agentUtility_curvedWage, agentUtility_curvedWage, hz0]; simp [M.cost_nonneg b]
  have hne : profits.Nonempty :=
    ⟨v z 0, Set.mem_iUnion.mpr ⟨z, 0, (mem_feasible z 0).mpr ⟨⟨le_rfl, hK0⟩, hzbr⟩, rfl⟩⟩
  obtain ⟨p, hp, hmax⟩ := hc'.exists_isGreatest hne
  obtain ⟨a, α, hα, rfl⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hαI, ha⟩ := (mem_feasible a α).mp hα
  obtain ⟨y, hy⟩ := exists_implements ⟨z, hz0⟩ (limitedLiability_curvedWage M lam hαI.1 hr)
  have hpay : v a α ≤ payoff M (curvedWage M α lam) := by
    rw [payoff_eq hy]
    have := hy.1.2 a ha
    simpa [Model.profit, payment_curvedWage, v, R, expReward] using this
  have hpay0 : 0 ≤ payoff M (curvedWage M α lam) := by
    refine le_trans ?_ hpay
    refine le_trans ?_ (hmax (Set.mem_iUnion.mpr ⟨z, 0, (mem_feasible z 0).mpr
      ⟨⟨le_rfl, hK0⟩, hzbr⟩, rfl⟩))
    simp [v, hR0 z]
  refine ⟨α, hαI.1, fun β hβ => ?_⟩
  obtain ⟨b, hb⟩ := exists_implements ⟨z, hz0⟩ (limitedLiability_curvedWage M lam hβ hr)
  rw [payoff_eq hb]
  rcases le_or_gt β K with hβK | hβK
  · have := hmax (Set.mem_iUnion.mpr ⟨b, β, (mem_feasible b β).mpr ⟨⟨hβ, hβK⟩, hb.1.1⟩, rfl⟩)
    refine le_trans (le_of_eq ?_) (this.trans hpay)
    rw [Model.profit, payment_curvedWage]
    rfl
  · refine le_trans ?_ hpay0
    rw [Model.profit, payment_curvedWage]
    change R b - β * Φ b ≤ 0
    rcases (hΦ0 b).eq_or_lt with h0 | hpos
    · have h1 : R b = 0 := (expTransfer_eq_zero_iff M hr lam b).1 h0.symm
      have h2 : β * Φ b = 0 := by rw [← h0, mul_zero]
      linarith
    · have h1 := hK b
      rw [div_le_iff₀ hpos] at h1
      nlinarith

/-- `CURat` is the payoff of some curved contract of curvature `λ` (nonnegative rewards, A3). -/
theorem exists_payoff_curvedWage_eq_CURat [Fintype A] (hr : ∀ j, 0 ≤ M.reward j)
    (hz : HasZeroCostAction M.cost) (lam : ℝ) :
    ∃ α, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CURat M lam := by
  obtain ⟨α, hα, hmax⟩ := exists_isGreatest_payoff_curvedWage hr hz lam
  refine ⟨α, hα, le_antisymm (payoff_le_CURat M lam hα) ((isLUB_CURat M lam).2 ?_)⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact hmax β hβ

/-- `P-EQ1`: the payoff of a curved contract is at most `U_a(λ)` at the implemented action. -/
theorem payoff_le_curvedUtility (hr : ∀ j, 0 ≤ M.reward j) {α lam : ℝ} {a : A} (hα : 0 ≤ α)
    (h : Implements M (curvedWage M α lam) a) :
    lam ∈ curvatureSet M a ∧ payoff M (curvedWage M α lam) ≤ curvedUtility M lam a := by
  have hmem : lam ∈ curvatureSet M a := ⟨α, hα, h.1.1⟩
  refine ⟨hmem, ?_⟩
  rw [payoff_eq h, profit_curvedWage, curvedUtility, minCurvedPayment_eq M hr hmem]
  have h1 := (isLeast_minCurvedShare M hmem).2 ⟨hα, h.1.1⟩
  have h2 := mul_le_mul_of_nonneg_right h1 (expTransfer_nonneg M hr lam a)
  linarith

/-- `P-EQ2`: on `Λ_a`, `U_a(λ)` is at most the payoff of the curved contract at the implementing
share. -/
theorem curvedUtility_le_payoff [Finite A] (hM : IsSetting M) {lam : ℝ} {a : A}
    (h : lam ∈ curvatureSet M a) :
    curvedUtility M lam a ≤ payoff M (curvedWage M (minCurvedShare M lam a) lam) := by
  obtain ⟨h0, hbr⟩ := (isLeast_minCurvedShare M h).1
  have := profit_le_payoff_curvedWage M lam hM h0 hbr
  rw [curvedUtility, minCurvedPayment_eq M hM.1 h]
  exact this

/-- `P-EQ2`, corollary. -/
theorem curvedUtility_le_CURat [Fintype A] (hM : IsSetting M) {lam : ℝ} {a : A}
    (h : lam ∈ curvatureSet M a) : curvedUtility M lam a ≤ CURat M lam :=
  (curvedUtility_le_payoff hM h).trans (payoff_le_CURat M lam (isLeast_minCurvedShare M h).1.1)

/-- `P-EQ2`, corollary. -/
theorem curvedUtility_le_CUR [Fintype A] (hM : IsSetting M) {lam : ℝ} {a : A}
    (h : lam ∈ curvatureSet M a) : curvedUtility M lam a ≤ CUR M :=
  (curvedUtility_le_CURat hM h).trans (CURat_le_CUR M lam)

/-- `P-EQ3`: under A3 every `λ` lies in some `Λ_a` (the zero-cost action at `α = 0`). -/
theorem exists_mem_curvatureSet (hM : IsSetting M) (lam : ℝ) : ∃ a, lam ∈ curvatureSet M a := by
  obtain ⟨z, hz⟩ := hM.hasZeroCostAction
  refine ⟨z, 0, le_rfl, (bestResponse_curvedWage_iff M lam).2 fun b => ?_⟩
  simp [hz, M.cost_nonneg b]

/-- `P-EQ3`: `0 ≤ CURat` (the zero contract earns `R_a ≥ 0`). -/
theorem zero_le_CURat [Fintype A] (hM : IsSetting M) (lam : ℝ) : 0 ≤ CURat M lam := by
  refine le_trans ?_ (payoff_le_CURat M lam le_rfl)
  refine payoff_nonneg_of_forall fun a _ => ?_
  rw [profit_curvedWage, zero_mul, sub_zero]
  exact expReward_nonneg hM.1 a

end EqPayment

/-! ## The port objects: `minShareCurved`, `IsCurvedImplEnum` (bpD) -/

section Ports

variable [Fintype O] (M : Model A O)

theorem curvedImpl_zero : curvedImpl M 0 = linImpl M := by
  simp only [curvedImpl, linImpl, curvedWage_zero]

theorem Ncurved_zero : Ncurved M 0 = N M := by
  rw [Ncurved, N, curvedImpl_zero]

theorem minShareCurved_zero (a : A) : minShareCurved M 0 a = minShare M a := by
  simp only [minShareCurved, minShare, curvedWage_zero]

theorem indiffShareCurved_zero (a a' : A) :
    indiffShareCurved M 0 a a' = indiffShare M a a' := by
  simp only [indiffShareCurved, indiffShare, expTransfer_zero]

theorem chainShareCurved_zero (e : ℕ → A) (i : ℕ) :
    chainShareCurved M 0 e i = chainShare M e i := by
  simp only [chainShareCurved, chainShare, expTransfer_zero, indiffShareCurved_zero]

theorem isCurvedImplEnum_zero_iff (e : ℕ → A) : IsCurvedImplEnum M 0 e ↔ IsLinImplEnum M e := by
  simp only [IsCurvedImplEnum, IsLinImplEnum, Ncurved_zero, curvedImpl_zero, expTransfer_zero]

omit [Fintype O] in
theorem affineCurvedWage_zero (α₀ α₁ : ℝ) :
    affineCurvedWage M α₀ α₁ 0 = affineWage M α₀ α₁ := by
  funext j; simp [affineCurvedWage, affineWage, phi_zero_left]

theorem N_le_NcurvedAny [Finite A] : N M ≤ NcurvedAny M := by
  rw [N, NcurvedAny, ← curvedImpl_zero]
  exact Set.ncard_le_ncard (Set.subset_iUnion (curvedImpl M) 0) (Set.toFinite _)

theorem Ncurved_le_NcurvedAny [Finite A] (lam : ℝ) : Ncurved M lam ≤ NcurvedAny M :=
  Set.ncard_le_ncard (Set.subset_iUnion (curvedImpl M) lam) (Set.toFinite _)

theorem Ncurved_le_card [Fintype A] (lam : ℝ) : Ncurved M lam ≤ Fintype.card A := by
  rw [Ncurved, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

theorem NcurvedAny_le_card [Fintype A] : NcurvedAny M ≤ Fintype.card A := by
  rw [NcurvedAny, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

variable {M}

/-- An action of `curvedImpl M λ` is `λ`-implementable. -/
theorem mem_curvatureSet_of_mem_curvedImpl {lam : ℝ} {a : A} (ha : a ∈ curvedImpl M lam) :
    lam ∈ curvatureSet M a := by
  obtain ⟨α, hα, h⟩ := ha
  exact ⟨α, hα.1, h.1.1⟩

/-- Under `IsSetting`, `curvedImpl M λ` is nonempty (some action is implemented at `α = 0`). -/
theorem Ncurved_pos [Finite A] (hM : IsSetting M) (lam : ℝ) : 0 < Ncurved M lam := by
  obtain ⟨y, hy⟩ := exists_implements_curvedWage hM (le_refl (0 : ℝ)) lam
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨y, 0, ⟨le_rfl, zero_le_one⟩, hy⟩

theorem minShareCurved_nonneg (lam : ℝ) (a : A) : 0 ≤ minShareCurved M lam a :=
  Real.sInf_nonneg fun _ hβ => hβ.1.1

theorem minShareCurved_le {lam α : ℝ} {a : A} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ha : Implements M (curvedWage M α lam) a) : minShareCurved M lam a ≤ α :=
  csInf_le ⟨0, fun _ hβ => hβ.1.1⟩ ⟨hα, ha⟩

theorem le_minShareCurved {lam : ℝ} {a : A} (ha : a ∈ curvedImpl M lam) {β : ℝ}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, Implements M (curvedWage M α lam) a → β ≤ α) :
    β ≤ minShareCurved M lam a := by
  obtain ⟨α, hα, hαa⟩ := ha
  exact le_csInf ⟨α, hα, hαa⟩ fun γ hγ => h γ hγ.1 hγ.2

theorem minShareCurved_mem_Icc {lam : ℝ} {a : A} (ha : a ∈ curvedImpl M lam) :
    minShareCurved M lam a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨α, hα, hαa⟩ := ha
  exact ⟨minShareCurved_nonneg lam a, (minShareCurved_le hα hαa).trans hα.2⟩

theorem exists_lt_of_minShareCurved_lt {lam : ℝ} {a : A} (ha : a ∈ curvedImpl M lam) {β : ℝ}
    (h : minShareCurved M lam a < β) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, Implements M (curvedWage M α lam) a ∧ α < β := by
  obtain ⟨α, hα, hαa⟩ := ha
  have hne : ({α ∈ Set.Icc (0 : ℝ) 1 | Implements M (curvedWage M α lam) a}).Nonempty :=
    ⟨α, hα, hαa⟩
  obtain ⟨γ, ⟨hγ, hγa⟩, hγβ⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨γ, hγ, hγa, hγβ⟩

namespace IsCurvedImplEnum

variable {lam : ℝ} {e : ℕ → A}

/-- The enumeration lands in `curvedImpl M λ`. -/
theorem mem (he : IsCurvedImplEnum M lam e) {i : ℕ} (hi : i < Ncurved M lam) :
    e i ∈ curvedImpl M lam :=
  he.2 ▸ ⟨i, hi, rfl⟩

/-- Every action of `curvedImpl M λ` is enumerated. -/
theorem exists_eq (he : IsCurvedImplEnum M lam e) {a : A} (ha : a ∈ curvedImpl M lam) :
    ∃ k < Ncurved M lam, e k = a := by
  rw [← he.2] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact ⟨k, hk, rfl⟩

/-- `Φ(λ)` increases strictly along the enumeration. -/
theorem expTransfer_lt (he : IsCurvedImplEnum M lam e) {i j : ℕ} (hij : i < j)
    (hj : j < Ncurved M lam) : expTransfer M lam (e i) < expTransfer M lam (e j) :=
  he.1 (hij.trans hj) hj hij

theorem expTransfer_lt_iff (he : IsCurvedImplEnum M lam e) {i j : ℕ} (hi : i < Ncurved M lam)
    (hj : j < Ncurved M lam) : expTransfer M lam (e i) < expTransfer M lam (e j) ↔ i < j :=
  he.1.lt_iff_lt hi hj

theorem expTransfer_le_iff (he : IsCurvedImplEnum M lam e) {i j : ℕ} (hi : i < Ncurved M lam)
    (hj : j < Ncurved M lam) : expTransfer M lam (e i) ≤ expTransfer M lam (e j) ↔ i ≤ j :=
  he.1.le_iff_le hi hj

/-- The enumeration is injective on `[0, N_λ)`. -/
theorem injOn (he : IsCurvedImplEnum M lam e) : Set.InjOn e (Set.Iio (Ncurved M lam)) :=
  fun _ hi _ hj h => he.1.injOn hi hj (congrArg (expTransfer M lam) h)

/-- Under `IsSetting`, the first enumerated action is the zero-cost action, implemented at
`α = 0`, so its least implementing share is `0`. -/
theorem cost_zero_and_minShareCurved_zero [Finite A] (hM : IsSetting M)
    (he : IsCurvedImplEnum M lam e) (h0 : 0 < Ncurved M lam) :
    M.cost (e 0) = 0 ∧ minShareCurved M lam (e 0) = 0 := by
  obtain ⟨z, hz⟩ := hM.hasZeroCostAction
  obtain ⟨y, hy⟩ := exists_implements hM.hasZeroCostAction
    (limitedLiability_curvedWage M lam le_rfl hM.1)
  have hcy : M.cost y = 0 := by
    have := hy.1.1 z
    rw [agentUtility_curvedWage, agentUtility_curvedWage, hz] at this
    linarith [M.cost_nonneg y]
  obtain rfl : y = z := eq_of_cost_eq_zero hM.noDominatedActions hcy hz
  have hzI : y ∈ curvedImpl M lam := ⟨0, ⟨le_rfl, zero_le_one⟩, hy⟩
  have hms : minShareCurved M lam y = 0 :=
    le_antisymm (minShareCurved_le ⟨le_rfl, zero_le_one⟩ hy) (minShareCurved_nonneg lam y)
  -- `Φ_y ≤ Φ_b` on `curvedImpl`
  have hmin : ∀ b ∈ curvedImpl M lam, expTransfer M lam y ≤ expTransfer M lam b := by
    rintro b ⟨αb, hαb, hb⟩
    rcases hαb.1.eq_or_lt with h | h
    · subst h
      have := hb.1.1 y
      rw [agentUtility_curvedWage, agentUtility_curvedWage, hcy] at this
      have hcb : M.cost b = 0 := by linarith [M.cost_nonneg b]
      rw [eq_of_cost_eq_zero hM.noDominatedActions hcb hcy]
    · exact expTransfer_le_of_bestResponse_curvedWage h hy.1.1 hb.1.1
  obtain ⟨k, hk, hky⟩ := he.exists_eq hzI
  have hle : expTransfer M lam (e k) ≤ expTransfer M lam (e 0) := hky ▸ hmin _ (he.mem h0)
  have hk0 : k = 0 := Nat.le_zero.1 ((he.expTransfer_le_iff hk h0).1 hle)
  subst hk0
  rw [hky]
  exact ⟨hcy, hms⟩

end IsCurvedImplEnum

/-- **Cor 3, step `i ≥ 1`** (self-contained; it does not use the false `port_corollary1`). -/
theorem minShareCurved_succ [Finite A] (hM : IsSetting M) {lam : ℝ} {e : ℕ → A}
    (he : IsCurvedImplEnum M lam e) {j : ℕ} (hj : j + 1 < Ncurved M lam) :
    minShareCurved M lam (e (j + 1)) = indiffShareCurved M lam (e j) (e (j + 1)) := by
  set a := e j
  set b := e (j + 1)
  have hjN : j < Ncurved M lam := Nat.lt_of_succ_lt hj
  have haI : a ∈ curvedImpl M lam := he.mem hjN
  have hbI : b ∈ curvedImpl M lam := he.mem hj
  have hΦ : expTransfer M lam a < expTransfer M lam b := he.1 hjN hj (Nat.lt_succ_self j)
  have hd : 0 < expTransfer M lam b - expTransfer M lam a := sub_pos.2 hΦ
  set s := indiffShareCurved M lam a b with hs
  have hs' : s = (M.cost b - M.cost a) / (expTransfer M lam b - expTransfer M lam a) := rfl
  have hbr_a : ∀ α, M.BestResponse (curvedWage M α lam) a → α ≤ s := fun α h => by
    have := h b
    rw [agentUtility_curvedWage, agentUtility_curvedWage] at this
    rw [hs', le_div_iff₀ hd]; linarith
  have hbr_b : ∀ α, M.BestResponse (curvedWage M α lam) b → s ≤ α := fun α h => by
    have := h a
    rw [agentUtility_curvedWage, agentUtility_curvedWage] at this
    rw [hs', div_le_iff₀ hd]; linarith
  refine le_antisymm ?_ (le_minShareCurved hbI fun α _ h => hbr_b α h.1.1)
  have hma : minShareCurved M lam a ≤ s := by
    obtain ⟨α, hα, hαa⟩ := haI
    exact (minShareCurved_le hα hαa).trans (hbr_a α hαa.1.1)
  refine le_of_forall_lt_imp_le_of_dense fun β hβ => ?_
  by_contra hsβ
  push Not at hsβ
  have hβ0 : 0 ≤ β := (minShareCurved_nonneg lam a).trans (hma.trans hsβ.le)
  have hβ1 : β ≤ 1 := by
    obtain ⟨α, hα, hαb⟩ := hbI
    exact (hβ.trans_le (minShareCurved_le hα hαb)).le.trans hα.2
  obtain ⟨y, hy⟩ := exists_implements hM.hasZeroCostAction
    (limitedLiability_curvedWage M lam hβ0 hM.1)
  have hyI : y ∈ curvedImpl M lam := ⟨β, ⟨hβ0, hβ1⟩, hy⟩
  obtain ⟨αa, -, hαa, hαaβ⟩ := exists_lt_of_minShareCurved_lt haI (hma.trans_lt hsβ)
  obtain ⟨αb, hαb, hαbI⟩ := hbI
  have hβαb : β < αb := hβ.trans_le (minShareCurved_le hαb hαbI)
  have h1 := expTransfer_le_of_bestResponse_curvedWage hαaβ hαa.1.1 hy.1.1
  have h2 := expTransfer_le_of_bestResponse_curvedWage hβαb hy.1.1 hαbI.1.1
  obtain ⟨k, hk, rfl⟩ := he.exists_eq hyI
  have hk1 : j ≤ k := (he.1.le_iff_le hjN hk).1 h1
  have hk2 : k ≤ j + 1 := (he.1.le_iff_le hk hj).1 h2
  rcases (show k = j ∨ k = j + 1 by omega) with rfl | rfl
  · exact absurd (hbr_a β hy.1.1) (not_le.2 hsβ)
  · exact absurd (minShareCurved_le ⟨hβ0, hβ1⟩ hy) (not_le.2 hβ)

/-- The least implementing share along an enumeration of `curvedImpl M λ` is the chain share
(the curved Cor 3; the infimum need not be attained, and the proof does not assume it). -/
theorem minShareCurved_eq_chainShareCurved [Finite A] (hM : IsSetting M) {lam : ℝ} {e : ℕ → A}
    (he : IsCurvedImplEnum M lam e) {i : ℕ} (hi : i < Ncurved M lam) :
    minShareCurved M lam (e i) = chainShareCurved M lam e i := by
  rcases i with _ | j
  · obtain ⟨hc, hms⟩ := he.cost_zero_and_minShareCurved_zero hM hi
    simp [chainShareCurved, hc, hms]
  · simpa [chainShareCurved] using minShareCurved_succ hM he hi

end Ports

/-! ## Shrinking a contract towards the reward vector (`RemSmallMLoss`, `P-SHRINK`) -/

section Shrink

variable [Fintype O] (M : Model A O)

/-- `u_a((1 − ε) t + ε x) = u_a(t) + ε π_a(t)`. -/
theorem agentUtility_shrink (t : O → ℝ) (ε : ℝ) (a : A) :
    M.agentUtility ((1 - ε) • t + ε • M.reward) a = M.agentUtility t a + ε * M.profit t a := by
  simp only [Model.agentUtility, Model.profit, payment_add, payment_smul]; ring

/-- `π_a((1 − ε) t + ε x) = (1 − ε) π_a(t)`. -/
theorem profit_shrink (t : O → ℝ) (ε : ℝ) (a : A) :
    M.profit ((1 - ε) • t + ε • M.reward) a = (1 - ε) * M.profit t a := by
  simp only [Model.profit, payment_add, payment_smul]; ring

/-- The action implemented by `t` stays a best response when `t` is shrunk towards `x`. -/
theorem eventually_bestResponse_shrink [Finite A] {t : O → ℝ} {i : A} (hi : Implements M t i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), M.BestResponse ((1 - ε) • t + ε • M.reward) i := by
  simp only [Model.BestResponse]
  refine Filter.eventually_all.2 fun j => ?_
  simp only [agentUtility_shrink]
  rcases (hi.1.1 j).lt_or_eq with hlt | heq
  · have hc : Continuous fun ε : ℝ =>
        (M.agentUtility t i + ε * M.profit t i) - (M.agentUtility t j + ε * M.profit t j) := by
      fun_prop
    have h0 : 0 < (M.agentUtility t i + 0 * M.profit t i) -
        (M.agentUtility t j + 0 * M.profit t j) := by simpa using hlt
    have := (hc.tendsto 0).eventually (lt_mem_nhds h0)
    exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds this).mono fun ε hε => by linarith
  · have hpj : M.profit t j ≤ M.profit t i := hi.1.2 j fun k => (hi.1.1 k).trans heq.ge
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    nlinarith [mul_le_mul_of_nonneg_left hpj hε.le]

/-- If every contract shrunk from `t` towards `x` is curved, `payoff t ≤ CUR`. -/
theorem payoff_le_CUR_of_shrink [Fintype A] (hM : IsSetting M) {t : O → ℝ}
    (ht : Model.LimitedLiability t)
    (hcur : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ α lam : ℝ, 0 ≤ α ∧
      (1 - ε) • t + ε • M.reward = curvedWage M α lam) :
    payoff M t ≤ CUR M := by
  obtain ⟨i, hi⟩ := exists_implements hM.hasZeroCostAction ht
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - ε) * M.profit t i ≤ CUR M := by
    filter_upwards [eventually_bestResponse_shrink M hi,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hbr hε
    obtain ⟨α, lam, hα, heq⟩ := hcur ε hε
    have hLL : Model.LimitedLiability ((1 - ε) • t + ε • M.reward) := fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := ht j
      have := hM.1 j
      nlinarith [hε.1, hε.2]
    have h1 := profit_le_payoff hM.hasZeroCostAction hLL hbr
    rw [profit_shrink] at h1
    rw [heq] at h1
    exact h1.trans (payoff_le_CUR M lam hα)
  have hlim : Tendsto (fun ε : ℝ => (1 - ε) * M.profit t i) (𝓝[>] 0) (𝓝 (M.profit t i)) := by
    have : Tendsto (fun ε : ℝ => (1 - ε) * M.profit t i) (𝓝 0) (𝓝 ((1 - 0) * M.profit t i)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [payoff_eq hi]
  exact le_of_tendsto hlim hev

end Shrink

/-! ## Ambiguous settings (reading B) -/

section Ambiguous

variable [Fintype O] {S : AmbiguousSetting A O}

/-- Under `F` compatible with `S` and `T`, the curved contract pays `α T_a`. -/
theorem payment_curvedContract_of_compatibleAt {lam : ℝ} {T : A → ℝ}
    {F : A → StdSimplex ℝ O} (hF : S.CompatibleAt lam T F) (α : ℝ) (a : A) :
    (S.toModel F).payment (S.curvedContract α lam) a = α * T a := by
  rw [show S.curvedContract α lam = curvedWage (S.toModel F) α lam from rfl, payment_curvedWage]
  exact congrArg (α * ·) (hF.2 a)

/-- Under `F` compatible with `S` and `T`, the affine-curved contract pays `α₀ + α₁ T_a`. -/
theorem payment_affineCurvedContract_of_compatibleAt {lam : ℝ} {T : A → ℝ}
    {F : A → StdSimplex ℝ O} (hF : S.CompatibleAt lam T F) (α₀ α₁ : ℝ) (a : A) :
    (S.toModel F).payment (S.affineCurvedContract α₀ α₁ lam) a = α₀ + α₁ * T a := by
  rw [show S.affineCurvedContract α₀ α₁ lam = fun j => α₀ + S.curvedContract α₁ lam j from rfl,
    payment_const_add, payment_curvedContract_of_compatibleAt hF]

/-- Reading B: a curved contract implements the same actions under all compatible `F`. -/
theorem implements_curvedContract_congrAt {lam : ℝ} {T : A → ℝ} {F G : A → StdSimplex ℝ O}
    (hF : S.CompatibleAt lam T F) (hG : S.CompatibleAt lam T G) (α : ℝ) (a : A) :
    Implements (S.toModel F) (S.curvedContract α lam) a ↔
      Implements (S.toModel G) (S.curvedContract α lam) a :=
  implements_congr (M := S.toModel F) (M' := S.toModel G) (fun _ => rfl)
    (fun b => (hF.1 b).trans (hG.1 b).symm)
    (fun b => (payment_curvedContract_of_compatibleAt hF α b).trans
      (payment_curvedContract_of_compatibleAt hG α b).symm) a

/-- Reading B: the payoff of a curved contract is the same under all compatible `F`. -/
theorem payoff_curvedContract_congrAt {lam : ℝ} {T : A → ℝ} {F G : A → StdSimplex ℝ O}
    (hF : S.CompatibleAt lam T F) (hG : S.CompatibleAt lam T G) (α : ℝ) :
    payoff (S.toModel F) (S.curvedContract α lam) =
      payoff (S.toModel G) (S.curvedContract α lam) :=
  payoff_congr (M := S.toModel F) (M' := S.toModel G) (fun _ => rfl)
    (fun b => (hF.1 b).trans (hG.1 b).symm)
    (fun b => (payment_curvedContract_of_compatibleAt hF α b).trans
      (payment_curvedContract_of_compatibleAt hG α b).symm)

/-- Reading B: `worstCaseAt` is a genuine infimum (no `sInf` junk) under `IsAmbiguousAt`. -/
theorem isGLB_worstCaseAt {lam : ℝ} {T : A → ℝ} (hS : S.IsAmbiguousAt lam T) (t : O → ℝ) :
    IsGLB {payoff (S.toModel F) t | (F) (_ : S.CompatibleAt lam T F)} (S.worstCaseAt lam T t) := by
  obtain ⟨⟨-, hr, -⟩, ⟨F, hF⟩⟩ := hS
  exact isGLB_csInf ⟨_, F, hF, rfl⟩
    ⟨-∑ j, |t j|, by rintro _ ⟨G, -, rfl⟩; exact S.neg_sum_abs_le_payoff hr G t⟩

variable (S)

omit [Fintype O] in
theorem curvedContract_zero (α : ℝ) : S.curvedContract α 0 = S.linearContract α := by
  funext j
  simp [AmbiguousSetting.curvedContract, AmbiguousSetting.linearContract, phi_zero_left]

/-- Reading B at `λ = 0` with `T = R` is DRT's compatibility. -/
theorem compatibleAt_zero_iff (F : A → StdSimplex ℝ O) :
    S.CompatibleAt 0 S.expReward F ↔ S.Compatible F := by
  simp only [AmbiguousSetting.CompatibleAt, phi_zero_left, and_iff_left_iff_imp]
  exact fun h a => h a

theorem worstCaseAt_zero (t : O → ℝ) : S.worstCaseAt 0 S.expReward t = S.worstCase t := by
  simp only [AmbiguousSetting.worstCaseAt, AmbiguousSetting.worstCase, compatibleAt_zero_iff]

theorem isOptimalCurvedAt_zero_iff (α : ℝ) :
    S.IsOptimalCurvedAt 0 S.expReward α ↔ S.IsOptimalLinear α := by
  simp only [AmbiguousSetting.IsOptimalCurvedAt, AmbiguousSetting.IsOptimalLinear,
    compatibleAt_zero_iff, curvedContract_zero]

theorem isOptimalCurved_zero_iff (α : ℝ) : S.IsOptimalCurved 0 α ↔ S.IsOptimalLinear α := by
  simp only [AmbiguousSetting.IsOptimalCurved, AmbiguousSetting.IsOptimalLinear,
    curvedContract_zero]

end Ambiguous

/-! ## Scaling `G_k = (k c, F, k x)` (bpE) -/

section Scaling

/-- Scaling rewards by `k > 0` turns curvature `λ` into `kλ`: `α φ_λ(k x) = k · α φ_{kλ}(x)`. -/
theorem curvedWage_scaledModel (M : Model A O) {k : ℝ} (hk : 0 < k) (α lam : ℝ) :
    curvedWage (scaledModel M k hk.le) α lam = k • curvedWage M α (k * lam) := by
  funext j
  simp only [curvedWage, scaledModel, Pi.smul_apply, smul_eq_mul, phi_mul_left lam hk.ne']
  ring

variable [Fintype O] (M : Model A O)

theorem payment_scaledModel {k : ℝ} (hk : 0 ≤ k) (t : O → ℝ) (a : A) :
    (scaledModel M k hk).payment t a = M.payment t a :=
  rfl

omit [Fintype O] in
theorem cost_scaledModel {k : ℝ} (hk : 0 ≤ k) (a : A) :
    (scaledModel M k hk).cost a = k * M.cost a :=
  rfl

theorem expReward_scaledModel (k : ℝ) (hk : 0 ≤ k) (a : A) :
    expReward (scaledModel M k hk) a = k * expReward M a := by
  simp only [expReward, scaledModel, Model.payment, expectedUtility, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expTransfer_scaledModel {k : ℝ} (hk : 0 < k) (lam : ℝ) (a : A) :
    expTransfer (scaledModel M k hk.le) lam a = k * expTransfer M (k * lam) a := by
  have h := payment_curvedWage (scaledModel M k hk.le) 1 lam a
  rw [curvedWage_scaledModel M hk, payment_scaledModel, payment_smul, payment_curvedWage,
    one_mul, one_mul] at h
  exact h.symm

theorem agentUtility_scaledModel {k : ℝ} (hk : 0 ≤ k) (t : O → ℝ) (a : A) :
    (scaledModel M k hk).agentUtility (k • t) a = k * M.agentUtility t a := by
  simp only [Model.agentUtility, payment_scaledModel, payment_smul, cost_scaledModel]
  ring

theorem profit_scaledModel {k : ℝ} (hk : 0 ≤ k) (t : O → ℝ) (a : A) :
    (scaledModel M k hk).profit (k • t) a = k * M.profit t a := by
  have h : (scaledModel M k hk).reward = k • M.reward := rfl
  simp only [Model.profit, h, payment_scaledModel, payment_smul]
  ring

/-- `k • t` implements `a` on `G_k` iff `t` implements `a` on `G` (`k > 0`). -/
theorem implements_scaledModel_iff {k : ℝ} (hk : 0 < k) (t : O → ℝ) (a : A) :
    Implements (scaledModel M k hk.le) (k • t) a ↔ Implements M t a := by
  simp only [Implements, Model.Selected, Model.BestResponse, Model.Participates,
    agentUtility_scaledModel, profit_scaledModel, mul_le_mul_iff_right₀ hk,
    mul_nonneg_iff_of_pos_left hk]

theorem payoff_scaledModel {k : ℝ} (hk : 0 < k) (t : O → ℝ) :
    payoff (scaledModel M k hk.le) (k • t) = k * payoff M t := by
  by_cases h : ∃ a, Implements M t a
  · obtain ⟨a, ha⟩ := h
    rw [payoff_eq ha, payoff_eq ((implements_scaledModel_iff M hk t a).2 ha), profit_scaledModel]
  · push Not at h
    rw [payoff_of_forall_not h,
      payoff_of_forall_not fun a ha => h a ((implements_scaledModel_iff M hk t a).1 ha), mul_zero]

omit [Fintype O] in
private theorem smul_inv_smul_eq {k : ℝ} (hk : 0 < k) (t : O → ℝ) : k • (k⁻¹ • t) = t := by
  rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]

theorem OPT_scaledModel [Fintype A] {k : ℝ} (hk : 0 < k) :
    OPT (scaledModel M k hk.le) = k * OPT M := by
  refine (isLUB_OPT (M := scaledModel M k hk.le)).unique ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [← smul_inv_smul_eq hk t, payoff_scaledModel M hk]
    refine mul_le_mul_of_nonneg_left (payoff_le_OPT fun j => ?_) hk.le
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hk.le) (ht j)
  · rw [← le_div_iff₀' hk]
    refine isLUB_OPT.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [le_div_iff₀' hk, ← payoff_scaledModel M hk]
    have hLL : Model.LimitedLiability (k • t) := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hk.le (ht j)
    exact hb ⟨k • t, hLL, rfl⟩

theorem MON_scaledModel [Fintype A] [Preorder O] {k : ℝ} (hk : 0 < k) :
    MON (scaledModel M k hk.le) = k * MON M := by
  refine (isLUB_MON (M := scaledModel M k hk.le)).unique ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨t, ⟨ht, hm⟩, rfl⟩
    rw [← smul_inv_smul_eq hk t, payoff_scaledModel M hk]
    refine mul_le_mul_of_nonneg_left (payoff_le_MON (fun j => ?_) fun i j hij => ?_) hk.le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hk.le) (ht j)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hm hij) (inv_nonneg.2 hk.le)
  · rw [← le_div_iff₀' hk]
    refine isLUB_MON.2 ?_
    rintro _ ⟨t, ⟨ht, hm⟩, rfl⟩
    rw [le_div_iff₀' hk, ← payoff_scaledModel M hk]
    refine hb ⟨k • t, ⟨fun j => ?_, fun i j hij => ?_⟩, rfl⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hk.le (ht j)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hm hij) hk.le

theorem CURat_scaledModel [Fintype A] {k : ℝ} (hk : 0 < k) (lam : ℝ) :
    CURat (scaledModel M k hk.le) lam = k * CURat M (k * lam) := by
  refine (isLUB_CURat (scaledModel M k hk.le) lam).unique ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    rw [curvedWage_scaledModel M hk, payoff_scaledModel M hk]
    exact mul_le_mul_of_nonneg_left (payoff_le_CURat M (k * lam) hα) hk.le
  · rw [← le_div_iff₀' hk]
    refine (isLUB_CURat M (k * lam)).2 ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [le_div_iff₀' hk, ← payoff_scaledModel M hk, ← curvedWage_scaledModel M hk]
    exact hb ⟨α, hα, rfl⟩

theorem CUR_scaledModel [Fintype A] {k : ℝ} (hk : 0 < k) :
    CUR (scaledModel M k hk.le) = k * CUR M := by
  refine (isLUB_CUR (scaledModel M k hk.le)).unique ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨α, lam, hα, rfl⟩
    rw [curvedWage_scaledModel M hk, payoff_scaledModel M hk]
    exact mul_le_mul_of_nonneg_left (payoff_le_CUR M (k * lam) hα) hk.le
  · rw [← le_div_iff₀' hk]
    refine (isLUB_CUR M).2 ?_
    rintro _ ⟨α, μ, hα, rfl⟩
    have hμ : μ = k * (μ / k) := by field_simp
    rw [le_div_iff₀' hk, hμ, ← payoff_scaledModel M hk, ← curvedWage_scaledModel M hk]
    exact hb ⟨α, μ / k, hα, rfl⟩

theorem curvedImpl_scaledModel {k : ℝ} (hk : 0 < k) (lam : ℝ) :
    curvedImpl (scaledModel M k hk.le) lam = curvedImpl M (k * lam) := by
  ext a
  simp only [curvedImpl, Set.mem_ofPred_eq, curvedWage_scaledModel M hk,
    implements_scaledModel_iff M hk]

theorem Ncurved_scaledModel {k : ℝ} (hk : 0 < k) (lam : ℝ) :
    Ncurved (scaledModel M k hk.le) lam = Ncurved M (k * lam) := by
  rw [Ncurved, Ncurved, curvedImpl_scaledModel M hk]

theorem NcurvedAny_scaledModel {k : ℝ} (hk : 0 < k) :
    NcurvedAny (scaledModel M k hk.le) = NcurvedAny M := by
  rw [NcurvedAny, NcurvedAny]
  congr 1
  ext a
  simp only [Set.mem_iUnion, curvedImpl_scaledModel M hk]
  constructor
  · rintro ⟨lam, h⟩
    exact ⟨_, h⟩
  · rintro ⟨μ, h⟩
    refine ⟨μ / k, ?_⟩
    rwa [show k * (μ / k) = μ by field_simp]

variable {M}

/-- Scaling by `k > 0` preserves `IsSetting`. -/
theorem isSetting_scaledModel (hM : IsSetting M) {k : ℝ} (hk : 0 < k) :
    IsSetting (scaledModel M k hk.le) := by
  obtain ⟨hr, ⟨hinj, hmono⟩, ⟨w, hw, huniq⟩, ⟨z, hz⟩⟩ := hM
  have hR : ∀ a, expReward (scaledModel M k hk.le) a = k * expReward M a :=
    expReward_scaledModel M k hk.le
  have hc : ∀ a, (scaledModel M k hk.le).cost a = k * M.cost a := fun _ => rfl
  refine ⟨fun j => mul_nonneg hk.le (hr j), ⟨fun a b h => hinj ?_, fun a b h => ?_⟩,
    ⟨w, fun a => ?_, fun a ha => huniq a fun b => ?_⟩, ⟨z, by rw [hc, hz, mul_zero]⟩⟩
  · rw [hR, hR] at h
    exact mul_left_cancel₀ hk.ne' h
  · rw [hR, hR] at h
    rw [hc, hc]
    exact mul_lt_mul_of_pos_left (hmono a b (lt_of_mul_lt_mul_left h hk.le)) hk
  · rw [hR, hR, hc, hc, ← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hw a) hk.le
  · have := ha b
    rw [hR, hR, hc, hc, ← mul_sub, ← mul_sub] at this
    exact le_of_mul_le_mul_left this hk

/-- Scaling by `k > 0` preserves `IsMLRPSetting`. -/
theorem isMLRPSetting_scaledModel [LinearOrder O] (hM : IsMLRPSetting M) {k : ℝ} (hk : 0 < k) :
    IsMLRPSetting (scaledModel M k hk.le) := by
  obtain ⟨⟨hS, hmono, hreach⟩, hstrict, hmlrp⟩ := hM
  refine ⟨⟨isSetting_scaledModel hS hk, fun i j hij => ?_, hreach⟩, fun i j hij => ?_,
    fun a a' h => hmlrp a a' ?_⟩
  · exact mul_le_mul_of_nonneg_left (hmono hij) hk.le
  · exact mul_lt_mul_of_pos_left (hstrict hij) hk
  · exact lt_of_mul_lt_mul_left h hk.le

end Scaling

end CurvedContracts
