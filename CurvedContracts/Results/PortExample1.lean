/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Results.MlrpGap

/-!
# Port of DRT Example 1

Source: DRT Ex 1 (PORTING #48, group G2).
Blueprint: `blueprint/curved/PortExample1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_example1`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortExample1

/-! ### DRT's Example 1

Rewards `x = (1, 11/10, 49/10, 5, 51/10, 52/10)`, costs `c = (0, 1, 2, 11/5)`; action `i` puts
`(3/8, 3/8, 1/4)` on outcomes `i, i+1, i+2`. So `R = (161/80, 7/2, 399/80, 407/80)` and
`W = (161/80, 5/2, 239/80, 231/80)`.

**Key bound.** Write `φ = φ_λ`, `r = e^{λ/10}`, `A = α φ(49/10)` and `B = α e^{49λ/10} φ(1/10) ≥ 0`.
By translation, `α φ(5) = A + B`, `α φ(51/10) = A + B (1 + r)`, `α φ(52/10) = A + B (1 + r + r²)`.
If action `2` is a best response, the constraint against action `3` gives
`B (3 + 3r + 2r²) ≤ 8/5` and the one against action `1` gives `3A/8 + B (3/8 + r/4) ≥ 1`; together
the payment `A + B (5/8 + r/4)` is at least `8/3 − 1/4 = 29/12`. -/

variable {M : Model (Fin 4) (Fin 6)}

theorem ex1_payment (hM : IsExample1 M) (t : Fin 6 → ℝ) :
    M.payment t 0 = 3/8 * t 0 + 3/8 * t 1 + 1/4 * t 2 ∧
    M.payment t 1 = 3/8 * t 1 + 3/8 * t 2 + 1/4 * t 3 ∧
    M.payment t 2 = 3/8 * t 2 + 3/8 * t 3 + 1/4 * t 4 ∧
    M.payment t 3 = 3/8 * t 3 + 3/8 * t 4 + 1/4 * t 5 := by
  obtain ⟨-, -, hw⟩ := hM
  simp only [Model.payment, expectedUtility, Fin.sum_univ_six, hw]
  norm_num

theorem ex1_R (hM : IsExample1 M) :
    expReward M 0 = 161/80 ∧ expReward M 1 = 7/2 ∧ expReward M 2 = 399/80 ∧
      expReward M 3 = 407/80 := by
  obtain ⟨p0, p1, p2, p3⟩ := ex1_payment hM M.reward
  simp only [expReward, p0, p1, p2, p3]
  simp only [hM.1]
  norm_num

theorem ex1_R' (hM : IsExample1 M) (a : Fin 4) :
    expReward M a = ![161/80, 7/2, 399/80, 407/80] a := by
  obtain ⟨R0, R1, R2, R3⟩ := ex1_R hM
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  · simp [R0]
  · simp [R1]
  · simp [R2]
  · simp [R3]

theorem ex1_setting (hM : IsExample1 M) : IsSetting M := by
  have hR := ex1_R' hM
  have hc := hM.2.1
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; rw [hM.1]; fin_cases j <;> norm_num
  · intro a b hab
    rw [hR, hR] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num
  · intro a b hab
    rw [hR, hR] at hab
    rw [hc]
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num
  · refine ⟨2, ?_, ?_⟩
    · intro a'; rw [hR, hR, hc]; fin_cases a' <;> norm_num
    · intro y hy
      have h1 := hy 2
      rw [hR, hR, hc] at h1
      fin_cases y <;> first | (norm_num at h1; done) | rfl
  · exact ⟨0, by simp [hc]⟩

/-- **Key bound**: a curved contract making action `2` a best response pays at least `29/12` for
it. -/
theorem payment_ge_of_bestResponse_two (hM : IsExample1 M) {α lam : ℝ} (hα : 0 ≤ α)
    (hb : M.BestResponse (curvedWage M α lam) 2) :
    29 / 12 ≤ M.payment (curvedWage M α lam) 2 := by
  obtain ⟨-, p1, p2, p3⟩ := ex1_payment hM (curvedWage M α lam)
  have hc := hM.2.1
  have h1 := hb 1
  have h3 := hb 3
  simp only [Model.agentUtility, hc, p1, p2, p3] at h1 h3
  rw [p2]
  simp only [curvedWage, hM.1] at h1 h3 ⊢
  simp only [Matrix.cons_val] at h1 h3 ⊢
  -- translation identities
  have e5 : curvedTransform lam 5 = curvedTransform lam (49 / 10) +
      Real.exp (lam * (49 / 10)) * curvedTransform lam (1 / 10) := by
    rw [show (5 : ℝ) = 49 / 10 + 1 / 10 by norm_num, curvedTransform_add']
  have e51 : curvedTransform lam (51 / 10) = curvedTransform lam (49 / 10) +
      Real.exp (lam * (49 / 10)) *
        (curvedTransform lam (1 / 10) * (1 + Real.exp (lam * (1 / 10)))) := by
    rw [show (51 / 10 : ℝ) = 49 / 10 + 2 * (1 / 10) by norm_num, curvedTransform_add',
      curvedTransform_two_mul]
  have e52 : curvedTransform lam (52 / 10) = curvedTransform lam (49 / 10) +
      Real.exp (lam * (49 / 10)) * (curvedTransform lam (1 / 10) *
        (1 + Real.exp (lam * (1 / 10)) + Real.exp (lam * (1 / 10)) ^ 2)) := by
    rw [show (52 / 10 : ℝ) = 49 / 10 + 3 * (1 / 10) by norm_num, curvedTransform_add',
      curvedTransform_three_mul]
  obtain ⟨A, hA⟩ : ∃ A, A = α * curvedTransform lam (49 / 10) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = α * (Real.exp (lam * (49 / 10)) * curvedTransform lam (1 / 10)) :=
    ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (lam * (1 / 10)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg hα (mul_nonneg (Real.exp_pos _).le (curvedTransform_pos (by norm_num)).le)
  have hr0 : 0 < r := by rw [hr]; exact Real.exp_pos _
  have ht1 : 0 ≤ α * curvedTransform lam (11 / 10) :=
    mul_nonneg hα (curvedTransform_pos (by norm_num)).le
  have t49 : α * curvedTransform lam (49 / 10) = A := hA.symm
  have t5 : α * curvedTransform lam 5 = A + B := by rw [e5, hA, hB]; ring
  have t51 : α * curvedTransform lam (51 / 10) = A + B * (1 + r) := by
    rw [e51, hA, hB, hr]; ring
  have t52 : α * curvedTransform lam (52 / 10) = A + B * (1 + r + r ^ 2) := by
    rw [e52, hA, hB, hr]; ring
  rw [t49, t5, t51] at h1 ⊢
  rw [t49, t5, t51, t52] at h3
  nlinarith [mul_nonneg hB0 (show 0 ≤ 3 / 8 + 5 * r / 24 + 5 * r ^ 2 / 4 by positivity),
    mul_nonneg hB0 hr0.le, mul_nonneg hB0 (sq_nonneg r)]

/-- No curved contract earns `231/80`. -/
theorem payoff_curvedWage_lt (hM : IsExample1 M) {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    payoff M (curvedWage M α lam) < 231 / 80 := by
  have hset := ex1_setting hM
  obtain ⟨a, ha⟩ := exists_implements_curvedWage hset hα lam
  rw [payoff_eq ha]
  obtain ⟨R0, R1, R2, R3⟩ := ex1_R hM
  have hc := hM.2.1
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  · have := profit_le_welfare ha
    rw [welfare, R0, hc] at this
    simp at this
    linarith
  · have := profit_le_welfare ha
    rw [welfare, R1, hc] at this
    simp at this
    linarith
  · have := payment_ge_of_bestResponse_two hM hα ha.1.1
    show expReward M 2 - M.payment (curvedWage M α lam) 2 < 231 / 80
    rw [R2]
    linarith
  · -- the constraint against action `0` forces `α > 0`, hence a payment above `c_3`
    have hbr := ha.1.1 0
    obtain ⟨p0, -, -, p3⟩ := ex1_payment hM (curvedWage M α lam)
    simp only [Model.agentUtility, hc, p0, p3] at hbr
    simp only [curvedWage, hM.1] at hbr
    simp only [Matrix.cons_val] at hbr
    show expReward M 3 - M.payment (curvedWage M α lam) 3 < 231 / 80
    rw [R3, p3]
    simp only [curvedWage, hM.1]
    simp only [Matrix.cons_val]
    have hpos : 0 < α * curvedTransform lam 1 + α * curvedTransform lam (11 / 10) +
        α * curvedTransform lam (49 / 10) := by
      rcases hα.lt_or_eq with hα' | rfl
      · have := curvedTransform_pos (lam := lam) (y := 1) one_pos
        have := curvedTransform_pos (lam := lam) (y := 11 / 10) (by norm_num)
        have := curvedTransform_pos (lam := lam) (y := 49 / 10) (by norm_num)
        positivity
      · simp at hbr; norm_num at hbr
    have h0 : 0 ≤ α * curvedTransform lam 1 := mul_nonneg hα (curvedTransform_pos one_pos).le
    have h1 : 0 ≤ α * curvedTransform lam (11 / 10) :=
      mul_nonneg hα (curvedTransform_pos (by norm_num)).le
    have h2 : 0 ≤ α * curvedTransform lam (49 / 10) :=
      mul_nonneg hα (curvedTransform_pos (by norm_num)).le
    nlinarith

theorem CUR_eq (hM : IsExample1 M) : CUR M = 231 / 80 := by
  have hset := ex1_setting hM
  refine le_antisymm ((isLUB_CUR M).2 ?_) (le_of_forall_pos_lt_add fun η hη => ?_)
  · rintro _ ⟨α, lam, hα, rfl⟩
    exact (payoff_curvedWage_lt hM hα lam).le
  · -- the top-limit approximation of the bonus `44/5` on the top outcome for action `3`
    have hw := hM.2.2
    have hc := hM.2.1
    have hℓ : ∀ j, j ≠ (5 : Fin 6) → M.reward j < M.reward 5 := by
      intro j hj
      rw [hM.1]
      fin_cases j <;> first | (exact absurd rfl hj) | norm_num
    have hℓpos : 0 < M.reward 5 := by rw [hM.1]; norm_num
    have hapos : 0 < (M.law 3).weights 5 := by rw [hw]; norm_num
    have hgap : ∀ b, b ≠ (3 : Fin 4) → (M.law b).weights 5 < (M.law 3).weights 5 := by
      intro b hb
      rw [hw, hw]
      fin_cases b <;> first | (exact absurd rfl hb) | norm_num
    have hV : ∀ b, b ≠ (3 : Fin 4) → (M.cost 3 - M.cost b) * (M.law 3).weights 5 ≤
        11 / 5 * ((M.law 3).weights 5 - (M.law b).weights 5) := by
      intro b hb
      rw [hw, hw, hc]
      fin_cases b <;> first | (exact absurd rfl hb) | norm_num
    obtain ⟨α, lam, hα, hbr, hpay⟩ :=
      MlrpGap.exists_bestResponse_curvedWage_payment_eq hℓ hℓpos hapos (by norm_num) hV hgap
        (half_pos hη)
    have h1 := profit_le_payoff_curvedWage M lam hset hα.le hbr
    have h2 := payoff_le_CUR M lam hα.le
    rw [hpay, (ex1_R hM).2.2.2] at h1
    linarith

end PortExample1

/-- **Port of DRT Ex 1 (sup over λ).** (PORTING #48.) In DRT's Example 1, `CUR = 231/80` (the
welfare `R_{a₄} − c_{a₄}` of the top action), no curved contract (`α ≥ 0`) attains it, and every
curved contract making `a₃` a best response pays more than `112/55` for it. -/
def port_example1 : Prop :=
  ∀ M : Model (Fin 4) (Fin 6), IsExample1 M →
    CUR M = 231/80 ∧ (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) < 231/80) ∧
      ∀ α lam : ℝ, 0 ≤ α → M.BestResponse (curvedWage M α lam) 2 →
        112/55 < M.payment (curvedWage M α lam) 2

theorem port_example1_verdict : port_example1 := by
  intro M hM
  refine ⟨PortExample1.CUR_eq hM, fun α lam hα => PortExample1.payoff_curvedWage_lt hM hα lam,
    fun α lam hα hbr => ?_⟩
  have := PortExample1.payment_ge_of_bestResponse_two hM hα hbr
  linarith

end CurvedContracts
