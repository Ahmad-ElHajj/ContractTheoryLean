/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Results.EqPayment
public import LinearContractTheory.Results.Theorem3

/-!
# main.tex Prop 29: existence on compact curvature ranges (§6)

Source: main.tex §6, Proposition 29 and its last clause.
Blueprint: `blueprint/curved/PropUsc.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_usc`: not flagged (main.tex's claim).
* `prop_usc_not_attained`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropUsc

section General

variable {A O : Type} [Fintype A] [Fintype O] {M : Model A O}

theorem finite_curvedUtility (lam : ℝ) :
    {curvedUtility M lam a | (a) (_ : lam ∈ curvatureSet M a)}.Finite :=
  (Set.finite_range fun a => curvedUtility M lam a).subset (by
    rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩)

/-- `U*(λ)` is attained: some `a` with `λ ∈ Λ_a` has `U_a(λ) = U*(λ)`. -/
theorem exists_eq_bestCurvedValue (hM : IsSetting M) (lam : ℝ) :
    ∃ a, lam ∈ curvatureSet M a ∧ curvedUtility M lam a = bestCurvedValue M lam := by
  obtain ⟨a₀, ha₀⟩ := exists_mem_curvatureSet hM lam
  have hne : ({curvedUtility M lam a | (a) (_ : lam ∈ curvatureSet M a)} : Set ℝ).Nonempty :=
    ⟨_, a₀, ha₀, rfl⟩
  obtain ⟨a, ha, he⟩ := hne.csSup_mem (finite_curvedUtility lam)
  exact ⟨a, ha, he⟩

theorem curvedUtility_le_bestCurvedValue {lam : ℝ} {a : A} (h : lam ∈ curvatureSet M a) :
    curvedUtility M lam a ≤ bestCurvedValue M lam :=
  le_csSup (finite_curvedUtility lam).bddAbove ⟨a, h, rfl⟩

omit [Fintype A] in
/-- The compactness step: if `λ ∈ Λ_a` and `U_a(λ) ≥ y > 0` for `λ` frequently near `λ₀`, then
the same holds at `λ₀`. -/
theorem mem_of_frequently (hr : ∀ j, 0 ≤ M.reward j) {lam₀ y : ℝ} (hy : 0 < y) {a : A}
    (h : ∃ᶠ lam in 𝓝 lam₀, lam ∈ curvatureSet M a ∧ y ≤ curvedUtility M lam a) :
    lam₀ ∈ curvatureSet M a ∧ y ≤ curvedUtility M lam₀ a := by
  rcases (expReward_nonneg hr a).eq_or_lt with hR | hR
  · exfalso
    obtain ⟨lam, hmem, hle⟩ := h.exists
    rw [curvedUtility, ← hR, minCurvedPayment_eq M hr hmem] at hle
    nlinarith [mul_nonneg (minCurvedShare_nonneg M lam a) (expTransfer_nonneg M hr lam a)]
  have hΦ₀ : 0 < expTransfer M lam₀ a := expTransfer_pos M hr hR lam₀
  have hcont : ∀ b, Continuous fun p : ℝ × ℝ => p.1 * expTransfer M p.2 b - M.cost b :=
    fun b => (continuous_fst.mul ((continuous_expTransfer M b).comp continuous_snd)).sub
      continuous_const
  have hev : ∀ᶠ lam in 𝓝 lam₀, expTransfer M lam₀ a / 2 < expTransfer M lam a ∧
      lam ∈ Set.Icc (lam₀ - 1) (lam₀ + 1) :=
    (continuousAt_const.eventually_lt (continuous_expTransfer M a).continuousAt
      (by linarith)).and (Icc_mem_nhds (by linarith) (by linarith))
  let C : Set (ℝ × ℝ) :=
    {p | ∀ b, p.1 * expTransfer M p.2 b - M.cost b ≤ p.1 * expTransfer M p.2 a - M.cost a} ∩
      {p | y ≤ expReward M a - p.1 * expTransfer M p.2 a}
  have hC : IsClosed C := by
    refine IsClosed.inter ?_ (isClosed_le continuous_const (continuous_const.sub
      (continuous_fst.mul ((continuous_expTransfer M a).comp continuous_snd))))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_le (hcont b) (hcont a)
  let K : Set (ℝ × ℝ) :=
    (Set.Icc 0 (2 * expReward M a / expTransfer M lam₀ a) ×ˢ Set.Icc (lam₀ - 1) (lam₀ + 1)) ∩ C
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hC
  have hπ : IsClosed (Prod.snd '' K) := (hK.image continuous_snd).isClosed
  have hfreq : ∃ᶠ lam in 𝓝 lam₀, lam ∈ Prod.snd '' K := by
    refine (h.and_eventually hev).mono ?_
    rintro lam ⟨⟨hmem, hle⟩, hΦ, hI⟩
    obtain ⟨⟨h0, hbr⟩, -⟩ := isLeast_minCurvedShare M hmem
    rw [curvedUtility, minCurvedPayment_eq M hr hmem] at hle
    refine ⟨(minCurvedShare M lam a, lam), ⟨⟨⟨h0, ?_⟩, hI⟩, ?_, hle⟩, rfl⟩
    · rw [le_div_iff₀ hΦ₀]
      nlinarith [mul_le_mul_of_nonneg_left hΦ.le h0]
    · exact (bestResponse_curvedWage_iff M lam).1 hbr
  obtain ⟨⟨α, l⟩, ⟨⟨⟨hα0, -⟩, -⟩, hbr, hle⟩, hl⟩ :=
    hπ.mem_of_frequently_of_tendsto hfreq tendsto_id
  subst hl
  have hbr' := (bestResponse_curvedWage_iff M l).2 hbr
  have hmem : l ∈ curvatureSet M a := ⟨α, hα0, hbr'⟩
  refine ⟨hmem, ?_⟩
  rw [curvedUtility, minCurvedPayment_eq M hr hmem]
  have := (isLeast_minCurvedShare M hmem).2 ⟨hα0, hbr'⟩
  have h3 : minCurvedShare M l a * expTransfer M l a ≤ α * expTransfer M l a :=
    mul_le_mul_of_nonneg_right this (expTransfer_nonneg M hr l a)
  have hle' : y ≤ expReward M a - α * expTransfer M l a := hle
  linarith

theorem upperSemicontinuous_bestCurvedValue (hM : IsSetting M) :
    UpperSemicontinuous (bestCurvedValue M) := by
  intro lam₀ y hy
  have hval := (eq_payment_value_verdict M hM).1
  have hy0 : 0 < y := lt_of_le_of_lt (by rw [← hval]; exact zero_le_CURat hM lam₀) hy
  have key : ∀ a, ∀ᶠ lam in 𝓝 lam₀, lam ∈ curvatureSet M a → curvedUtility M lam a < y := by
    intro a
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hcon' : ∃ᶠ lam in 𝓝 lam₀, lam ∈ curvatureSet M a ∧ y ≤ curvedUtility M lam a :=
      hcon.mono fun lam h => by rwa [not_imp, not_lt] at h
    obtain ⟨hmem, hle⟩ := mem_of_frequently hM.1 hy0 hcon'
    linarith [curvedUtility_le_bestCurvedValue hmem]
  filter_upwards [Filter.eventually_all.2 key] with lam hlam
  obtain ⟨a, ha, he⟩ := exists_eq_bestCurvedValue hM lam
  rw [← he]
  exact hlam a ha

end General

/-! ### The witness of `prop_usc_not_attained`

Rewards `(1, 2)`, costs `(0, 1/2)`, action `i` yields outcome `i` surely. Every curved payoff is
`< 3/2`, and `3/2 − 1/(2 e^λ)` is reached at every `λ`, so `CUR = 3/2` is not attained. -/

theorem witness_cost_nonneg : ∀ i, 0 ≤ (![0, 1/2] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

noncomputable def witness : Model (Fin 2) (Fin 2) :=
  Theorem3.pointMassModel ![1, 2] ![0, 1/2] witness_cost_nonneg

theorem expTransfer_witness (lam : ℝ) (i : Fin 2) :
    expTransfer witness lam i = curvedTransform lam (![1, 2] i) :=
  Theorem3.payment_pointMassModel _ _ _ _ i

theorem expReward_witness (i : Fin 2) : expReward witness i = ![1, 2] i :=
  Theorem3.expReward_pointMassModel _ _ _ i

theorem cost_witness (i : Fin 2) : witness.cost i = ![0, 1/2] i := rfl

theorem reward_witness (j : Fin 2) : witness.reward j = ![1, 2] j := rfl

theorem fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem isSetting_witness : IsSetting witness := by
  refine ⟨fun j => ?_, ⟨⟨fun a b h => ?_, fun a b h => ?_⟩, ⟨1, fun b => ?_, fun b hb => ?_⟩,
    ⟨0, rfl⟩⟩⟩
  · rw [reward_witness]; rcases fin_two_cases j with rfl | rfl <;> norm_num
  · simp only [expReward_witness] at h
    rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
      revert h <;> norm_num
  · simp only [expReward_witness] at h
    rw [cost_witness, cost_witness]
    rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
      revert h <;> norm_num
  · rw [expReward_witness, expReward_witness, cost_witness, cost_witness]
    rcases fin_two_cases b with rfl | rfl <;> norm_num
  · have := hb 1
    rw [expReward_witness, expReward_witness, cost_witness, cost_witness] at this
    rcases fin_two_cases b with rfl | rfl <;> revert this <;> norm_num

theorem curvedTransform_two (lam : ℝ) :
    curvedTransform lam 2 = curvedTransform lam 1 * (1 + Real.exp lam) := by
  have := curvedTransform_two_mul lam 1
  rwa [mul_one, mul_one] at this

theorem payoff_witness_lt {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    payoff witness (curvedWage witness α lam) < 3/2 := by
  obtain ⟨a, ha⟩ := exists_implements_curvedWage isSetting_witness hα lam
  rw [payoff_curvedWage_of_implements ha]
  have h1 : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
  have hu := Real.exp_pos lam
  have hΦ0 : expTransfer witness lam 0 = curvedTransform lam 1 := by
    rw [expTransfer_witness]; rfl
  have hΦ1 : expTransfer witness lam 1 = curvedTransform lam 1 * (1 + Real.exp lam) := by
    rw [expTransfer_witness, ← curvedTransform_two]; rfl
  rcases fin_two_cases a with rfl | rfl
  · rw [expReward_witness, hΦ0]
    norm_num
    nlinarith [mul_nonneg hα h1.le]
  · have hbr := (bestResponse_curvedWage_iff witness lam).1 ha.1.1 0
    rw [hΦ0, hΦ1, cost_witness, cost_witness] at hbr
    norm_num at hbr
    have hαpos : 0 < α := by
      rcases hα.eq_or_lt with h | h
      · rw [← h] at hbr; norm_num at hbr
      · exact h
    rw [expReward_witness, hΦ1]
    norm_num
    nlinarith [mul_pos hαpos h1, mul_pos (mul_pos hαpos h1) hu]

theorem le_CUR_witness : 3/2 ≤ CUR witness := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have h1 : 0 < curvedTransform (1/ε) 1 := curvedTransform_pos one_pos
  have hu := Real.exp_pos (1/ε)
  have hΦ0 : expTransfer witness (1/ε) 0 = curvedTransform (1/ε) 1 := by
    rw [expTransfer_witness]; rfl
  have hΦ1 : expTransfer witness (1/ε) 1 = curvedTransform (1/ε) 1 * (1 + Real.exp (1/ε)) := by
    rw [expTransfer_witness, ← curvedTransform_two]; rfl
  have hα : 0 ≤ 1 / (2 * curvedTransform (1/ε) 1 * Real.exp (1/ε)) := by positivity
  have hαf : 1 / (2 * curvedTransform (1/ε) 1 * Real.exp (1/ε)) * curvedTransform (1/ε) 1 =
      1 / (2 * Real.exp (1/ε)) := by
    field_simp
  have hq : 0 < 1 / (2 * Real.exp (1/ε)) := by positivity
  have himp : Implements witness (curvedWage witness
      (1 / (2 * curvedTransform (1/ε) 1 * Real.exp (1/ε))) (1/ε)) 1 := by
    rw [implements_curvedWage_iff_onUpperEnvelopeWelfare]
    have e1 : 1 / (2 * curvedTransform (1/ε) 1 * Real.exp (1/ε)) *
        expTransfer witness (1/ε) 1 - witness.cost 1 = 1 / (2 * Real.exp (1/ε)) := by
      rw [hΦ1, ← mul_assoc, hαf, cost_witness]
      field_simp
      norm_num
      ring
    have e0 : 1 / (2 * curvedTransform (1/ε) 1 * Real.exp (1/ε)) *
        expTransfer witness (1/ε) 0 - witness.cost 0 = 1 / (2 * Real.exp (1/ε)) := by
      rw [hΦ0, hαf, cost_witness]
      norm_num
    refine ⟨by rw [e1]; exact hq.le, Fin.forall_fin_two.2 ⟨by rw [e0, e1], le_rfl⟩,
      Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => le_rfl⟩⟩
    rw [expReward_witness, expReward_witness, cost_witness, cost_witness]
    norm_num
  have hpay := payoff_curvedWage_of_implements himp
  have hle := payoff_le_CUR witness (1/ε) hα
  have hR1 : expReward witness 1 = 2 := by rw [expReward_witness]; rfl
  have hexp : 1/ε + 1 ≤ Real.exp (1/ε) := Real.add_one_le_exp _
  have hsmall : 1 / (2 * Real.exp (1/ε)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hexp hε.le
    rw [add_mul, one_div_mul_cancel hε.ne'] at this
    nlinarith
  have e : 1 / (2 * Real.exp (1/ε)) * (1 + Real.exp (1/ε)) = 1 / (2 * Real.exp (1/ε)) + 1/2 := by
    field_simp
  rw [hpay, hR1, hΦ1, ← mul_assoc, hαf, e] at hle
  linarith

end PropUsc

/-- **main.tex Prop 29 (existence on compact curvature ranges).** `U*(λ)` is upper semicontinuous
on `ℝ`. Hence for every `L < ∞` an optimal curved contract with `|λ| ≤ L` exists. (`0 ≤ L` is
assumed: for `L < 0` no curvature is allowed.) -/
def prop_usc : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    UpperSemicontinuous (bestCurvedValue M) ∧
      ∀ L : ℝ, 0 ≤ L → ∃ α lam : ℝ, 0 ≤ α ∧ |lam| ≤ L ∧
        ∀ β μ : ℝ, 0 ≤ β → |μ| ≤ L → payoff M (curvedWage M β μ) ≤ payoff M (curvedWage M α lam)

theorem prop_usc_verdict : prop_usc := by
  intro A O _ _ M hM
  have husc := PropUsc.upperSemicontinuous_bestCurvedValue hM
  have hval := (eq_payment_value_verdict M hM).1
  refine ⟨husc, fun L hL => ?_⟩
  obtain ⟨ls, hls, hmax⟩ := (husc.upperSemicontinuousOn (Set.Icc (-L) L)).exists_isMaxOn
    ⟨0, by constructor <;> linarith⟩ isCompact_Icc
  obtain ⟨a, ha, he⟩ := PropUsc.exists_eq_bestCurvedValue hM ls
  refine ⟨minCurvedShare M ls a, ls, minCurvedShare_nonneg M ls a, abs_le.2 hls,
    fun β μ hβ hμ => ?_⟩
  calc payoff M (curvedWage M β μ) ≤ CURat M μ := payoff_le_CURat M μ hβ
    _ = bestCurvedValue M μ := hval μ
    _ ≤ bestCurvedValue M ls := isMaxOn_iff.1 hmax μ (abs_le.1 hμ)
    _ = curvedUtility M ls a := he.symm
    _ ≤ payoff M (curvedWage M (minCurvedShare M ls a) ls) := curvedUtility_le_payoff hM ha

/-- **main.tex Prop 29, last clause.** "Over all of `ℝ` the supremum may fail to be attained": in
some setting no curved contract has payoff `CUR`. -/
def prop_usc_not_attained : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧
    ¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M

theorem prop_usc_not_attained_verdict : prop_usc_not_attained := by
  refine ⟨2, 2, PropUsc.witness, PropUsc.isSetting_witness, ?_⟩
  rintro ⟨α, lam, hα, h⟩
  have h1 := PropUsc.payoff_witness_lt hα lam
  have h2 := PropUsc.le_CUR_witness
  linarith

end CurvedContracts
