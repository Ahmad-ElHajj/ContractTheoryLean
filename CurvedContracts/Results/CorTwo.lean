/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Phi

/-!
# main.tex Cor 28: two actions with MLRP (§6)

Source: main.tex §6, Corollary 28; with the companions `cor_two_value` and `cor_two_strict` (fix
pass 2, not in main.tex).
Blueprint: `blueprint/curved/CorTwo.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_two`: **suspect**, the non-attainment conjunct only: probably false (see the `-- SUSPECT`
  comment).
* `cor_two_value`: true (companion/variant table; auditors' analysis).
* `cor_two_strict`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace CorTwo

/-! ### Helpers for the refutation of `cor_two`: the tie witness

`m = 2` (outcomes `Fin 3`), rewards `x = (0, 1, 2)`, `F_1 = (1/2, 1/4, 1/4)` (index `0`, cost `0`),
`F_2 = (1/4, 1/4, 1/2)` (index `1`, cost `1/4`); `blueprint/curved/CorTwo.md` and the docstring of
`cor_two_value`. Then `R = (3/4, 5/4)`, and `R_1 = R_2 − c_2/(1 − F_{1m}/F_{2m}) = 3/4`: the
bonus contract `(0, 0, 1)` implements action 2 optimally, `OPT = 3/4`, but the curved contract
`α = 0` (which implements action 1) also attains `CUR = OPT = 3/4`. -/

/-- `F_1 = (1/2, 1/4, 1/4)`. -/
noncomputable def tieLaw0 : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![1/2, 1/4, 1/4] (fun j => by fin_cases j <;> norm_num)
    (by simp only [Fin.sum_univ_three]; norm_num)

/-- `F_2 = (1/4, 1/4, 1/2)`. -/
noncomputable def tieLaw1 : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![1/4, 1/4, 1/2] (fun j => by fin_cases j <;> norm_num)
    (by simp only [Fin.sum_univ_three]; norm_num)

/-- The tie witness: two actions, `x = (0, 1, 2)`, laws `F_1`, `F_2`, costs `(0, 1/4)`. -/
noncomputable def tieModel : Model (Fin 2) (Fin 3) where
  law := ![tieLaw0, tieLaw1]
  cost := ![0, 1/4]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 1, 2]

theorem tieModel_reward : tieModel.reward = ![0, 1, 2] := rfl
theorem tieModel_cost : tieModel.cost = ![0, 1/4] := rfl

theorem tieModel_weights0 (j : Fin 3) : (tieModel.law 0).weights j = ![1/2, 1/4, 1/4] j := by
  change tieLaw0.weights j = _
  rw [tieLaw0, simplexOfFun_weights]

theorem tieModel_weights1 (j : Fin 3) : (tieModel.law 1).weights j = ![1/4, 1/4, 1/2] j := by
  change tieLaw1.weights j = _
  rw [tieLaw1, simplexOfFun_weights]

theorem fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem tieModel_payment0 (t : Fin 3 → ℝ) :
    tieModel.payment t 0 = 1/2 * t 0 + 1/4 * t 1 + 1/4 * t 2 := by
  change expectedUtility t tieLaw0 = _
  rw [tieLaw0, expectedUtility_simplexOfFun, Fin.sum_univ_three]
  simp

theorem tieModel_payment1 (t : Fin 3 → ℝ) :
    tieModel.payment t 1 = 1/4 * t 0 + 1/4 * t 1 + 1/2 * t 2 := by
  change expectedUtility t tieLaw1 = _
  rw [tieLaw1, expectedUtility_simplexOfFun, Fin.sum_univ_three]
  simp

theorem tieModel_expReward0 : expReward tieModel 0 = 3/4 := by
  rw [expReward, tieModel_payment0, tieModel_reward]; norm_num

theorem tieModel_expReward1 : expReward tieModel 1 = 5/4 := by
  rw [expReward, tieModel_payment1, tieModel_reward]; norm_num

theorem tieModel_expReward (a : Fin 2) : expReward tieModel a = ![3/4, 5/4] a := by
  fin_cases a
  · exact tieModel_expReward0
  · exact tieModel_expReward1

theorem tieModel_setting : IsSetting tieModel := by
  refine ⟨fun j => by fin_cases j <;> norm_num [tieModel_reward],
    ⟨fun a b h => ?_, fun a b h => ?_⟩, ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩
  · simp only [tieModel_expReward] at h
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h
  · simp only [tieModel_expReward] at h
    revert h
    fin_cases a <;> fin_cases b <;> norm_num [tieModel_cost]
  · simp only [tieModel_expReward, tieModel_cost]
    fin_cases a <;> norm_num
  · have := ha 1
    simp only [tieModel_expReward, tieModel_cost] at this
    fin_cases a <;> first | rfl | norm_num at this

theorem tieModel_strictMono : StrictMono tieModel.reward := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [tieModel_reward]

/-- TP₂ from index-ordered MLR (one direction of `DefinitionTests.isTP2_iff`, copied). -/
theorem isTP2_of_likelihoodRatioMonotone {A O : Type*} [LinearOrder A] [LinearOrder O]
    (M : Model A O)
    (h : ∀ a a' : A, a < a' → LikelihoodRatioMonotone (M.law a').weights (M.law a).weights) :
    IsTP2 M := by
  intro r s
  have hr : r 0 < r 1 := r.strictMono (by decide)
  have hs : s 0 < s 1 := s.strictMono (by decide)
  have := h _ _ hr (s 0) (s 1) hs
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, lawMatrix]
  linarith

theorem tieModel_isTP2 : IsTP2 tieModel := by
  refine isTP2_of_likelihoodRatioMonotone _ fun a a' haa' j j' hjj' => ?_
  revert haa' hjj'
  fin_cases a <;> fin_cases a' <;> fin_cases j <;> fin_cases j' <;>
    simp [tieModel_weights0, tieModel_weights1] <;> norm_num

/-- The likelihood ratio `F_{1j}/F_{2j}` is not constant on the positive rewards (`j = 1, 2`). -/
theorem tieModel_not_constant_ratio :
    ¬ (∀ j j' : Fin 3, 0 < tieModel.reward j → 0 < tieModel.reward j' →
      (tieModel.law 0).weights j * (tieModel.law 1).weights j' =
        (tieModel.law 0).weights j' * (tieModel.law 1).weights j) := by
  intro hc
  have := hc 1 2 (by norm_num [tieModel_reward]) (by norm_num [tieModel_reward])
  simp only [tieModel_weights0, tieModel_weights1] at this
  norm_num at this

/-- Every limited-liability contract has payoff at most `3/4`. -/
theorem payoff_le_of_limitedLiability {t : Fin 3 → ℝ} (ht : Model.LimitedLiability t) :
    payoff tieModel t ≤ 3/4 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨a, ha, rfl⟩
  have h0 := ht 0
  have h1 := ht 1
  obtain rfl | rfl := fin_two_cases a
  · -- action 1 (index 0): the payment is nonnegative
    have hp := tieModel.payment_nonneg ht 0
    show tieModel.payment tieModel.reward 0 - tieModel.payment t 0 ≤ 3/4
    have hR := tieModel_expReward0
    rw [expReward] at hR
    linarith
  · -- action 2 (index 1): IC against action 1 forces `t_2 ≥ 1 + t_0`
    have hbr := ha.1.1 0
    simp only [Model.agentUtility, tieModel_payment0, tieModel_payment1, tieModel_cost] at hbr
    show tieModel.payment tieModel.reward 1 - tieModel.payment t 1 ≤ 3/4
    have hR := tieModel_expReward1
    rw [expReward] at hR
    rw [hR, tieModel_payment1]
    norm_num at hbr
    linarith

/-- The bonus contract `(0, 0, 1)`: the agent ties (`1/4`, `1/4`), and the principal prefers
action 2 (profit `3/4` against `1/2`). -/
theorem implements_bonus : Implements tieModel ![0, 0, 1] 1 := by
  have u0 : tieModel.agentUtility ![0, 0, 1] 0 = 1/4 := by
    rw [Model.agentUtility, tieModel_payment0, tieModel_cost]; norm_num
  have u1 : tieModel.agentUtility ![0, 0, 1] 1 = 1/4 := by
    rw [Model.agentUtility, tieModel_payment1, tieModel_cost]; norm_num
  have p0 : tieModel.profit ![0, 0, 1] 0 = 1/2 := by
    have := tieModel_expReward0
    rw [expReward] at this
    rw [Model.profit, this, tieModel_payment0]; norm_num
  have p1 : tieModel.profit ![0, 0, 1] 1 = 3/4 := by
    have := tieModel_expReward1
    rw [expReward] at this
    rw [Model.profit, this, tieModel_payment1]; norm_num
  refine ⟨⟨fun j => ?_, fun j _ => ?_⟩, ?_⟩
  · obtain rfl | rfl := fin_two_cases j
    · rw [u0, u1]
    · exact le_rfl
  · obtain rfl | rfl := fin_two_cases j
    · rw [p0, p1]; norm_num
    · exact le_rfl
  · show (0 : ℝ) ≤ _
    rw [u1]; norm_num

theorem payoff_bonus : payoff tieModel ![0, 0, 1] = 3/4 := by
  rw [payoff_eq implements_bonus, Model.profit, tieModel_payment1, tieModel_payment1,
    tieModel_reward]
  norm_num

theorem limitedLiability_bonus : Model.LimitedLiability (![0, 0, 1] : Fin 3 → ℝ) := by
  intro j; fin_cases j <;> norm_num

theorem OPT_tieModel : OPT tieModel = 3/4 :=
  le_antisymm (isLUB_OPT.2 (by rintro _ ⟨t, ht, rfl⟩; exact payoff_le_of_limitedLiability ht))
    (payoff_bonus ▸ payoff_le_OPT limitedLiability_bonus)

/-- Some optimal contract implements action 2 (index `1`). -/
theorem isOptimalContract_bonus : IsOptimalContract tieModel ![0, 0, 1] :=
  ⟨limitedLiability_bonus, by rw [payoff_bonus, OPT_tieModel]⟩

theorem curvedTransform_nonneg (lam : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  rcases lt_trichotomy lam 0 with h | h | h
  · rw [show curvedTransform lam y = (Real.exp (lam * y) - 1) / lam by
      simp [curvedTransform, h.ne]]
    apply div_nonneg_of_nonpos _ h.le
    have : Real.exp (lam * y) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg h.le hy)
    linarith
  · subst h; simpa [curvedTransform] using hy
  · rw [show curvedTransform lam y = (Real.exp (lam * y) - 1) / lam by
      simp [curvedTransform, h.ne']]
    apply div_nonneg _ h.le
    have : 1 ≤ Real.exp (lam * y) := Real.one_le_exp (mul_nonneg h.le hy)
    linarith

/-- The curved contract `α = 0` (the zero contract) implements action 1 (index `0`), with payoff
`R_1 = 3/4`. -/
theorem payoff_curvedWage_zero (lam : ℝ) : payoff tieModel (curvedWage tieModel 0 lam) = 3/4 := by
  have hw : curvedWage tieModel 0 lam = 0 := by funext j; simp [curvedWage]
  have u0 : tieModel.agentUtility 0 0 = 0 := by
    rw [Model.agentUtility, tieModel_payment0, tieModel_cost]; simp
  have u1 : tieModel.agentUtility 0 1 = -1/4 := by
    rw [Model.agentUtility, tieModel_payment1, tieModel_cost]; norm_num
  have himp : Implements tieModel 0 0 := by
    refine ⟨⟨fun j => ?_, fun j hj => ?_⟩, ?_⟩
    · obtain rfl | rfl := fin_two_cases j
      · exact le_rfl
      · rw [u0, u1]; norm_num
    · obtain rfl | rfl := fin_two_cases j
      · exact le_rfl
      · have := hj 0
        rw [u0, u1] at this
        norm_num at this
    · show (0 : ℝ) ≤ _
      rw [u0]
  rw [hw, payoff_eq himp, Model.profit, tieModel_payment0, tieModel_payment0, tieModel_reward]
  norm_num

theorem CUR_tieModel : CUR tieModel = 3/4 := by
  refine le_antisymm (csSup_le ⟨_, 0, 0, le_rfl, rfl⟩ ?_) (le_csSup ⟨3/4, ?_⟩ ⟨0, 0, le_rfl,
    payoff_curvedWage_zero 0⟩)
  · rintro _ ⟨α, lam, hα, rfl⟩
    exact payoff_le_of_limitedLiability fun j =>
      mul_nonneg hα (curvedTransform_nonneg lam (by fin_cases j <;> norm_num [tieModel_reward]))
  · rintro _ ⟨α, lam, hα, rfl⟩
    exact payoff_le_of_limitedLiability fun j =>
      mul_nonneg hα (curvedTransform_nonneg lam (by fin_cases j <;> norm_num [tieModel_reward]))

end CorTwo

-- SUSPECT (the non-attainment conjunct only): false when implementing action 1 is also optimal
-- (a tie `R_1 = R_2 − c_2/(1 − F_{1m}/F_{2m})`, compatible with a non-constant likelihood ratio):
-- then the curved contract `α = 0` implements action 1 with payoff `R_1 = OPT = CUR`.
/-- **main.tex Cor 28 (two actions with MLRP: curved contracts are asymptotically optimal).** Let
`n = 2`, `c_1 = 0 < c_2`, with MLRP. Then `U_2(λ) = R_2 − c_2/(1 − ρ_{12}(λ))` is non-decreasing
in `λ` and converges, as `λ → ∞`, to `R_2 − c_2/(1 − F_{1m}/F_{2m})`, the utility of the optimal
unrestricted contract implementing action 2. Hence `CUR = OPT`. Unless the likelihood ratio
`F_{1j}/F_{2j}` is constant over the positive-reward outcomes, `U_2` is strictly increasing and,
when implementing action 2 is optimal, no optimal curved contract exists: the supremum is only
approached as `λ → ∞`.

"MLRP" is TP₂ with outcomes sorted by increasing reward. `F_{2m} > 0` is assumed (main.tex divides
by it). "Constant likelihood ratio" is stated cross-multiplied. "Implementing action 2 is optimal"
is: some optimal contract implements action 2 (as in DRT Prop 5). -/
def cor_two : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      (∀ lam : ℝ, curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1)) ∧
      Monotone (fun lam => curvedUtility M lam 1) ∧
      Tendsto (fun lam => curvedUtility M lam 1) atTop
        (𝓝 (expReward M 1 - M.cost 1 /
          (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) ∧
      (∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
        M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      CUR M = OPT M ∧
      (¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        StrictMono (fun lam => curvedUtility M lam 1) ∧
        ((∃ t, IsOptimalContract M t ∧ Implements M t 1) →
          (¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M) ∧
            Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))))

theorem cor_two_verdict : ¬ cor_two := by
  -- Witness (auditors B, D, E): the tie `R_1 = R_2 − c_2/(1 − F_{1m}/F_{2m}) = 3/4` with
  -- `x = (0, 1, 2)`, `F_1 = (1/2, 1/4, 1/4)`, `F_2 = (1/4, 1/4, 1/2)`, `c = (0, 1/4)`. The
  -- likelihood ratio is not constant and the bonus `(0, 0, 1)` optimally implements action 2,
  -- but the curved contract `(α, λ) = (0, 0)` attains `CUR = 3/4`.
  intro h
  obtain ⟨-, -, -, -, -, hvi⟩ := h (m := 2) CorTwo.tieModel CorTwo.tieModel_setting
    CorTwo.tieModel_strictMono CorTwo.tieModel_isTP2 rfl
    (by norm_num [CorTwo.tieModel_cost])
    (by rw [CorTwo.tieModel_weights1]; norm_num)
  exact ((hvi CorTwo.tieModel_not_constant_ratio).2
    ⟨![0, 0, 1], CorTwo.isOptimalContract_bonus, CorTwo.implements_bonus⟩).1
    ⟨0, 0, le_rfl, by rw [CorTwo.payoff_curvedWage_zero, CorTwo.CUR_tieModel]⟩

namespace CorTwo

/-! ### Helpers for `cor_two_value` and `cor_two_strict`

Two actions, `c_0 = 0 < c_1`, TP₂, strictly increasing rewards, `F_{1,top} > 0`. Then
`Φ_0 < Φ_1`, the constraint against `0` is the unique binding one at every `λ`, and
`U_1(λ) = R_1 − c_1/(1 − ρ_{01}(λ))` with `ρ_{01}` antitone (strictly unless the likelihood ratio
is constant on positive rewards), tending to `θ = F_{0,top}/F_{1,top}`. -/

/-- The hypotheses shared by `cor_two_value` and `cor_two_strict`. -/
structure TwoSetting {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))) : Prop where
  setting : IsSetting M
  mono : StrictMono M.reward
  tp2 : IsTP2 M
  cost0 : M.cost 0 = 0
  cost1 : 0 < M.cost 1
  top : 0 < (M.law 1).weights (Fin.last m)

/-- TP₂ gives index-ordered MLR (a copy of the private lemma of `Prelims.Transfer`). -/
private theorem lrm_of_isTP2 {A O : Type*} [LinearOrder A] [LinearOrder O]
    [Fintype O] {M : Model A O} (h : IsTP2 M) {a a' : A} (haa' : a < a') :
    LikelihoodRatioMonotone (M.law a').weights (M.law a).weights := by
  intro j j' hjj'
  have hr : StrictMono (![a, a'] : Fin 2 → A) := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using haa'
  have hs : StrictMono (![j, j'] : Fin 2 → O) := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using hjj'
  have := h (OrderEmbedding.ofStrictMono _ hr) (OrderEmbedding.ofStrictMono _ hs)
  rw [Matrix.det_fin_two] at this
  simp [lawMatrix] at this
  linarith

/-- `P-KER` (a private copy of `ThmMlrp.kernel_nonneg`). -/
private theorem kernel_nonneg' {a b l l' : ℝ} (ha : 0 ≤ a) (hab : a < b) (hll' : l ≤ l') :
    0 ≤ curvedTransform l a * curvedTransform l' b - curvedTransform l b * curvedTransform l' a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [curvedTransform_zero_right]
  have hb : 0 < b := ha.trans hab
  have h1 : curvedTransform l' a / curvedTransform l' b ≤ curvedTransform l a / curvedTransform l b :=
    (strictAnti_curvedTransform_ratio ha hab).antitone hll'
  have p1 : 0 < curvedTransform l b := curvedTransform_pos hb
  have p2 : 0 < curvedTransform l' b := curvedTransform_pos hb
  rw [div_le_div_iff₀ p2 p1] at h1
  linarith

/-- `P-KER`, strict (a private copy of `ThmMlrp.kernel_pos`). -/
private theorem kernel_pos' {a b l l' : ℝ} (ha : 0 < a) (hab : a < b) (hll' : l < l') :
    0 < curvedTransform l a * curvedTransform l' b - curvedTransform l b * curvedTransform l' a := by
  have hb : 0 < b := ha.trans hab
  have h1 : curvedTransform l' a / curvedTransform l' b < curvedTransform l a / curvedTransform l b :=
    strictAnti_curvedTransform_ratio ha hab hll'
  have p1 : 0 < curvedTransform l b := curvedTransform_pos hb
  have p2 : 0 < curvedTransform l' b := curvedTransform_pos hb
  rw [div_lt_div_iff₀ p2 p1] at h1
  linarith

section TwoSetting

variable {m : ℕ} {M : Model (Fin 2) (Fin (m + 1))}

theorem TwoSetting.injective_law (H : TwoSetting M) : Function.Injective M.law := by
  intro a b hab
  apply H.setting.2.1.1
  show M.payment M.reward a = M.payment M.reward b
  unfold Model.payment
  rw [hab]

theorem TwoSetting.expTransfer_lt (H : TwoSetting M) (lam : ℝ) :
    expTransfer M lam 0 < expTransfer M lam 1 :=
  expTransfer_strictMono_of_isTP2 H.mono H.tp2 H.injective_law lam (by decide)

theorem TwoSetting.expTransfer_pos (H : TwoSetting M) (lam : ℝ) : 0 < expTransfer M lam 1 :=
  (expTransfer_nonneg M H.setting.1 lam 0).trans_lt (H.expTransfer_lt lam)

theorem TwoSetting.ubc (H : TwoSetting M) (lam : ℝ) : UniqueBindingConstraint M lam 1 0 := by
  refine ⟨H.expTransfer_lt lam, by rw [H.cost0]; exact H.cost1, fun j hj1 hj0 => ?_⟩
  rcases fin_two_cases j with rfl | rfl
  · exact (hj0 rfl).elim
  · exact (hj1 rfl).elim

theorem TwoSetting.mem_curvatureSet (H : TwoSetting M) (lam : ℝ) : lam ∈ curvatureSet M 1 :=
  (H.ubc lam).minCurvedShare_eq.2.1

theorem TwoSetting.one_sub_ratio_pos (H : TwoSetting M) (lam : ℝ) :
    0 < 1 - transferRatio M lam 0 1 := by
  rw [transferRatio, sub_pos, div_lt_one (H.expTransfer_pos lam)]
  exact H.expTransfer_lt lam

/-- Conjunct (i): `U_1(λ) = R_1 − c_1/(1 − ρ_{01}(λ))`. -/
theorem TwoSetting.curvedUtility_eq (H : TwoSetting M) (lam : ℝ) :
    curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1) := by
  obtain ⟨-, hmem, hs⟩ := (H.ubc lam).minCurvedShare_eq
  have h1 := H.expTransfer_pos lam
  have hlt := H.expTransfer_lt lam
  have hD : expTransfer M lam 1 - expTransfer M lam 0 ≠ 0 := sub_ne_zero.2 hlt.ne'
  have hD' : 1 - expTransfer M lam 0 / expTransfer M lam 1 ≠ 0 := by
    rw [one_sub_div h1.ne']; exact div_ne_zero hD h1.ne'
  rw [curvedUtility, minCurvedPayment_eq M H.setting.1 hmem, hs, indiffShareCurved, transferRatio,
    H.cost0, sub_zero]
  field_simp

/-- Step 4 of `thm_mlrp`, cross-multiplied, for the two actions. -/
theorem TwoSetting.cross_le (H : TwoSetting M) {l l' : ℝ} (hll' : l ≤ l') :
    expTransfer M l' 0 * expTransfer M l 1 ≤ expTransfer M l 0 * expTransfer M l' 1 := by
  have hlr := lrm_of_isTP2 H.tp2 (show (0 : Fin 2) < 1 by decide)
  have := binet_cauchy_two_nonneg (fun j => (M.law 0).weights j) (fun j => (M.law 1).weights j)
    (fun j => curvedTransform l (M.reward j)) (fun j => curvedTransform l' (M.reward j))
    (fun j j' hjj' => by have := hlr j j' hjj'; linarith)
    (fun j j' hjj' => kernel_nonneg' (H.setting.1 j) (H.mono hjj') hll')
  simp only [expTransfer_eq_sum]
  linarith

theorem TwoSetting.ratio_antitone (H : TwoSetting M) :
    Antitone fun lam => transferRatio M lam 0 1 := by
  intro l l' hll'
  simp only [transferRatio]
  rw [div_le_div_iff₀ (H.expTransfer_pos l') (H.expTransfer_pos l)]
  exact H.cross_le hll'

/-- `F10`: unless the likelihood ratio is constant on the positive rewards, `ρ_{01}` is strictly
antitone. -/
theorem TwoSetting.ratio_strictAnti (H : TwoSetting M)
    (hnc : ¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
      (M.law 0).weights j * (M.law 1).weights j' = (M.law 0).weights j' * (M.law 1).weights j)) :
    StrictAnti fun lam => transferRatio M lam 0 1 := by
  have hlr := lrm_of_isTP2 H.tp2 (show (0 : Fin 2) < 1 by decide)
  have hpq : ∀ j j', j < j' →
      0 ≤ (M.law 0).weights j * (M.law 1).weights j' - (M.law 0).weights j' * (M.law 1).weights j :=
    fun j j' hjj' => by have := hlr j j' hjj'; linarith
  obtain ⟨j₀, j₀', hlt, hx₀, hne⟩ : ∃ j₀ j₀' : Fin (m + 1), j₀ < j₀' ∧ 0 < M.reward j₀ ∧
      (M.law 0).weights j₀ * (M.law 1).weights j₀' ≠
        (M.law 0).weights j₀' * (M.law 1).weights j₀ := by
    by_contra hno
    apply hnc
    intro j j' hj hj'
    rcases lt_trichotomy j j' with h | rfl | h
    · by_contra hne; exact hno ⟨j, j', h, hj, hne⟩
    · rfl
    · by_contra hne; exact hno ⟨j', j, h, hj', fun he => hne he.symm⟩
  have hminor : 0 < (M.law 0).weights j₀ * (M.law 1).weights j₀' -
      (M.law 0).weights j₀' * (M.law 1).weights j₀ :=
    lt_of_le_of_ne (hpq j₀ j₀' hlt) (fun he => hne (by linarith))
  intro l l' hll'
  have := binet_cauchy_two_pos (fun j => (M.law 0).weights j) (fun j => (M.law 1).weights j)
    (fun j => curvedTransform l (M.reward j)) (fun j => curvedTransform l' (M.reward j))
    hpq (fun j j' hjj' => kernel_nonneg' (H.setting.1 j) (H.mono hjj') hll'.le)
    ⟨j₀, j₀', hlt, hminor, kernel_pos' hx₀ (H.mono hlt) hll'⟩
  simp only [transferRatio]
  rw [div_lt_div_iff₀ (H.expTransfer_pos l') (H.expTransfer_pos l)]
  simp only [expTransfer_eq_sum]
  linarith

theorem TwoSetting.monotone_curvedUtility (H : TwoSetting M) :
    Monotone fun lam => curvedUtility M lam 1 := by
  intro l l' hll'
  simp only [H.curvedUtility_eq]
  have h0 : transferRatio M l' 0 1 ≤ transferRatio M l 0 1 := H.ratio_antitone hll'
  have := div_le_div_of_nonneg_left H.cost1.le (H.one_sub_ratio_pos l)
    (by linarith : 1 - transferRatio M l 0 1 ≤ 1 - transferRatio M l' 0 1)
  linarith

theorem TwoSetting.strictMono_curvedUtility (H : TwoSetting M)
    (hnc : ¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
      (M.law 0).weights j * (M.law 1).weights j' = (M.law 0).weights j' * (M.law 1).weights j)) :
    StrictMono fun lam => curvedUtility M lam 1 := by
  intro l l' hll'
  simp only [H.curvedUtility_eq]
  have h0 : transferRatio M l' 0 1 < transferRatio M l 0 1 := H.ratio_strictAnti hnc hll'
  have := div_lt_div_of_pos_left H.cost1 (H.one_sub_ratio_pos l)
    (by linarith : 1 - transferRatio M l 0 1 < 1 - transferRatio M l' 0 1)
  linarith

theorem TwoSetting.m_pos (H : TwoSetting M) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · exfalso
    have heq : M.law 0 = M.law 1 := by
      refine StdSimplex.ext (Finsupp.ext fun j => ?_)
      have h0 := (M.law 0).total_of_fintype
      have h1 := (M.law 1).total_of_fintype
      rw [Fin.sum_univ_one] at h0 h1
      rw [Fin.fin_one_eq_zero j, h0, h1]
    exact absurd (H.injective_law heq) (by decide)
  · exact h

theorem TwoSetting.theta_lt_one (H : TwoSetting M) :
    (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m) < 1 :=
  (div_lt_one H.top).2 (weights_last_lt_of_isTP2 H.tp2 H.injective_law (by decide) H.top)

/-- `F7`: the limit of `U_1`. -/
theorem TwoSetting.tendsto_curvedUtility (H : TwoSetting M) :
    Tendsto (fun lam => curvedUtility M lam 1) atTop
      (𝓝 (expReward M 1 - M.cost 1 /
        (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) := by
  have hfun : (fun lam => curvedUtility M lam 1) =
      fun lam => expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1) :=
    funext H.curvedUtility_eq
  rw [hfun]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.div (tendsto_const_nhds.sub
    (tendsto_transferRatio_top H.setting.1 H.mono H.m_pos H.top))
    (sub_pos.2 H.theta_lt_one).ne')

/-- `F4`: every limited-liability contract making `1` a best response pays at least
`c_1/(1 − θ)` at `1`. -/
theorem TwoSetting.le_payment (H : TwoSetting M) {v : Fin (m + 1) → ℝ}
    (hv : Model.LimitedLiability v) (hbr : M.BestResponse v 1) :
    M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)) ≤
      M.payment v 1 := by
  have hk : ∀ j, (M.law 1).weights j * (M.law 0).weights (Fin.last m) ≤
      (M.law 1).weights (Fin.last m) * (M.law 0).weights j := by
    intro j
    have h := weights_last_div_mul_le_of_isTP2 H.tp2 (show (0 : Fin 2) < 1 by decide) H.top j
    have h' := mul_le_mul_of_nonneg_left h H.top.le
    rw [← mul_assoc, mul_div_cancel₀ _ H.top.ne'] at h'
    linarith
  have hw := weights_mul_payment_le hv hk
  have hb := hbr 0
  simp only [Model.agentUtility, H.cost0] at hb
  have hθ := H.theta_lt_one
  have hF : (M.law 1).weights (Fin.last m) ≠ 0 := H.top.ne'
  have hb' := mul_le_mul_of_nonneg_left hb H.top.le
  rw [div_le_iff₀ (sub_pos.2 hθ)]
  refine le_of_mul_le_mul_right ?_ H.top
  have e : M.payment v 1 * (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)) *
      (M.law 1).weights (Fin.last m) = M.payment v 1 *
        ((M.law 1).weights (Fin.last m) - (M.law 0).weights (Fin.last m)) := by
    field_simp
  rw [e]
  linarith

/-- Conjunct (iv): the bonus on the top outcome is a min-pay contract for `1`, paying
`c_1/(1 − θ)`. -/
theorem TwoSetting.exists_minPay (H : TwoSetting M) :
    ∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
      M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)) := by
  have hlt := weights_last_lt_of_isTP2 H.tp2 H.injective_law (show (0 : Fin 2) < 1 by decide) H.top
  have hd : 0 < (M.law 1).weights (Fin.last m) - (M.law 0).weights (Fin.last m) := sub_pos.2 hlt
  set β := M.cost 1 / ((M.law 1).weights (Fin.last m) - (M.law 0).weights (Fin.last m)) with hβ
  have hβ0 : 0 ≤ β := div_nonneg H.cost1.le hd.le
  have hpay : ∀ a, M.payment (Pi.single (Fin.last m) β) a = (M.law a).weights (Fin.last m) * β :=
    fun a => payment_single M _ _ a
  have hkey : (M.law 1).weights (Fin.last m) * β - M.cost 1 =
      (M.law 0).weights (Fin.last m) * β := by
    rw [hβ]; field_simp; ring
  have hval : M.payment (Pi.single (Fin.last m) β) 1 =
      M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)) := by
    rw [hpay, hβ]
    have hF : (M.law 1).weights (Fin.last m) ≠ 0 := H.top.ne'
    have hD' : 1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m) ≠ 0 :=
      (sub_pos.2 H.theta_lt_one).ne'
    field_simp
  have hLL : Model.LimitedLiability (Pi.single (Fin.last m) β : Fin (m + 1) → ℝ) := by
    intro j
    rw [Pi.single_apply]
    split_ifs
    · exact hβ0
    · exact le_rfl
  have hBR : M.BestResponse (Pi.single (Fin.last m) β) 1 := by
    intro j
    rcases fin_two_cases j with rfl | rfl
    · simp only [Model.agentUtility, hpay, H.cost0]
      linarith
    · exact le_rfl
  refine ⟨Pi.single (Fin.last m) β, ⟨⟨hLL, hBR, ?_⟩, fun v hv hbrv _ => ?_⟩, hval⟩
  · show (0 : ℝ) ≤ M.agentUtility _ 1
    simp only [Model.agentUtility, hpay]
    rw [hkey]
    exact mul_nonneg ((M.law 0).nonneg _) hβ0
  · rw [hval]
    exact H.le_payment hv hbrv

/-- `F5`: the zero contract implements `0`, with payoff `R_0`. -/
theorem TwoSetting.payoff_zero (H : TwoSetting M) (lam : ℝ) :
    payoff M (curvedWage M 0 lam) = expReward M 0 := by
  have himp : Implements M (curvedWage M 0 lam) 0 := by
    refine implements_of_strict_of_zero_cost
      (limitedLiability_curvedWage M lam le_rfl H.setting.1) H.cost0 fun j hj => ?_
    rcases fin_two_cases j with rfl | rfl
    · exact (hj rfl).elim
    · rw [agentUtility_curvedWage, agentUtility_curvedWage, H.cost0]
      linarith [H.cost1]
  rw [payoff_curvedWage_of_implements himp, zero_mul, sub_zero]

/-- `F6`: `OPT ≤ max R_0 (R_1 − c_1/(1 − θ))`. -/
theorem TwoSetting.OPT_le (H : TwoSetting M) :
    OPT M ≤ max (expReward M 0) (expReward M 1 - M.cost 1 /
      (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) := by
  refine isLUB_OPT.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a, ha⟩ := exists_implements H.setting.2.2.2 ht
  rw [payoff_eq ha, Model.profit]
  rcases fin_two_cases a with rfl | rfl
  · exact le_max_of_le_left (by
      have := M.payment_nonneg ht 0
      show M.payment M.reward 0 - M.payment t 0 ≤ M.payment M.reward 0
      linarith)
  · exact le_max_of_le_right (by
      have := H.le_payment ht ha.1.1
      show M.payment M.reward 1 - M.payment t 1 ≤ M.payment M.reward 1 - _
      linarith)

/-- `F9`: `CUR = OPT = max R_0 (R_1 − c_1/(1 − θ))`. -/
theorem TwoSetting.CUR_eq (H : TwoSetting M) :
    CUR M = max (expReward M 0) (expReward M 1 - M.cost 1 /
        (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      OPT M = max (expReward M 0) (expReward M 1 - M.cost 1 /
        (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) := by
  have h1 : CUR M ≤ OPT M := CUR_le_OPT M H.setting.1
  have h2 := H.OPT_le
  have h3 : max (expReward M 0) (expReward M 1 - M.cost 1 /
      (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ≤ CUR M := by
    refine max_le ?_ ?_
    · rw [← H.payoff_zero 0]
      exact payoff_le_CUR M 0 le_rfl
    · exact le_of_tendsto' H.tendsto_curvedUtility fun lam =>
        curvedUtility_le_CUR H.setting (H.mem_curvatureSet lam)
  exact ⟨le_antisymm (h1.trans h2) h3, le_antisymm h2 (h3.trans h1)⟩

/-- `CURat λ → CUR` as `λ → ∞` (squeezed between `max R_0 U_1(λ)` and `CUR`). -/
theorem TwoSetting.tendsto_CURat (H : TwoSetting M) :
    Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M)) := by
  have hlow : ∀ lam, max (expReward M 0) (curvedUtility M lam 1) ≤ CURat M lam := fun lam =>
    max_le (by rw [← H.payoff_zero lam]; exact payoff_le_CURat M lam le_rfl)
      (curvedUtility_le_CURat H.setting (H.mem_curvatureSet lam))
  have hlim : Tendsto (fun lam => max (expReward M 0) (curvedUtility M lam 1)) atTop
      (𝓝 (CUR M)) := by
    rw [H.CUR_eq.1]
    exact tendsto_const_nhds.max H.tendsto_curvedUtility
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow
    fun lam => CURat_le_CUR M lam

end TwoSetting

end CorTwo

/-- **Companion (repaired variant) of `cor_two`; not in main.tex.** All of `cor_two` except its
non-attainment conjunct: the formula for `U_2`, `U_2` non-decreasing, its limit as `λ → ∞`, the
min-pay value, `CUR = OPT`, strict monotonicity of `U_2` unless the likelihood ratio is constant,
and (when implementing action 2 is optimal) `CURat λ → CUR`. It isolates the conjuncts not
touched by the counterexample of auditors B, D and E (round 1, F7/F8): a tie
`R_1 = R_2 − c_2/(1 − F_{1m}/F_{2m})`, e.g. `x = (0, 1, 2)`, `F_1 = (1/2, 1/4, 1/4)`,
`F_2 = (1/4, 1/4, 1/2)`, `c = (0, 1/4)`, where `α = 0` attains `CUR`. The non-attainment conjunct
under strict optimality is `cor_two_strict`. (Auditor D, S2: the refutations of
`port_theorem3_a`/`port_theorem7_a` at `n = 2` can use this `CUR = OPT`.) -/
def cor_two_value : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      (∀ lam : ℝ, curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1)) ∧
      Monotone (fun lam => curvedUtility M lam 1) ∧
      Tendsto (fun lam => curvedUtility M lam 1) atTop
        (𝓝 (expReward M 1 - M.cost 1 /
          (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) ∧
      (∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
        M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      CUR M = OPT M ∧
      (¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        StrictMono (fun lam => curvedUtility M lam 1) ∧
        ((∃ t, IsOptimalContract M t ∧ Implements M t 1) →
          Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))))

theorem cor_two_value_verdict : cor_two_value := by
  intro m M hM hx h2 hc0 hc1 hpos
  have H : CorTwo.TwoSetting M := ⟨hM, hx, h2, hc0, hc1, hpos⟩
  exact ⟨H.curvedUtility_eq, H.monotone_curvedUtility, H.tendsto_curvedUtility, H.exists_minPay,
    H.CUR_eq.1.trans H.CUR_eq.2.symm,
    fun hnc => ⟨H.strictMono_curvedUtility hnc, fun _ => H.tendsto_CURat⟩⟩

/-- **Companion (repaired variant) of `cor_two`; not in main.tex.** The non-attainment conjunct of
`cor_two` (with its "the supremum is only approached as `λ → ∞`"), under **strict** optimality of
implementing action 2: `R_1 < OPT`. Since action 1 (index `0`, cost `0`) earns at most `R_1` under
any contract, `R_1 < OPT` says exactly that every optimal contract implements action 2 and none
implements action 1; it is the reading of "implementing action 2 is optimal" that excludes the
tie of the counterexample of auditors B, D and E (round 1, F7/F8; see `cor_two_value`). The other
hypotheses are those of `cor_two`. -/
def cor_two_strict : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      ¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        expReward M 0 < OPT M →
          (¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M) ∧
            Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))

theorem cor_two_strict_verdict : cor_two_strict := by
  intro m M hM hx h2 hc0 hc1 hpos hnc hopt
  have H : CorTwo.TwoSetting M := ⟨hM, hx, h2, hc0, hc1, hpos⟩
  obtain ⟨hCUR, hOPT⟩ := H.CUR_eq
  refine ⟨?_, H.tendsto_CURat⟩
  rintro ⟨α, lam, hα, heq⟩
  have hlt : expReward M 0 < CUR M := by rw [hCUR, ← hOPT]; exact hopt
  obtain ⟨a, ha⟩ := exists_implements_curvedWage hM hα lam
  rcases CorTwo.fin_two_cases a with rfl | rfl
  · rw [payoff_curvedWage_of_implements ha] at heq
    nlinarith [mul_nonneg hα (expTransfer_nonneg M hM.1 lam 0)]
  · have h1 := (payoff_le_curvedUtility hM.1 hα ha).2
    have h2 : curvedUtility M lam 1 < curvedUtility M (lam + 1) 1 :=
      H.strictMono_curvedUtility hnc (lt_add_one lam)
    have h3 := H.monotone_curvedUtility.ge_of_tendsto H.tendsto_curvedUtility (lam + 1)
    have h4 := le_max_right (expReward M 0) (expReward M 1 - M.cost 1 /
      (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))
    rw [← hCUR] at h4
    linarith

end CurvedContracts
