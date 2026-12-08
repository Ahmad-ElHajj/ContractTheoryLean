/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Phi
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# main.tex Prop 14: what breaks at a fixed curvature (§4)

Source: main.tex §4, Proposition 14 (a)–(e); with the companion `prop_breaks_a_pos` (fix pass 2) and
the contrast claim `contrast_breaks_c` (user decision; neither is in main.tex).
Blueprint: `blueprint/curved/PropBreaks.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_breaks_a`: **suspect**: probably false (see the `-- SUSPECT` comment).
* `prop_breaks_a_pos`: true (companion/variant table; auditors' analysis).
* `prop_breaks_b`: not flagged (main.tex's claim).
* `prop_breaks_b_wlog`: not flagged (main.tex's claim).
* `prop_breaks_b_exceed`: not flagged (main.tex's claim).
* `prop_breaks_c_monotone`: not flagged (main.tex's claim).
* `prop_breaks_c`: not flagged (main.tex's claim).
* `contrast_breaks_c`: not flagged (contrast claim, user decision).
* `prop_breaks_d`: not flagged (main.tex's claim).
* `prop_breaks_e`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropBreaks

/-! ### Helpers for the refutation of `prop_breaks_a`

Ported from auditor B (`blueprint/curved/audit/lean/B_Refute1.lean`). -/

/-- One action, one outcome, reward `0`, cost `0`. -/
noncomputable def unitModel : Model Unit Unit where
  law _ := StdSimplex.single ()
  cost _ := 0
  cost_nonneg _ := le_rfl
  reward _ := 0

theorem unitModel_setting : IsSetting unitModel := by
  refine ⟨fun _ => le_rfl, ⟨fun _ _ _ => Subsingleton.elim _ _, fun a a' h => ?_⟩,
    ⟨(), fun _ => le_rfl, fun _ _ => Subsingleton.elim _ _⟩, ⟨(), rfl⟩⟩
  exact absurd h (by rw [Subsingleton.elim a a']; exact lt_irrefl _)

theorem curvedTransform_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

theorem unit_payment (t : Unit → ℝ) : unitModel.payment t () = t () :=
  payment_eq_of_law_eq_single rfl t

theorem unit_expTransfer (lam : ℝ) : expTransfer unitModel lam () = 0 := by
  rw [expTransfer, unit_payment]; exact curvedTransform_zero_right lam

theorem unit_expReward : expReward unitModel () = 0 := unit_payment _

/-! ### Helpers for the proved claims -/

/-- With nonnegative rewards and `R_a > 0`, some outcome has positive weight under `a` and a
positive reward. -/
theorem exists_pos_weight_reward {A O : Type*} [Fintype O] {M : Model A O}
    (hr : ∀ j, 0 ≤ M.reward j) {a : A} (hR : 0 < expReward M a) :
    ∃ j, 0 < (M.law a).weights j ∧ 0 < M.reward j := by
  have h : ∑ _j : O, (0 : ℝ) < ∑ j, (M.law a).weights j * M.reward j := by
    simpa [expReward, Model.payment, expectedUtility] using hR
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt h
  have hw := (M.law a).weights_nonneg j
  refine ⟨j, lt_of_le_of_ne hw fun h0 => ?_, lt_of_le_of_ne (hr j) fun h0 => ?_⟩
  · rw [← h0, zero_mul] at hj; exact lt_irrefl _ hj
  · rw [← h0, mul_zero] at hj; exact lt_irrefl _ hj

/-- The expected payment is strictly monotone in the contract at an outcome of positive
weight. -/
theorem payment_lt_payment {A O : Type*} [Fintype O] (M : Model A O) {f g : O → ℝ} (a : A)
    (hle : ∀ j, f j ≤ g j) {j : O} (hw : 0 < (M.law a).weights j) (hj : f j < g j) :
    M.payment f a < M.payment g a := by
  simp only [Model.payment, expectedUtility]
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) ((M.law a).weights_nonneg i))
    ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hj hw⟩

/-- `Φ_a(λ) > 0` when `R_a > 0` (nonnegative rewards). -/
theorem expTransfer_pos {A O : Type*} [Fintype O] {M : Model A O} (hr : ∀ j, 0 ≤ M.reward j)
    {a : A} (hR : 0 < expReward M a) (lam : ℝ) : 0 < expTransfer M lam a :=
  lt_of_le_of_ne (expTransfer_nonneg M hr lam a)
    (fun h => hR.ne' ((expTransfer_eq_zero_iff M hr lam a).1 h.symm))

/-! #### main.tex Example 36 (copied from `DefinitionTests`), the witness of `prop_breaks_b_exceed` -/

/-- The gamble `G` of Example 36: reward `4` w.p. `1/4`, else `0`. -/
noncomputable def gambleLaw : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![3/4, 0, 1/4] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- The instance of main.tex Example 36: `x = (0, 2, 4)`, `G = 0` (cost `0`), `A = 1` (cost
`1/2`, reward `2` surely). -/
noncomputable def concaveModel : Model (Fin 2) (Fin 3) where
  law := ![gambleLaw, StdSimplex.single 1]
  cost := ![0, 1/2]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 2, 4]

theorem cost_concaveModel : concaveModel.cost = ![0, 1/2] := rfl
theorem reward_concaveModel : concaveModel.reward = ![0, 2, 4] := rfl

theorem payment_concaveModel (t : Fin 3 → ℝ) :
    concaveModel.payment t 0 = 3/4 * t 0 + 1/4 * t 2 ∧ concaveModel.payment t 1 = t 1 := by
  refine ⟨?_, payment_eq_of_law_eq_single (show concaveModel.law 1 = StdSimplex.single 1 from rfl) t⟩
  rw [Model.payment, show concaveModel.law 0 = gambleLaw from rfl, gambleLaw,
    expectedUtility_simplexOfFun, Fin.sum_univ_three]
  norm_num

theorem expReward_concaveModel : expReward concaveModel 0 = 1 ∧ expReward concaveModel 1 = 2 := by
  obtain ⟨h0, h1⟩ := payment_concaveModel concaveModel.reward
  rw [expReward, expReward, h0, h1, reward_concaveModel]
  norm_num

theorem isSetting_concaveModel : IsSetting concaveModel := by
  obtain ⟨h0, h1⟩ := expReward_concaveModel
  refine ⟨fun j => by fin_cases j <;> norm_num [reward_concaveModel],
    ⟨fun i j h => ?_, fun i j h => ?_⟩, ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [h0, h1]
  · revert h; fin_cases i <;> fin_cases j <;> norm_num [h0, h1, cost_concaveModel]
  · fin_cases a <;> norm_num [h0, h1, cost_concaveModel]
  · have := ha 1; revert this; fin_cases a <;> norm_num [h0, h1, cost_concaveModel]

/-- `Φ_G(λ) = φ_λ(4)/4` and `Φ_A(λ) = φ_λ(2)` (main.tex Example 36). -/
theorem expTransfer_concaveModel (lam : ℝ) :
    expTransfer concaveModel lam 0 = curvedTransform lam 4 / 4 ∧
      expTransfer concaveModel lam 1 = curvedTransform lam 2 := by
  obtain ⟨h0, h1⟩ := payment_concaveModel (fun j => curvedTransform lam (concaveModel.reward j))
  rw [expTransfer, expTransfer, h0, h1]
  simp [reward_concaveModel, CurvedContracts.curvedTransform_zero_right]
  ring

/-- The core of `prop_breaks_b_exceed`: on Example 36, if `Φ_G(λ) = (4095/16384) u` and
`Φ_A(λ) = (63/64) u` with `0 < u < 8192/12033`, the optimal share `α = 8192/(12033 u) > 1` gives
the payoff `254/191`, which beats every `β ∈ [0, 1]` (payoff at most `1`). -/
theorem exceed_aux {lam u : ℝ} (hu : 0 < u) (hu1 : u < 8192 / 12033)
    (hG : expTransfer concaveModel lam 0 = 4095 / 16384 * u)
    (hA : expTransfer concaveModel lam 1 = 63 / 64 * u) :
    ∃ α : ℝ, 1 < α ∧ payoff concaveModel (curvedWage concaveModel α lam) = CURat concaveModel lam ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        payoff concaveModel (curvedWage concaveModel β lam) < CURat concaveModel lam := by
  obtain ⟨hR0, hR1⟩ := expReward_concaveModel
  have hM := isSetting_concaveModel
  have hc0 : concaveModel.cost 0 = 0 := rfl
  have hc1 : concaveModel.cost 1 = 1 / 2 := rfl
  have hbr1 : ∀ β, concaveModel.BestResponse (curvedWage concaveModel β lam) 1 →
      8192 / 12033 ≤ β * u := by
    intro β h
    have := (bestResponse_curvedWage_iff _ lam).1 h 0
    rw [hG, hA, hc0, hc1] at this
    linarith
  have hub : ∀ β, 0 ≤ β → payoff concaveModel (curvedWage concaveModel β lam) ≤ 254 / 191 := by
    intro β hβ
    obtain ⟨b, hb⟩ := exists_implements_curvedWage hM hβ lam
    rw [payoff_curvedWage_of_implements hb]
    fin_cases b
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, hR0, hG]
      nlinarith [mul_nonneg hβ hu.le]
    · have := hbr1 β hb.1.1
      rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hR1, hA]
      linarith
  have hαu : 8192 / (12033 * u) * u = 8192 / 12033 := by field_simp
  have hα1 : 1 < 8192 / (12033 * u) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have himp : Implements concaveModel (curvedWage concaveModel (8192 / (12033 * u)) lam) 1 := by
    rw [implements_curvedWage_iff_onUpperEnvelopeWelfare]
    refine ⟨?_, fun b => ?_, fun b _ => ?_⟩
    · rw [hA, hc1]; linarith
    · fin_cases b
      · show _ * expTransfer concaveModel lam 0 - concaveModel.cost 0 ≤ _
        rw [hA, hc1, hG, hc0]; linarith
      · exact le_rfl
    · fin_cases b
      · show expReward concaveModel 0 - concaveModel.cost 0 ≤ _
        rw [hR0, hR1, hc0, hc1]; norm_num
      · exact le_rfl
  have hpay : payoff concaveModel (curvedWage concaveModel (8192 / (12033 * u)) lam) =
      254 / 191 := by
    rw [payoff_curvedWage_of_implements himp, hR1, hA]
    linarith
  have hCUR : CURat concaveModel lam = 254 / 191 :=
    le_antisymm ((isLUB_CURat _ lam).2 (by rintro _ ⟨β, hβ, rfl⟩; exact hub β hβ))
      (hpay ▸ payoff_le_CURat _ lam (by positivity))
  refine ⟨8192 / (12033 * u), hα1, hpay.trans hCUR.symm, fun β hβ => ?_⟩
  rw [hCUR]
  obtain ⟨b, hb⟩ := exists_implements_curvedWage hM hβ.1 lam
  rw [payoff_curvedWage_of_implements hb]
  fin_cases b
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, hR0, hG]
    nlinarith [mul_nonneg hβ.1 hu.le]
  · exfalso
    have := hbr1 β hb.1.1
    nlinarith [hβ.2, mul_le_mul_of_nonneg_right hβ.2 hu.le]

/-! #### main.tex Example 37 (copied from `DefinitionTests`), the witness of `prop_breaks_c` -/

noncomputable def nonmonoGamble : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![3/5, 0, 2/5] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- The instance of main.tex Example 37: `O = 0`, `A = 1`, `G = 2`. -/
noncomputable def nonmonoModel : Model (Fin 3) (Fin 3) where
  law := ![StdSimplex.single 0, StdSimplex.single 1, nonmonoGamble]
  cost := ![0, 1/5, 1/2]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 2, 4]

theorem cost_nonmonoModel : nonmonoModel.cost = ![0, 1/5, 1/2] := rfl
theorem reward_nonmonoModel : nonmonoModel.reward = ![0, 2, 4] := rfl

theorem payment_nonmonoModel (t : Fin 3 → ℝ) :
    nonmonoModel.payment t 0 = t 0 ∧ nonmonoModel.payment t 1 = t 1 ∧
      nonmonoModel.payment t 2 = 3/5 * t 0 + 2/5 * t 2 := by
  refine ⟨payment_eq_of_law_eq_single (show nonmonoModel.law 0 = StdSimplex.single 0 from rfl) t,
    payment_eq_of_law_eq_single (show nonmonoModel.law 1 = StdSimplex.single 1 from rfl) t, ?_⟩
  rw [Model.payment, show nonmonoModel.law 2 = nonmonoGamble from rfl, nonmonoGamble,
    expectedUtility_simplexOfFun, Fin.sum_univ_three]
  norm_num

theorem expReward_nonmonoModel :
    expReward nonmonoModel 0 = 0 ∧ expReward nonmonoModel 1 = 2 ∧
      expReward nonmonoModel 2 = 8/5 := by
  obtain ⟨h0, h1, h2⟩ := payment_nonmonoModel nonmonoModel.reward
  rw [expReward, expReward, expReward, h0, h1, h2, reward_nonmonoModel]
  norm_num

theorem isWeakSetting_nonmonoModel : IsWeakSetting nonmonoModel := by
  obtain ⟨h0, h1, h2⟩ := expReward_nonmonoModel
  refine ⟨fun j => by fin_cases j <;> norm_num [reward_nonmonoModel],
    ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩
  · fin_cases a <;> norm_num [h0, h1, h2, cost_nonmonoModel]
  · have := ha 1; revert this; fin_cases a <;> norm_num [h0, h1, h2, cost_nonmonoModel]

theorem expTransfer_nonmonoModel (lam : ℝ) :
    expTransfer nonmonoModel lam 0 = 0 ∧ expTransfer nonmonoModel lam 1 = curvedTransform lam 2 ∧
      expTransfer nonmonoModel lam 2 = 2/5 * curvedTransform lam 4 := by
  obtain ⟨h0, h1, h2⟩ :=
    payment_nonmonoModel (fun j => curvedTransform lam (nonmonoModel.reward j))
  rw [expTransfer, expTransfer, expTransfer, h0, h1, h2]
  simp [reward_nonmonoModel, CurvedContracts.curvedTransform_zero_right]

end PropBreaks

-- SUSPECT: false for an action with `R_a = 0` (its reward is `0` surely; possible under
-- `IsSetting`): then `Φ_a ≡ 0` and `U_P ≡ 0` is constant in `λ`. Prop 7 assumes `R_a > 0`; this
-- claim does not.
/-- **main.tex Prop 14(a) (`U_P ≠ (1 − α) R_a`).** For a fixed action and `α > 0`,
`U_P = R_a − α Φ_a(λ)` is strictly decreasing in `λ`. -/
def prop_breaks_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (α : ℝ), 0 < α → StrictAnti (fun lam => expReward M a - α * expTransfer M lam a)

theorem prop_breaks_a_verdict : ¬ prop_breaks_a := by
  -- Witness (auditor B): one action whose reward is `0` surely (`IsSetting` holds), `α = 1`.
  -- Then `R = 0` and `Φ ≡ 0`, so `U_P ≡ 0` is constant in `λ`.
  intro h
  have := h PropBreaks.unitModel PropBreaks.unitModel_setting () 1 one_pos
    (show (0 : ℝ) < 1 from one_pos)
  simp only [PropBreaks.unit_expTransfer, PropBreaks.unit_expReward] at this
  exact lt_irrefl _ this

/-- **Companion (repaired variant) of `prop_breaks_a`; not in main.tex.** As `prop_breaks_a`, with
the added hypothesis `0 < R_a` (the one Prop 7 makes). It excludes the counterexample of auditors
B, D and E (round 1, F4): an action with `R_a = 0`, where `Φ_a ≡ 0` and `U_P ≡ 0` is constant. -/
def prop_breaks_a_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (α : ℝ), 0 < expReward M a → 0 < α →
      StrictAnti (fun lam => expReward M a - α * expTransfer M lam a)

theorem prop_breaks_a_pos_verdict : prop_breaks_a_pos := by
  intro A O _ _ M hM a α hR hα l₁ l₂ hl
  obtain ⟨j, hw, hx⟩ := PropBreaks.exists_pos_weight_reward hM.1 hR
  have h : expTransfer M l₁ a < expTransfer M l₂ a :=
    PropBreaks.payment_lt_payment M a (fun i => monotone_curvedTransform_lam (hM.1 i) hl.le) hw
      (strictMono_curvedTransform_lam hx hl)
  have := mul_lt_mul_of_pos_left h hα
  simp only
  linarith

/-- **main.tex Prop 14(b), bounds.** `U_P ≥ 0` iff `α ≤ R_a/Φ_a(λ)`; for `λ ≥ 0` this bound is
`≤ 1`, and for `λ < 0` it exceeds `1`. Assumes `R_a > 0`, which rules out the junk ratio `0/0`
(`R_a = 0` iff `Φ_a ≡ 0`). -/
def prop_breaks_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (lam : ℝ), 0 < expReward M a →
      (∀ α : ℝ, 0 ≤ α →
        (0 ≤ expReward M a - α * expTransfer M lam a ↔
          α ≤ expReward M a / expTransfer M lam a)) ∧
      (0 ≤ lam → expReward M a / expTransfer M lam a ≤ 1) ∧
      (lam < 0 → 1 < expReward M a / expTransfer M lam a)

theorem prop_breaks_b_verdict : prop_breaks_b := by
  intro A O _ _ M hM a lam hR
  obtain ⟨j, hw, hx⟩ := PropBreaks.exists_pos_weight_reward hM.1 hR
  have hpos := PropBreaks.expTransfer_pos hM.1 hR lam
  refine ⟨fun α _ => ?_, fun hl => ?_, fun hl => ?_⟩
  · rw [le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · rw [div_le_one hpos]
    exact payment_mono M (fun i => le_curvedTransform_of_nonneg hl _) a
  · rw [one_lt_div hpos]
    exact PropBreaks.payment_lt_payment M a (fun i => curvedTransform_le_self_of_nonpos hl.le _) hw
      (curvedTransform_lt_self hl hx.ne')

/-- **main.tex Prop 14(b), `λ ≥ 0`.** "`α ∈ [0, 1]` is still without loss": for `λ ≥ 0` the best
payoff of curvature `λ` is the supremum over `α ∈ [0, 1]`. -/
def prop_breaks_b_wlog : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ, 0 ≤ lam →
    CURat M lam = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)}

theorem prop_breaks_b_wlog_verdict : prop_breaks_b_wlog := by
  intro A O _ _ M hM lam hl
  have hΦ := expTransfer_nonneg M hM.1 lam
  have hRΦ : ∀ b, expReward M b ≤ expTransfer M lam b := fun b =>
    payment_mono M (fun i => le_curvedTransform_of_nonneg hl _) b
  have hbdd : BddAbove
      {x | ∃ α, ∃ (_ : α ∈ Set.Icc (0 : ℝ) 1), payoff M (curvedWage M α lam) = x} :=
    ⟨CURat M lam, by rintro _ ⟨α, hα, rfl⟩; exact payoff_le_CURat M lam hα.1⟩
  have h0 : payoff M (curvedWage M 0 lam) ∈
      {x | ∃ α, ∃ (_ : α ∈ Set.Icc (0 : ℝ) 1), payoff M (curvedWage M α lam) = x} :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  apply le_antisymm
  · apply (isLUB_CURat M lam).2
    rintro _ ⟨α, hα, rfl⟩
    rcases le_or_gt α 1 with h1 | h1
    · exact le_csSup hbdd ⟨α, ⟨hα, h1⟩, rfl⟩
    · refine le_trans ?_ (le_csSup hbdd h0)
      refine (payoff_nonpos_of_forall fun b _ => ?_).trans
        (payoff_nonneg_of_forall fun b _ => ?_)
      · rw [profit_curvedWage]
        nlinarith [hRΦ b, hΦ b]
      · rw [profit_curvedWage, zero_mul, sub_zero]
        exact hM.expReward_nonneg b
  · exact csSup_le ⟨_, h0⟩ (by rintro _ ⟨α, hα, rfl⟩; exact payoff_le_CURat M lam hα.1)

/-- **main.tex Prop 14(b), `λ < 0`.** "Optimal contracts can have `α > 1`": some setting and some
`λ < 0` have an optimal `α > 1` for curvature `λ`, strictly better than every `α ∈ [0, 1]`. -/
def prop_breaks_b_exceed : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧
    ∃ lam : ℝ, lam < 0 ∧ ∃ α : ℝ, 1 < α ∧ payoff M (curvedWage M α lam) = CURat M lam ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, payoff M (curvedWage M β lam) < CURat M lam

theorem prop_breaks_b_exceed_verdict : prop_breaks_b_exceed := by
  -- Witness: main.tex Example 36 at `λ = log (1/8) = −3 log 2`, `α = −8192 λ/12033 ≈ 1.416`
  -- (`CURat = 254/191`; every `β ∈ [0, 1]` implements the gamble, payoff `≤ 1`).
  have hb : (0 : ℝ) < 1 / 8 := by norm_num
  have hb1 : (1 / 8 : ℝ) ≠ 1 := by norm_num
  have hlog : Real.log (1 / 8) = -3 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hl2 := Real.log_two_gt_d9
  have hneg : Real.log (1 / 8) < 0 := by rw [hlog]; linarith
  have h2 : curvedTransform (Real.log (1 / 8)) 2 = ((1 / 8 : ℝ) ^ 2 - 1) / Real.log (1 / 8) := by
    exact_mod_cast curvedTransform_log_natCast hb hb1 2
  have h4 : curvedTransform (Real.log (1 / 8)) 4 = ((1 / 8 : ℝ) ^ 4 - 1) / Real.log (1 / 8) := by
    exact_mod_cast curvedTransform_log_natCast hb hb1 4
  obtain ⟨hG, hA⟩ := PropBreaks.expTransfer_concaveModel (Real.log (1 / 8))
  refine ⟨2, 3, PropBreaks.concaveModel, PropBreaks.isSetting_concaveModel, Real.log (1 / 8), hneg,
    PropBreaks.exceed_aux (u := -1 / Real.log (1 / 8)) ?_ ?_ ?_ ?_⟩
  · exact div_pos_of_neg_of_neg (by norm_num) hneg
  · rw [hlog, div_lt_iff_of_neg (by linarith)]
    linarith
  · rw [hG, h4]; field_simp; ring
  · rw [hA, h2]; field_simp; ring

/-- **main.tex Prop 14(c), first two sentences** (weak setting: A2, A3, no A1; user decision).
"In a linear contract a larger `α` induces an action with larger `R_a`. For `λ ≠ 0` it induces a
larger `Φ_a(λ)`." -/
def prop_breaks_c_monotone : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M →
    (∀ (α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (linearWage M α) a → Implements M (linearWage M α') a' →
        expReward M a ≤ expReward M a') ∧
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (curvedWage M α lam) a → Implements M (curvedWage M α' lam) a' →
        expTransfer M lam a ≤ expTransfer M lam a'

theorem prop_breaks_c_monotone_verdict : prop_breaks_c_monotone := by
  intro A O _ _ M _
  refine ⟨fun α α' a a' _ hαα' ha ha' =>
    expReward_le_of_bestResponse_linearWage hαα' ha.1.1 ha'.1.1,
    fun lam α α' a a' _ hαα' ha ha' =>
      expTransfer_le_of_bestResponse_curvedWage hαα' ha.1.1 ha'.1.1⟩

/-- **main.tex Prop 14(c) (expected reward is not monotone in `α`)** (weak setting: A2, A3, no A1;
user decision). The larger `Φ_a(λ)` "may come with a *smaller* `R_a` and smaller welfare
(Example 37): with `λ > 0` raising the commission can push the agent into lower-mean gambles":
some weak setting, `λ > 0` and `α < α'` have implemented actions `a` at `α` and `a'` at `α'` with
`R_{a'} < R_a` and `W_{a'} < W_a`. -/
def prop_breaks_c : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsWeakSetting M ∧
    ∃ (lam α α' : ℝ) (a a' : Fin n), 0 < lam ∧ 0 ≤ α ∧ α < α' ∧
      Implements M (curvedWage M α lam) a ∧ Implements M (curvedWage M α' lam) a' ∧
      expReward M a' < expReward M a ∧ welfare M a' < welfare M a

theorem prop_breaks_c_verdict : prop_breaks_c := by
  -- Witness: main.tex Example 37 at `λ = log 2`: `Φ = (0, 3, 6)/log 2`; `α = log 2/12` implements
  -- `A` (utilities `(0, 1/20, 0)`), `α' = log 2/5` implements `G` (utilities `(0, 2/5, 7/10)`).
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : curvedTransform (Real.log 2) 2 = ((2 : ℝ) ^ 2 - 1) / Real.log 2 := by
    exact_mod_cast curvedTransform_log_natCast (b := 2) (by norm_num) (by norm_num) 2
  have h4 : curvedTransform (Real.log 2) 4 = ((2 : ℝ) ^ 4 - 1) / Real.log 2 := by
    exact_mod_cast curvedTransform_log_natCast (b := 2) (by norm_num) (by norm_num) 4
  obtain ⟨e0, e1, e2⟩ := PropBreaks.expTransfer_nonmonoModel (Real.log 2)
  rw [h2] at e1
  rw [h4] at e2
  obtain ⟨r0, r1, r2⟩ := PropBreaks.expReward_nonmonoModel
  have hw := PropBreaks.isWeakSetting_nonmonoModel
  have hc : PropBreaks.nonmonoModel.cost = ![0, 1/5, 1/2] := rfl
  refine ⟨3, 3, PropBreaks.nonmonoModel, hw, Real.log 2, Real.log 2 / 12, Real.log 2 / 5, 1, 2,
    hL, by positivity, by linarith, ?_, ?_, ?_, ?_⟩
  · refine implements_of_strict_of_zero_cost
      (limitedLiability_curvedWage _ _ (by positivity) hw.1) (z := 0) rfl fun j hj => ?_
    rw [agentUtility_curvedWage, agentUtility_curvedWage]
    fin_cases j
    · simp only [Fin.zero_eta, e0, e1, hc]
      field_simp
      norm_num
    · exact absurd rfl hj
    · simp only [Fin.reduceFinMk, e2, e1, hc]
      field_simp
      norm_num
  · refine implements_of_strict_of_zero_cost
      (limitedLiability_curvedWage _ _ (by positivity) hw.1) (z := 0) rfl fun j hj => ?_
    rw [agentUtility_curvedWage, agentUtility_curvedWage]
    fin_cases j
    · simp only [Fin.zero_eta, e0, e2, hc]
      field_simp
      norm_num
    · simp only [Fin.mk_one, e2, e1, hc]
      field_simp
      norm_num
    · exact absurd rfl hj
  · rw [r1, r2]; norm_num
  · simp only [welfare, r1, r2, hc]
    norm_num

/-- **Contrast (not in main.tex) with Prop 14(c)** (user decision). Under A1–A3, for a fixed
curvature `λ`, the expected reward of the implemented action is non-decreasing in `α`: the
positive dual of `prop_breaks_c`, which A1 rules out. -/
def contrast_breaks_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (curvedWage M α lam) a → Implements M (curvedWage M α' lam) a' →
        expReward M a ≤ expReward M a'

theorem contrast_breaks_c_verdict : contrast_breaks_c := by
  intro A O _ _ M hM lam α α' a a' hα hαα' ha ha'
  have h1 := expTransfer_le_of_bestResponse_curvedWage hαα' ha.1.1 ha'.1.1
  have h2 := (bestResponse_curvedWage_iff M lam).1 ha.1.1 a'
  have hc : M.cost a ≤ M.cost a' := by nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  exact hM.noDominatedActions.cost_le_iff.1 hc

/-- **main.tex Prop 14(d).** "Ex-post affordability `t_j ≤ x_j` can fail": a curved contract with
`α ≤ 1` (the linear-contract range, where it always holds) can pay more than the reward. -/
def prop_breaks_d : Prop :=
  ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ lam y : ℝ, 0 ≤ y ∧ y < α * curvedTransform lam y

theorem prop_breaks_d_verdict : prop_breaks_d := by
  -- Witness: `α = 1`, `λ = 1`, `y = 1`: `φ_1(1) = e − 1 > 1`.
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, 1, 1, zero_le_one, ?_⟩
  rw [one_mul]
  exact lt_curvedTransform_self one_pos one_ne_zero

/-- **main.tex Prop 14(e) (shift invariance).** Adding a constant `s` to all rewards leaves the
linearly implementable set unchanged and adds `α s` to the payment of the linear contract `α`. For
curved contracts the `λ`-implementable set is also unchanged, but the implementing `α` is
multiplied by `e^{−λs}`. ("Linearly implementable" is main.tex's `0 ∈ Λ_a`.) -/
def prop_breaks_e : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ s : ℝ,
    (∀ a : A, 0 ∈ curvatureSet (shiftedModel M s) a ↔ 0 ∈ curvatureSet M a) ∧
    (∀ (α : ℝ) (a : A),
      (shiftedModel M s).payment (linearWage (shiftedModel M s) α) a =
        M.payment (linearWage M α) a + α * s) ∧
    (∀ (lam : ℝ) (a : A), lam ∈ curvatureSet (shiftedModel M s) a ↔ lam ∈ curvatureSet M a) ∧
    ∀ (α lam : ℝ) (a : A),
      M.BestResponse (curvedWage M α lam) a ↔
        (shiftedModel M s).BestResponse
          (curvedWage (shiftedModel M s) (α * Real.exp (-(lam * s))) lam) a

theorem prop_breaks_e_verdict : prop_breaks_e := by
  intro A O _ _ M _ s
  -- the payment of a curved contract on the shifted model
  have hpay : ∀ (β lam : ℝ) (a : A),
      M.payment (curvedWage (shiftedModel M s) β lam) a =
        M.payment (curvedWage M (β * Real.exp (lam * s)) lam) a + β * curvedTransform lam s := by
    intro β lam a
    have : curvedWage (shiftedModel M s) β lam =
        fun j => β * curvedTransform lam s + curvedWage M (β * Real.exp (lam * s)) lam j := by
      funext j
      simp only [curvedWage, shiftedModel, curvedTransform_add]
      ring
    rw [this, payment_const_add]
    ring
  have hbr : ∀ (α lam : ℝ) (a : A), M.BestResponse (curvedWage M α lam) a ↔
      (shiftedModel M s).BestResponse
        (curvedWage (shiftedModel M s) (α * Real.exp (-(lam * s))) lam) a := by
    intro α lam a
    have he : α * Real.exp (-(lam * s)) * Real.exp (lam * s) = α := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    refine (bestResponse_iff_of_payment_eq_add (α * Real.exp (-(lam * s)) * curvedTransform lam s)
      (fun b => ?_)).symm
    rw [hpay, he]
  have hmem : ∀ (lam : ℝ) (a : A),
      lam ∈ curvatureSet (shiftedModel M s) a ↔ lam ∈ curvatureSet M a := by
    intro lam a
    constructor
    · rintro ⟨β, hβ, h⟩
      refine ⟨β * Real.exp (lam * s), mul_nonneg hβ (Real.exp_pos _).le, (hbr _ lam a).2 ?_⟩
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · rintro ⟨α, hα, h⟩
      exact ⟨α * Real.exp (-(lam * s)), mul_nonneg hα (Real.exp_pos _).le, (hbr α lam a).1 h⟩
  refine ⟨fun a => hmem 0 a, fun α a => ?_, hmem, hbr⟩
  have : linearWage (shiftedModel M s) α = fun j => α * s + linearWage M α j := by
    funext j
    simp only [linearWage, shiftedModel]
    ring
  rw [this]
  show M.payment _ a = _
  rw [payment_const_add]
  ring

end CurvedContracts
