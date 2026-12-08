/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims

/-!
# Port of DRT Lemma 2

Source: DRT Lemma 2 (PORTING #13, group G1); with the variant `port_lemma2_welfare` (fix pass 2, not
in DRT).
Blueprint: `blueprint/curved/PortLemma2.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma2`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_lemma2_welfare`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortLemma2

/-! ### Helpers

* The principal's tie-break of `Implements` is the welfare envelope (for `port_lemma2_welfare`),
  copied from `CurvedContracts.DefinitionTests` (which this file cannot import) and
  `blueprint/curved/audit/lean/C_C2_Lemma2Welfare.lean`.
* main.tex Example 35 (`convexModel`) at `(α, λ) = (log 4/40, log 4)`, the witness for the
  refutation of `port_lemma2`, copied from `CurvedContracts.DefinitionTests`.
-/

section Welfare

variable {A O : Type*} [Fintype O] (M : Model A O)

theorem payment_curvedWage (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a := by
  simp only [Model.payment, expectedUtility, curvedWage, expTransfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem agentUtility_curvedWage (α lam : ℝ) (a : A) :
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage]

theorem profit_curvedWage (α lam : ℝ) (a : A) :
    M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a := by
  rw [Model.profit, payment_curvedWage, expReward]

/-- `OnUpperEnvelopeWelfare` with slopes `Φ(λ)` and revenues `R` is **exactly** `Implements` of
the curved contract `(α, λ)`: for every `α` and `λ`, with no hypothesis on the setting. -/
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

end Welfare

section Example35

theorem curvedTransform_of_ne {lam : ℝ} (h : lam ≠ 0) (y : ℝ) :
    curvedTransform lam y = (Real.exp (lam * y) - 1) / lam := by
  simp [curvedTransform, h]

/-- `φ_{log b}(n) = (bⁿ − 1)/log b`, for concrete curvatures. -/
theorem curvedTransform_log_natCast {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (n : ℕ) :
    curvedTransform (Real.log b) n = (b ^ n - 1) / Real.log b := by
  rw [curvedTransform_of_ne (Real.log_ne_zero_of_pos_of_ne_one hb hb1), mul_comm,
    Real.exp_nat_mul, Real.exp_log hb]

theorem phi_log (b : ℝ) (hb : 0 < b) (hb1 : b ≠ 1) :
    curvedTransform (Real.log b) 1 = (b - 1) / Real.log b ∧
      curvedTransform (Real.log b) 2 = (b ^ 2 - 1) / Real.log b ∧
      curvedTransform (Real.log b) 3 = (b ^ 3 - 1) / Real.log b := by
  have h1 := curvedTransform_log_natCast hb hb1 1
  have h2 := curvedTransform_log_natCast hb hb1 2
  have h3 := curvedTransform_log_natCast hb hb1 3
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The instance of main.tex Example 35: `y = (1, 2, 3)`, `c = (0, 0.3, 1.5)`, point masses. -/
noncomputable def convexModel : Model (Fin 3) (Fin 3) where
  law i := StdSimplex.single i
  cost := ![0, 3/10, 3/2]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![1, 2, 3]

theorem cost_convexModel : convexModel.cost = ![0, 3/10, 3/2] := rfl
theorem reward_convexModel : convexModel.reward = ![1, 2, 3] := rfl

theorem isConvexExample_convexModel : IsConvexExample convexModel := ⟨rfl, fun _ => rfl, rfl⟩

theorem expReward_convexModel (i : Fin 3) : expReward convexModel i = ![1, 2, 3] i :=
  expReward_eq_of_law_eq_single rfl

theorem expTransfer_convexModel (lam : ℝ) (i : Fin 3) :
    expTransfer convexModel lam i = curvedTransform lam (![1, 2, 3] i) :=
  payment_eq_of_law_eq_single rfl _

theorem isSetting_convexModel : IsSetting convexModel := by
  refine ⟨fun j => by fin_cases j <;> norm_num [reward_convexModel],
    ⟨fun i j h => ?_, fun i j h => ?_⟩, ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩
  · simp only [expReward_convexModel] at h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  · simp only [expReward_convexModel] at h
    revert h
    fin_cases i <;> fin_cases j <;> norm_num [cost_convexModel]
  · simp only [expReward_convexModel, cost_convexModel]
    fin_cases a <;> norm_num
  · have := ha 1
    simp only [expReward_convexModel, cost_convexModel] at this
    fin_cases a <;> first | rfl | norm_num at this

theorem log4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

/-- main.tex Example 35: `Φ(log 4) = (3, 15, 63)/log 4`. -/
theorem expTransfer_convexModel_log4 :
    expTransfer convexModel (Real.log 4) 0 = 3 / Real.log 4 ∧
      expTransfer convexModel (Real.log 4) 1 = 15 / Real.log 4 ∧
      expTransfer convexModel (Real.log 4) 2 = 63 / Real.log 4 := by
  obtain ⟨h1, h2, h3⟩ := phi_log 4 (by norm_num) (by norm_num)
  simp only [expTransfer_convexModel]
  norm_num [h1, h2, h3]

/-- At `(log 4/40, log 4)` the agent is indifferent among all three actions (main.tex). -/
theorem agentUtility_convexModel_log4 (b : Fin 3) :
    convexModel.agentUtility (curvedWage convexModel (Real.log 4 / 40) (Real.log 4)) b =
      3 / 40 := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_convexModel_log4
  have hL := log4_pos.ne'
  rw [agentUtility_curvedWage]
  fin_cases b <;> simp [h0, h1, h2, cost_convexModel] <;> field_simp <;> norm_num

theorem agentLine_convexModel_log4 (b : Fin 3) :
    Real.log 4 / 40 * expTransfer convexModel (Real.log 4) b - convexModel.cost b = 3 / 40 := by
  rw [← agentUtility_curvedWage]
  exact agentUtility_convexModel_log4 b

/-- Action `1` (main.tex's action 2) is on the welfare envelope at `(log 4/40, log 4)`: the three
lines tie at `3/40`, and action `1` has the highest welfare `1.7`. -/
theorem onUpperEnvelopeWelfare_convexModel_log4 :
    OnUpperEnvelopeWelfare (expTransfer convexModel (Real.log 4)) (expReward convexModel)
      convexModel.cost (Real.log 4 / 40) 1 := by
  refine ⟨by rw [agentLine_convexModel_log4]; norm_num,
    fun b => by rw [agentLine_convexModel_log4, agentLine_convexModel_log4], fun b _ => ?_⟩
  simp only [expReward_convexModel, cost_convexModel]
  fin_cases b <;> norm_num

/-- DRT's slope tie-break (`OnUpperEnvelope` with slopes `Φ(log 4)`) does not select action `1`:
action `2` ties it and has a larger slope. -/
theorem not_onUpperEnvelope_convexModel_log4 :
    ¬ OnUpperEnvelope (expTransfer convexModel (Real.log 4)) convexModel.cost
      (Real.log 4 / 40) 1 := by
  obtain ⟨-, h1, h2⟩ := expTransfer_convexModel_log4
  have hL := log4_pos
  intro h
  have := h.2.2 2 (by rw [agentLine_convexModel_log4, agentLine_convexModel_log4])
  rw [h1, h2, div_le_div_iff_of_pos_right hL] at this
  norm_num at this

/-- So the contract `(log 4/40, log 4)` implements action `1`. -/
theorem implements_convexModel_log4 :
    Implements convexModel (curvedWage convexModel (Real.log 4 / 40) (Real.log 4)) 1 :=
  (implements_curvedWage_iff_onUpperEnvelopeWelfare convexModel _ _ 1).2
    onUpperEnvelopeWelfare_convexModel_log4

end Example35

end PortLemma2

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`, `α* = 3 ln 2/13`: actions 0 and 1 tie
-- for the agent (`3/13`) and the principal prefers 0 (`10/13 > 7/26`), so 0 is implemented, but
-- the envelope (ties to the highest slope) selects 1.
/-- **Port of DRT Lemma 2 (fixed λ).** (PORTING #13.) For `α ∈ [0, 1]`, the curved contract
`(α, λ)` implements `a` iff `a` is on the upper envelope of the lines `α Φ_b(λ) − c_b` (ties to
the highest slope).

The envelope's tie-break uses the slope `Φ(λ)` (orchestrator decision 3). DRT's "highest `R_a`"
carries both roles of `R`, and DRT justify it by the principal's choice (Lemma 2's proof). Under
curved contracts the principal breaks agent ties by welfare `R − c` (at a tie, maximizing
`R − αΦ` is maximizing `R − c`), which can differ from the highest slope; that difference is the
whole reason this port is expected false. The "principal tie-break" reading is stated as
`port_lemma2_welfare` (auditor D, round 1, S3; C3 decision). -/
def port_lemma2 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ a : A,
      (Implements M (curvedWage M α lam) a ↔ OnUpperEnvelope (expTransfer M lam) M.cost α a)

theorem port_lemma2_verdict : ¬ port_lemma2 := by
  -- Witness: main.tex Example 35 (`IsSetting`) at `λ = log 4`, `α = log 4/40 ∈ [0, 1]`, action
  -- `1`: the three agent lines tie at `3/40`; the principal (welfare tie-break) picks action `1`,
  -- which is implemented, but the slope tie-break picks action `2`.
  intro h
  have hα : Real.log 4 / 40 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos PortLemma2.log4_pos (by norm_num)).le, by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      rw [div_le_one (by norm_num)]; linarith⟩
  exact PortLemma2.not_onUpperEnvelope_convexModel_log4
    ((h PortLemma2.convexModel PortLemma2.isSetting_convexModel _ _ hα 1).1
      PortLemma2.implements_convexModel_log4)

/-- **Variant of port `port_lemma2`; not in DRT.** DRT Lemma 2 ported with the **principal's**
tie-break: for `α ∈ [0, 1]`, the curved contract `(α, λ)` implements `a` iff `a` is on the upper
envelope of the lines `α Φ_b(λ) − c_b`, with ties going to the highest welfare `R_b − c_b`
(`OnUpperEnvelopeWelfare`), which is what `Implements` selects. Hypotheses and the range of `α`
are those of `port_lemma2`.

It is definitional: the equivalence holds for every `α` and every model, with no setting
hypothesis (proved in Lean by auditors A and C, round 2); at `λ = 0`, under A2 and
`α ∈ [0, 1]`, `OnUpperEnvelopeWelfare` coincides with DRT's `OnUpperEnvelope` (auditor C,
round 2), so this is exactly DRT Lemma 2 at `λ = 0` (unfold `Implements`: at an agent tie, the principal's
`R_b − α Φ_b(λ)` differs from `R_b − c_b` by the common envelope value). It isolates the envelope's
slope tie-break as the only failure of `port_lemma2` (auditor C's witness W at `λ = ln 2`: actions
0 and 1 tie for the agent, the principal prefers 0, the slope tie-break selects 1; auditor D,
round 1, S3). -/
def port_lemma2_welfare : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ a : A,
      (Implements M (curvedWage M α lam) a ↔
        OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a)

theorem port_lemma2_welfare_verdict : port_lemma2_welfare :=
  fun M _ lam α _ a => PortLemma2.implements_curvedWage_iff_onUpperEnvelopeWelfare M α lam a

end CurvedContracts
