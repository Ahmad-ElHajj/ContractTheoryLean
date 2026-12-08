/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Results.PortLemma2
public import LinearContractTheory.Prelims

/-!
# Sanity checks for the definitions of the Stage C Showcase

Proved facts (no `sorry`) that pin down the definitions of `CurvedContracts/Showcase.lean`
(statement audit, auditor A). They are not claims of `main.tex` or ports of DRT claims; they
check that each definition means what its docstring and its source say, and that the
curved objects reduce to the DRT-Lean objects at `λ = 0`.

* `φ_λ`: `curvedTransform_zero_left` (`φ_0 = id`), `curvedTransform_zero_right` (`φ_λ(0) = 0`),
  `curvedTransform_pos`, `curvedTransform_strictMono`.
* The contract: `curvedWage_zero` (`= linearWage` at `λ = 0`), `payment_curvedWage`
  (`α Φ_a(λ)`), `agentUtility_curvedWage`, `profit_curvedWage`, `limitedLiability_curvedWage`.
* Transfers: `expTransfer_zero` (`Φ_a(0) = R_a`), `expTransfer_eq_mgf` (`Φ = (M − 1)/λ`),
  `mgf_pos`, `expTransfer_eq_curvedTransform_certaintyEquiv` (`Φ = φ_λ(κ)`), `survival_of_neg`.
* `Λ_a`, `λ̄_a`: `mem_curvatureSet_iff`, `zero_mem_curvatureSet_iff`,
  `curvatureThreshold_eq_bot_iff`, `curvatureThreshold_eq_top_of_eq_univ`, `curvatureThreshold_coe`.
* `P_a(λ)`: `isLeast_minCurvedShare` (the infimum is attained on `Λ_a`), `minCurvedPayment_eq`
  (`P = α_min Φ`), `minCurvedPayment_of_notMem` (the junk value off `Λ_a`).
* Values: `CURat_zero` (`= ALG`), `ALG_le_CUR`, `CUR_le_OPT`, `CUR_le_MON`, `CUR_eq_iSup_CURat`.
* Ports at `λ = 0`: `curvedImpl_zero`, `Ncurved_zero`, `minShareCurved_zero`, `chainShareCurved_zero`,
  `isCurvedImplEnum_zero_iff`, `affineCurvedWage_zero`, `N_le_NcurvedAny`, and the ambiguous-setting
  objects (`isOptimalCurvedAt_zero_iff`, `worstCaseAt_zero`, …).
* Orders: `isTP2_iff` (TP₂ is index-ordered MLR), `expReward_eq_of_isMeanPreservingSpread`,
  `signChanges_id`, `UniqueBindingConstraint.minCurvedShare_eq`,
  `onLowerHullIncreasing_of_mem_curvatureSet`.
* Derived models: `expReward_noisyModel`, `expReward_shiftedModel`, `expReward_scaledModel`.
* The instances of main.tex's examples exist and have the stated values: Example 35
  (`convexModel`: `Φ(log 4)`, `log 4 ∈ Λ_2`, `log 8 ∉ Λ_2`, `α* = log 4/40`, `P_2 = 3/8`,
  `U_2 = 13/8`, `detPayment`), Example 36 (`concaveModel`, support extremes), Example 37
  (`nonmonoModel`, weak setting but not A1), Example 20 (`disconnectedModel`:
  `0 ∉ Λ_2`, `log 3 ∈ Λ_2`, `log(3/2) ∉ Λ_2`, `log(1/2) ∈ Λ_2`), Remark 23.
* Round 2 (junk values now recorded in docstrings): `expTransfer_eq_zero_iff` (`Φ_a(λ) = 0 ↔
  R_a = 0` for nonnegative rewards), `transferRatio_of_expReward_eq_zero`,
  `curvatureElasticity_of_expReward_eq_zero`, `indiffShareCurved_of_eq`, `curvedUtility_of_notMem`.
* Round 2 (`OnUpperEnvelopeWelfare`): `implements_curvedWage_iff_onUpperEnvelopeWelfare` (it is
  exactly `Implements`, for every `α`, `λ`), `implements_linearWage_iff_onUpperEnvelopeWelfare`
  (`λ = 0`), `onUpperEnvelopeWelfare_iff_onUpperEnvelope` (equal to DRT's `OnUpperEnvelope` for
  `α < 1`), `onUpperEnvelopeWelfare_one_iff` (also at `α = 1`, under A2), a difference at `α > 1`,
  and Example 35 at `(log 4/40, log 4)`: the welfare envelope selects action `1`
  (`implements_convexModel_log4`, payoff `13/8`), the slope envelope selects action `2`
  (`onUpperEnvelope_convexModel_log4`), so `¬ port_lemma2` (an `example`).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory

namespace CurvedContracts.DefinitionTests

variable {A O K : Type*}

/-! ## The transformation `φ_λ` -/

theorem curvedTransform_zero_left (y : ℝ) : curvedTransform 0 y = y := by
  simp [curvedTransform]

theorem curvedTransform_of_ne {lam : ℝ} (h : lam ≠ 0) (y : ℝ) :
    curvedTransform lam y = (Real.exp (lam * y) - 1) / lam := by
  simp [curvedTransform, h]

theorem curvedTransform_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

/-- `φ_λ` is strictly increasing on all of `ℝ`, for every `λ`. -/
theorem curvedTransform_strictMono (lam : ℝ) : StrictMono (curvedTransform lam) := by
  intro y y' hyy'
  rcases lt_trichotomy lam 0 with h | h | h
  · rw [curvedTransform_of_ne h.ne, curvedTransform_of_ne h.ne, div_lt_div_right_of_neg h]
    have : Real.exp (lam * y') < Real.exp (lam * y) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left hyy' h)
    linarith
  · subst h; simpa [curvedTransform_zero_left] using hyy'
  · rw [curvedTransform_of_ne h.ne', curvedTransform_of_ne h.ne', div_lt_div_iff_of_pos_right h]
    have : Real.exp (lam * y) < Real.exp (lam * y') :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hyy' h)
    linarith

theorem curvedTransform_pos {lam y : ℝ} (hy : 0 < y) : 0 < curvedTransform lam y := by
  simpa [curvedTransform_zero_right] using curvedTransform_strictMono lam hy

theorem curvedTransform_nonneg {lam y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  simpa [curvedTransform_zero_right] using (curvedTransform_strictMono lam).monotone hy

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

/-! ## The curved contract -/

theorem curvedWage_zero (M : Model A O) (α : ℝ) : curvedWage M α 0 = linearWage M α := by
  funext j; simp [curvedWage, linearWage, curvedTransform_zero_left]

theorem curvedWage_zero_share (M : Model A O) (lam : ℝ) : curvedWage M 0 lam = 0 := by
  funext j; simp [curvedWage]

/-- The curved contract `(α, λ)` on `M` is the linear contract `α` on `G_λ` (main.tex §4). -/
example (M : Model A O) (α lam : ℝ) :
    linearWage (transformedModel M lam) α = curvedWage M α lam := rfl

theorem limitedLiability_curvedWage (M : Model A O) {α : ℝ} (lam : ℝ) (hα : 0 ≤ α)
    (hr : ∀ j, 0 ≤ M.reward j) : Model.LimitedLiability (curvedWage M α lam) :=
  fun j => mul_nonneg hα (curvedTransform_nonneg (hr j))

theorem monotone_curvedWage [Preorder O] (M : Model A O) {α : ℝ} (lam : ℝ) (hα : 0 ≤ α)
    (hm : Monotone M.reward) : Monotone (curvedWage M α lam) :=
  fun _ _ hjj' =>
    mul_le_mul_of_nonneg_left ((curvedTransform_strictMono lam).monotone (hm hjj')) hα

/-! ## Expected transfer and the auxiliary quantities -/

section Transfer

variable [Fintype O] (M : Model A O)

/-- The curved contract pays `α Φ_a(λ)` in expectation at `a`. -/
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

theorem expTransfer_zero (a : A) : expTransfer M 0 a = expReward M a := by
  simp [expTransfer, expReward, curvedTransform_zero_left]

theorem expTransfer_nonneg (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) (a : A) :
    0 ≤ expTransfer M lam a :=
  Finset.sum_nonneg fun j _ => mul_nonneg ((M.law a).nonneg j) (curvedTransform_nonneg (hr j))

/-- main.tex §1: `Φ_a(λ) = (M_a(λ) − 1)/λ` for `λ ≠ 0`. -/
theorem expTransfer_eq_mgf {lam : ℝ} (h : lam ≠ 0) (a : A) :
    expTransfer M lam a = (mgf M lam a - 1) / lam := by
  have h1 := (M.law a).total_of_fintype
  simp only [expTransfer, mgf, Model.payment, expectedUtility, curvedTransform_of_ne h]
  rw [eq_div_iff h, Finset.sum_mul]
  calc ∑ j, (M.law a).weights j * ((Real.exp (lam * M.reward j) - 1) / lam) * lam
      = ∑ j, ((M.law a).weights j * Real.exp (lam * M.reward j) - (M.law a).weights j) :=
        Finset.sum_congr rfl fun _ _ => by field_simp
    _ = _ := by rw [Finset.sum_sub_distrib, h1]

theorem mgf_zero (a : A) : mgf M 0 a = 1 := by
  simpa [mgf] using M.payment_const 1 a

/-- `M_a(λ) > 0`, so `certaintyEquiv` never takes `log` of a nonpositive number. -/
theorem mgf_pos (lam : ℝ) (a : A) : 0 < mgf M lam a := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < (M.law a).weights j := by
    by_contra! h
    have h1 := (M.law a).total_of_fintype
    have : ∑ j, (M.law a).weights j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    linarith
  exact Finset.sum_pos' (fun i _ => mul_nonneg ((M.law a).nonneg i) (Real.exp_pos _).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (Real.exp_pos _)⟩

theorem moment_zero (a : A) : moment M 0 a = 1 := by
  simpa [moment] using M.payment_const 1 a

theorem moment_one (a : A) : moment M 1 a = expReward M a := by
  simp [moment, expReward]

theorem certaintyEquiv_zero (a : A) : certaintyEquiv M 0 a = expReward M a := by
  simp [certaintyEquiv]

/-- Remark 8's identity `Φ = φ_λ(κ)` holds for the definitions (a pin on `certaintyEquiv`). -/
theorem expTransfer_eq_curvedTransform_certaintyEquiv (lam : ℝ) (a : A) :
    expTransfer M lam a = curvedTransform lam (certaintyEquiv M lam a) := by
  by_cases h : lam = 0
  · subst h; rw [certaintyEquiv_zero, curvedTransform_zero_left, expTransfer_zero]
  · simp only [certaintyEquiv, h, ↓reduceIte]
    rw [expTransfer_eq_mgf M h, curvedTransform_of_ne h, mul_div_cancel₀ _ h,
      Real.exp_log (mgf_pos M lam a)]

/-- `S_a(s) = Pr[x > s]` is `1` below the (nonnegative) support. -/
theorem survival_of_neg (hr : ∀ j, 0 ≤ M.reward j) (a : A) {s : ℝ} (hs : s < 0) :
    survival M a s = 1 := by
  rw [survival, Finset.filter_true_of_mem fun j _ => hs.trans_le (hr j)]
  exact (M.law a).total_of_fintype

/-- Under a point mass at `o`, `S_a(s) = 1[x_o > s]` (strict inequality). -/
theorem survival_of_single [DecidableEq O] {a : A} {o : O} (h : M.law a = StdSimplex.single o)
    (s : ℝ) : survival M a s = if s < M.reward o then 1 else 0 := by
  simp [survival, h, Finsupp.single_apply]

end Transfer

/-! ## `Λ_a` and `λ̄_a` -/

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

theorem zero_mem_curvatureSet_of_mem_linImpl {a : A} (ha : a ∈ linImpl M) :
    (0 : ℝ) ∈ curvatureSet M a := by
  obtain ⟨α, hα, himp⟩ := ha
  exact (zero_mem_curvatureSet_iff M).2 ⟨α, hα.1, himp.1.1⟩

/-- `λ̄_a = −∞` exactly when `Λ_a = ∅`. -/
theorem curvatureThreshold_eq_bot_iff {a : A} :
    curvatureThreshold M a = ⊥ ↔ curvatureSet M a = ∅ := by
  simp only [curvatureThreshold, sSup_eq_bot, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, EReal.coe_ne_bot, Set.eq_empty_iff_forall_notMem]

theorem le_curvatureThreshold {lam : ℝ} {a : A} (h : lam ∈ curvatureSet M a) :
    (lam : EReal) ≤ curvatureThreshold M a :=
  le_sSup (Set.mem_image_of_mem _ h)

/-- `λ̄_a = +∞` when `Λ_a = ℝ`. -/
theorem curvatureThreshold_eq_top_of_eq_univ {a : A} (h : curvatureSet M a = Set.univ) :
    curvatureThreshold M a = ⊤ := by
  refine eq_top_iff.2 (le_sSup_iff.2 fun b hb => ?_)
  induction b using EReal.rec with
  | bot => exact absurd (hb ⟨0, by simp [h], rfl⟩) (by simp)
  | coe r =>
    have : ((r + 1 : ℝ) : EReal) ≤ r := hb ⟨r + 1, by simp [h], rfl⟩
    norm_cast at this; linarith
  | top => exact le_rfl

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

/-! ## The implementing share and the minimal payment -/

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

/-- Off `Λ_a`, both `P_a(λ)` and the implementing share are the junk value `0` (so every claim
using them must assume `λ ∈ Λ_a`). -/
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

end CurvatureSet

/-! ## `CURat`, `CUR` -/

section Values

variable [Fintype O] (M : Model A O)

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

theorem isLUB_CURat (lam : ℝ) :
    IsLUB {payoff M (curvedWage M α lam) | (α : ℝ) (_ : 0 ≤ α)} (CURat M lam) :=
  isLUB_csSup ⟨_, 0, le_rfl, rfl⟩
    ⟨∑ a, |welfare M a|, by rintro _ ⟨α, -, rfl⟩; exact payoff_le _⟩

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

/-- `CUR = sup_λ CURat λ` (main.tex §6: `CUR = sup_λ U*(λ)`). -/
theorem CUR_eq_iSup_CURat : CUR M = ⨆ lam : ℝ, CURat M lam := by
  have hb : BddAbove (Set.range fun lam => CURat M lam) :=
    ⟨CUR M, by rintro _ ⟨lam, rfl⟩; exact CURat_le_CUR M lam⟩
  refine le_antisymm ((isLUB_CUR M).2 ?_) (ciSup_le fun lam => CURat_le_CUR M lam)
  rintro _ ⟨α, lam, hα, rfl⟩
  exact ((isLUB_CURat M lam).1 ⟨α, hα, rfl⟩).trans (le_ciSup hb lam)

theorem IsSetting.ALG_le_CUR_le_OPT (hM : IsSetting M) : ALG M ≤ CUR M ∧ CUR M ≤ OPT M :=
  ⟨ALG_le_CUR M, CUR_le_OPT M hM.1⟩

end Values

/-! ## The port objects at `λ = 0` -/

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
  funext j; simp [affineCurvedWage, affineWage, curvedTransform_zero_left]

theorem N_le_NcurvedAny [Finite A] : N M ≤ NcurvedAny M := by
  rw [N, NcurvedAny, ← curvedImpl_zero]
  exact Set.ncard_le_ncard (Set.subset_iUnion (curvedImpl M) 0) (Set.toFinite _)

end Ports

section Ambiguous

variable [Fintype O] (S : AmbiguousSetting A O)

example (F : A → StdSimplex ℝ O) (α lam : ℝ) :
    curvedWage (S.toModel F) α lam = S.curvedContract α lam := rfl

example (F : A → StdSimplex ℝ O) (α₀ α₁ lam : ℝ) :
    affineCurvedWage (S.toModel F) α₀ α₁ lam = S.affineCurvedContract α₀ α₁ lam := rfl

omit [Fintype O] in
theorem curvedContract_zero (α : ℝ) : S.curvedContract α 0 = S.linearContract α := by
  funext j
  simp [AmbiguousSetting.curvedContract, AmbiguousSetting.linearContract,
    curvedTransform_zero_left]

/-- Reading B at `λ = 0` with `T = R` is DRT's compatibility. -/
theorem compatibleAt_zero_iff (F : A → StdSimplex ℝ O) :
    S.CompatibleAt 0 S.expReward F ↔ S.Compatible F := by
  simp only [AmbiguousSetting.CompatibleAt, curvedTransform_zero_left, and_iff_left_iff_imp]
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

/-! ## TP₂ is index-ordered MLR -/

/-- `IsTP2` says: for actions `a < a'` (index order, not cost order), the likelihood ratio
`F_{a'}/F_a` is increasing in the outcome index (DRT's `LikelihoodRatioMonotone`). -/
theorem isTP2_iff [LinearOrder A] [LinearOrder O] (M : Model A O) :
    IsTP2 M ↔ ∀ a a' : A, a < a' →
      LikelihoodRatioMonotone (M.law a').weights (M.law a).weights := by
  constructor
  · intro h a a' haa' j j' hjj'
    have hr : StrictMono (![a, a'] : Fin 2 → A) := by
      rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using haa'
    have hs : StrictMono (![j, j'] : Fin 2 → O) := by
      rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using hjj'
    have := h (OrderEmbedding.ofStrictMono _ hr) (OrderEmbedding.ofStrictMono _ hs)
    rw [Matrix.det_fin_two] at this
    simp [lawMatrix] at this
    linarith
  · intro h r s
    have hr : r 0 < r 1 := r.strictMono (by decide)
    have hs : s 0 < s 1 := s.strictMono (by decide)
    have := h _ _ hr (s 0) (s 1) hs
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, lawMatrix]
    linarith

/-- The MLRP law matrix `((2/3, 1/3), (1/3, 2/3))` is TP₂ … -/
example (M : Model (Fin 2) (Fin 2)) (h0 : ∀ o, (M.law 0).weights o = ![2/3, 1/3] o)
    (h1 : ∀ o, (M.law 1).weights o = ![1/3, 2/3] o) : IsTP2 M := by
  rw [isTP2_iff]
  intro a a' haa' j j' hjj'
  fin_cases a <;> fin_cases a' <;> fin_cases j <;> fin_cases j' <;> simp_all
  norm_num

/-- … and its row swap is not. -/
example (M : Model (Fin 2) (Fin 2)) (h0 : ∀ o, (M.law 0).weights o = ![1/3, 2/3] o)
    (h1 : ∀ o, (M.law 1).weights o = ![2/3, 1/3] o) : ¬ IsTP2 M := by
  rw [isTP2_iff]
  intro h
  have := h 0 1 (by decide) 0 1 (by decide)
  simp [h0, h1] at this
  norm_num at this

/-- With two actions there is no `3 × 3` minor, so TP₃ is TP₂. -/
example [LinearOrder O] [Fintype O] (M : Model (Fin 2) O) : IsTP3 M ↔ IsTP2 M := by
  refine ⟨And.left, fun h => ⟨h, fun r _ => ?_⟩⟩
  have := Fintype.card_le_of_injective r r.injective
  simp at this

/-! ## Stochastic orders and sign changes -/

section Orders

variable [Fintype O] (M : Model A O)

/-- A mean-preserving spread (convex order) has the same mean. -/
theorem expReward_eq_of_isMeanPreservingSpread {i k : A} (h : IsMeanPreservingSpread M i k) :
    expReward M i = expReward M k := by
  have h1 := h id (convexOn_id convex_univ)
  have h2 := h (fun y => -y) (concaveOn_id convex_univ).neg
  simp only [expReward, id] at h1 h2 ⊢
  have e : ∀ b, M.payment (fun j => -M.reward j) b = -M.payment M.reward b := fun b => by
    simp [Model.payment, expectedUtility, Finset.sum_neg_distrib]
  rw [e, e] at h2
  exact le_antisymm (by linarith) h1

theorem isMeanPreservingSpread_refl (i : A) : IsMeanPreservingSpread M i i := fun _ _ => le_rfl

theorem rewardDominates_refl (i : A) : RewardDominates M i i := fun _ => le_rfl

end Orders

theorem signChanges_const_pos : signChanges (fun _ => (1 : ℝ)) = 0 := by
  refine le_antisymm (iSup_le fun r => iSup_le fun s => iSup_le fun h => ?_) bot_le
  rcases r with _ | r
  · simp
  · have := h.2 0; norm_num at this

/-- The identity changes sign exactly once (zeros are skipped, alternation is strict). -/
theorem signChanges_id : signChanges id = 1 := by
  refine le_antisymm (iSup_le fun r => iSup_le fun s => iSup_le fun h => ?_) ?_
  · rcases r with _ | _ | r
    · simp
    · simp
    · exfalso
      have h0 := h.2 0
      have h1 := h.2 1
      have m01 : s 0 < s 1 := h.1 (by simp)
      have m12 : s 1 < s 2 := h.1 (by
        simp [Fin.lt_def, Nat.mod_eq_of_lt (show 2 < r + 1 + 1 + 1 by omega)])
      simp only [id] at h0 h1
      have e0 : (Fin.castSucc (0 : Fin (r + 2))) = 0 := rfl
      have e1 : (Fin.succ (0 : Fin (r + 2))) = 1 := rfl
      have e2 : (Fin.castSucc (1 : Fin (r + 2))) = 1 := by ext; simp
      have e3 : (Fin.succ (1 : Fin (r + 2))) = 2 := by ext; simp
      rw [e0, e1] at h0; rw [e2, e3] at h1
      rcases le_or_gt (s 1) 0 with h1' | h1'
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (m01.trans_le h1').le h1']
      · nlinarith [mul_pos h1' (h1'.trans m12)]
  · refine le_iSup_of_le 1 (le_iSup_of_le ![-1, 1] (le_iSup_of_le ⟨?_, ?_⟩ le_rfl))
    · rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; norm_num
    · intro q; fin_cases q; norm_num

/-! ## Unique binding constraint and the lower hull -/

section Hull

variable [Fintype O] (M : Model A O)

/-- `UniqueBindingConstraint` makes `i` a best response at `α₀ = α_{k,i}(λ)` and at no smaller
share: `α₀` is the implementing share `minCurvedShare`. -/
theorem UniqueBindingConstraint.minCurvedShare_eq {lam : ℝ} {i k : A}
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

/-- `λ`-implementability puts `(Φ_a, c_a)` on the increasing part of the lower convex hull (the
direction of main.tex Prop 13(a) that fixes the orientation of `OnLowerHullIncreasing`). -/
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

/-- A point strictly above the chord of its neighbours is not on the lower hull. -/
example : ¬ OnLowerHullIncreasing (![(0, 0), (1, 1), (2, 1)] : Fin 3 → ℝ × ℝ) 1 := by
  intro h
  set P : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 1), (2, 1)]
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Set.range P) := subset_convexHull ℝ _ ⟨0, rfl⟩
  have h2 : ((2 : ℝ), (1 : ℝ)) ∈ convexHull ℝ (Set.range P) := subset_convexHull ℝ _ ⟨2, rfl⟩
  have hm : ((1 : ℝ), (1/2 : ℝ)) ∈ convexHull ℝ (Set.range P) := by
    have := (convex_convexHull ℝ _) h0 h2 (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    convert this using 1
    ext <;> simp
  have := h _ hm (by simp [P])
  simp [P] at this
  norm_num at this

end Hull

theorem IsSetting.isWeakSetting [Fintype O] {M : Model A O} (h : IsSetting M) :
    IsWeakSetting M :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-! ## Derived models -/

theorem isDeterministic_of_single {M : Model A O} (σ : A → O) [DecidableEq O]
    (h : ∀ a, M.law a = StdSimplex.single (σ a)) :
    IsDeterministic M (fun a => M.reward (σ a)) := by
  intro a j hj
  rw [h a] at hj
  simp [Finsupp.single_apply] at hj
  subst hj; rfl

section Derived

variable [Fintype O] (M : Model A O)

theorem expReward_shiftedModel (s : ℝ) (a : A) :
    expReward (shiftedModel M s) a = expReward M a + s := by
  have := M.payment_const s a
  simp only [expReward, shiftedModel, Model.payment, expectedUtility, mul_add,
    Finset.sum_add_distrib] at this ⊢
  rw [this]

theorem expReward_scaledModel (k : ℝ) (hk : 0 ≤ k) (a : A) :
    expReward (scaledModel M k hk) a = k * expReward M a := by
  simp only [expReward, scaledModel, Model.payment, expectedUtility, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem prodLaw_weights [Fintype K] (μ : StdSimplex ℝ O) (ν : StdSimplex ℝ K) (p : O × K) :
    (prodLaw μ ν).weights p = μ.weights p.1 * ν.weights p.2 := by
  simp [prodLaw]

/-- The noisy model adds the mean of the noise to every expected reward. -/
theorem expReward_noisyModel [Fintype K] (ν : StdSimplex ℝ K) (z : K → ℝ) (a : A) :
    expReward (noisyModel M ν z) a = expReward M a + expectedUtility z ν := by
  have hμ := (M.law a).total_of_fintype
  have hν := ν.total_of_fintype
  simp only [expReward, Model.payment, expectedUtility, noisyModel, prodLaw_weights,
    Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hν, mul_one]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hμ, one_mul]

end Derived

/-! ## main.tex Example 35 (convex) -/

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

/-- Example 35 satisfies the hypotheses of main.tex Thm 17. -/
theorem isDetSetting_convexModel : IsDetSetting convexModel ![1, 2, 3] := by
  refine ⟨isSetting_convexModel, fun a j hj => ?_, ?_, ?_⟩
  · simp [convexModel, Finsupp.single_apply] at hj
    subst hj; rfl
  · rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> norm_num
  · rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> norm_num [cost_convexModel]

/-- Action 2 is linearly implementable (`α = 0.3`). -/
theorem zero_mem_curvatureSet_convexModel : (0 : ℝ) ∈ curvatureSet convexModel 1 := by
  refine (mem_curvatureSet_iff _).2 ⟨3/10, by norm_num, fun b => ?_⟩
  fin_cases b <;> norm_num [expTransfer_convexModel, curvedTransform_zero_left, cost_convexModel]

section Log4

local notation "L4" => Real.log 4

theorem log4_pos : 0 < L4 := Real.log_pos (by norm_num)

/-- main.tex Example 35: `Φ(log 4) = (3, 15, 63)/log 4`. -/
theorem expTransfer_convexModel_log4 :
    expTransfer convexModel L4 0 = 3 / L4 ∧ expTransfer convexModel L4 1 = 15 / L4 ∧
      expTransfer convexModel L4 2 = 63 / L4 := by
  obtain ⟨h1, h2, h3⟩ := phi_log 4 (by norm_num) (by norm_num)
  simp only [expTransfer_convexModel]
  norm_num [h1, h2, h3]

/-- At `(α*, λ*) = (log 4/40, log 4)` the contract pays `(0.075, 0.375, 1.575)`. -/
theorem curvedWage_convexModel_log4 :
    curvedWage convexModel (L4 / 40) L4 = ![3/40, 15/40, 63/40] := by
  obtain ⟨h1, h2, h3⟩ := phi_log 4 (by norm_num) (by norm_num)
  have hL := log4_pos.ne'
  funext j
  fin_cases j <;> norm_num [curvedWage, reward_convexModel, h1, h2, h3]

/-- At `(log 4/40, log 4)` the agent is indifferent among all three actions (main.tex). -/
theorem agentUtility_convexModel_log4 (b : Fin 3) :
    convexModel.agentUtility (curvedWage convexModel (L4 / 40) L4) b = 3 / 40 := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_convexModel_log4
  have hL := log4_pos.ne'
  rw [agentUtility_curvedWage]
  fin_cases b <;> simp [h0, h1, h2, cost_convexModel] <;> field_simp <;> norm_num

theorem log4_mem_curvatureSet_convexModel : L4 ∈ curvatureSet convexModel 1 :=
  ⟨L4 / 40, (div_pos log4_pos (by norm_num)).le, fun b => by
    rw [agentUtility_convexModel_log4, agentUtility_convexModel_log4]⟩

/-- The implementing share at `λ = log 4` is `α* = log 4/40` (main.tex Example 35). -/
theorem minCurvedShare_convexModel_log4 : minCurvedShare convexModel L4 1 = L4 / 40 := by
  obtain ⟨h0, h1, -⟩ := expTransfer_convexModel_log4
  have hL := log4_pos
  refine IsLeast.csInf_eq ⟨⟨(div_pos hL (by norm_num)).le, fun b => ?_⟩, fun α hα => ?_⟩
  · rw [agentUtility_convexModel_log4, agentUtility_convexModel_log4]
  · have := hα.2 0
    rw [agentUtility_curvedWage, agentUtility_curvedWage, h0, h1] at this
    simp only [cost_convexModel] at this
    norm_num at this
    have e : α * (15 / L4) - α * (3 / L4) = 12 * (α / L4) := by ring
    have h' : 3 / 120 ≤ α / L4 := by linarith
    have := (le_div_iff₀ hL).1 h'
    linarith

/-- `P_2(log 4) = 0.3 (1 + e^{−log 4}) = 3/8` (main.tex Example 35). -/
theorem minCurvedPayment_convexModel_log4 : minCurvedPayment convexModel L4 1 = 3 / 8 := by
  rw [minCurvedPayment_eq _ isSetting_convexModel.1 log4_mem_curvatureSet_convexModel,
    minCurvedShare_convexModel_log4, expTransfer_convexModel_log4.2.1]
  field_simp [log4_pos.ne']; norm_num

/-- `U_2(log 4) = 1.625 = 13/8` (main.tex Example 35's `CUR`). -/
theorem curvedUtility_convexModel_log4 : curvedUtility convexModel L4 1 = 13 / 8 := by
  rw [curvedUtility, minCurvedPayment_convexModel_log4, expReward_convexModel]
  norm_num

local instance : Unique {k : Fin 3 // k < 1} :=
  ⟨⟨⟨0, by decide⟩⟩, fun ⟨k, hk⟩ => Subtype.ext (Fin.ext (by
    have := Fin.lt_def.1 hk; simp at this; simp [this]))⟩

/-- `detPayment` (Thm 17(c)'s formula) agrees: `0.3/(1 − φ(1)/φ(2)) = 3/8` at `log 4`. -/
theorem detPayment_convexModel_log4 : detPayment convexModel ![1, 2, 3] 1 L4 = 3 / 8 := by
  obtain ⟨h1, h2, -⟩ := phi_log 4 (by norm_num) (by norm_num)
  rw [detPayment, ciSup_unique]
  show (convexModel.cost 1 - convexModel.cost 0) /
    (1 - curvedTransform L4 (![1, 2, 3] 0) / curvedTransform L4 (![1, 2, 3] 1)) = 3 / 8
  simp only [cost_convexModel]
  norm_num [h1, h2]
  field_simp [log4_pos.ne']
  norm_num

end Log4

/-- Above `log 4` action 2 is not implementable (main.tex: `Λ_2 = (−∞, log 4]`); test at `log 8`. -/
theorem log8_notMem_curvatureSet_convexModel : Real.log 8 ∉ curvatureSet convexModel 1 := by
  obtain ⟨h1, h2, h3⟩ := phi_log 8 (by norm_num) (by norm_num)
  rintro hmem
  obtain ⟨α, hα, hbr⟩ := (mem_curvatureSet_iff _).1 hmem
  have b0 := hbr 0
  have b2 := hbr 2
  simp only [expTransfer_convexModel, cost_convexModel] at b0 b2
  norm_num [h1, h2, h3] at b0 b2
  have e1 : α * (63 / Real.log 8) - α * (7 / Real.log 8) = 56 * (α / Real.log 8) := by ring
  have e2 : α * (511 / Real.log 8) - α * (63 / Real.log 8) = 448 * (α / Real.log 8) := by ring
  linarith

/-! ## main.tex Example 36 (concave) -/

/-- The gamble `G` of Example 36: reward `4` w.p. `1/4`, else `0`. -/
noncomputable def gambleLaw : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![3/4, 0, 1/4] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

theorem gambleLaw_weights (o : Fin 3) : gambleLaw.weights o = ![3/4, 0, 1/4] o := by
  rw [gambleLaw, simplexOfFun_weights]

/-- The instance of main.tex Example 36: `x = (0, 2, 4)`, `G = 0` (cost `0`), `A = 1` (cost
`1/2`, reward `2` surely). -/
noncomputable def concaveModel : Model (Fin 2) (Fin 3) where
  law := ![gambleLaw, StdSimplex.single 1]
  cost := ![0, 1/2]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 2, 4]

theorem cost_concaveModel : concaveModel.cost = ![0, 1/2] := rfl
theorem reward_concaveModel : concaveModel.reward = ![0, 2, 4] := rfl
theorem law_concaveModel : concaveModel.law 0 = gambleLaw ∧
    concaveModel.law 1 = StdSimplex.single 1 := ⟨rfl, rfl⟩

theorem isConcaveExample_concaveModel : IsConcaveExample concaveModel :=
  ⟨rfl, gambleLaw_weights, rfl, rfl⟩

theorem payment_concaveModel (t : Fin 3 → ℝ) :
    concaveModel.payment t 0 = 3/4 * t 0 + 1/4 * t 2 ∧ concaveModel.payment t 1 = t 1 := by
  refine ⟨?_, payment_eq_of_law_eq_single law_concaveModel.2 t⟩
  rw [Model.payment, law_concaveModel.1, gambleLaw, expectedUtility_simplexOfFun,
    Fin.sum_univ_three]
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
  simp [reward_concaveModel, curvedTransform_zero_right]
  ring

/-- The support extremes of `G` are `x̄ = 4` (probability `1/4`) and `x̲ = 0` (probability
`3/4`); the zero-weight outcome (reward `2`) is not in the support. -/
theorem topBottom_concaveModel :
    topReward concaveModel 0 = 4 ∧ topProb concaveModel 0 = 1/4 ∧
      bottomReward concaveModel 0 = 0 ∧ bottomProb concaveModel 0 = 3/4 := by
  have hw : ∀ o, (concaveModel.law 0).weights o = ![3/4, 0, 1/4] o := by
    rw [law_concaveModel.1]; exact gambleLaw_weights
  have hsupp : {j | 0 < (concaveModel.law 0).weights j} = {0, 2} := by
    ext j; fin_cases j <;> norm_num [hw]
  have himg : concaveModel.reward '' {j | 0 < (concaveModel.law 0).weights j} = {0, 4} := by
    rw [hsupp, Set.image_pair]; norm_num [reward_concaveModel]
  have ht : topReward concaveModel 0 = 4 := by
    rw [topReward, himg, csSup_pair]; norm_num
  have hb : bottomReward concaveModel 0 = 0 := by
    rw [bottomReward, himg, csInf_pair]; norm_num
  refine ⟨ht, ?_, hb, ?_⟩
  · rw [topProb, ht, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [hw, reward_concaveModel]
  · rw [bottomProb, hb, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [hw, reward_concaveModel]

/-- The safe action is linearly implementable (`α = 1/2`, a tie with the gamble). -/
theorem zero_mem_curvatureSet_concaveModel : (0 : ℝ) ∈ curvatureSet concaveModel 1 := by
  obtain ⟨e0, e1⟩ := expTransfer_concaveModel 0
  refine (mem_curvatureSet_iff _).2 ⟨1/2, by norm_num, fun b => ?_⟩
  fin_cases b <;> norm_num [e0, e1, curvedTransform_zero_left, cost_concaveModel]

/-- The concave instance is not TP₂ (columns `(1, 2)`), so `IsTP2` is not vacuous. -/
theorem not_isTP2_concaveModel : ¬ IsTP2 concaveModel := by
  intro h
  have hs : StrictMono (![1, 2] : Fin 2 → Fin 3) := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; decide
  have := h (OrderEmbedding.ofStrictMono id strictMono_id) (OrderEmbedding.ofStrictMono _ hs)
  rw [Matrix.det_fin_two] at this
  have hw : ∀ o, (concaveModel.law 0).weights o = ![3/4, 0, 1/4] o := by
    rw [law_concaveModel.1]; exact gambleLaw_weights
  simp [lawMatrix, hw, law_concaveModel.2] at this
  norm_num at this

/-! ## main.tex Example 37 (non-monotone) -/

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

theorem isNonmonoExample_nonmonoModel : IsNonmonoExample nonmonoModel :=
  ⟨rfl, rfl, rfl, fun o => by rw [show nonmonoModel.law 2 = nonmonoGamble from rfl, nonmonoGamble,
    simplexOfFun_weights], rfl⟩

theorem expReward_nonmonoModel :
    expReward nonmonoModel 0 = 0 ∧ expReward nonmonoModel 1 = 2 ∧
      expReward nonmonoModel 2 = 8/5 := by
  refine ⟨(expReward_eq_of_law_eq_single (o := 0) rfl).trans rfl,
    (expReward_eq_of_law_eq_single (o := 1) rfl).trans rfl, ?_⟩
  rw [expReward, Model.payment, show nonmonoModel.law 2 = nonmonoGamble from rfl, nonmonoGamble,
    expectedUtility_simplexOfFun, Fin.sum_univ_three, reward_nonmonoModel]
  norm_num

/-- Example 37 satisfies the weak setting but not A1 (`R_G < R_A` while `c_G > c_A`), which is why
it is stated under `IsWeakSetting`. -/
theorem isWeakSetting_nonmonoModel : IsWeakSetting nonmonoModel ∧ ¬ IsSetting nonmonoModel := by
  obtain ⟨h0, h1, h2⟩ := expReward_nonmonoModel
  refine ⟨⟨fun j => by fin_cases j <;> norm_num [reward_nonmonoModel],
    ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩, fun h => ?_⟩
  · fin_cases a <;> norm_num [h0, h1, h2, cost_nonmonoModel]
  · have := ha 1; revert this; fin_cases a <;> norm_num [h0, h1, h2, cost_nonmonoModel]
  · have := h.2.1.2 2 1 (by rw [h1, h2]; norm_num)
    norm_num [cost_nonmonoModel] at this

/-- `Φ_A(1/2) = 2(e − 1) ≈ 3.44` (main.tex Example 37). -/
theorem expTransfer_nonmonoModel_half :
    expTransfer nonmonoModel (1/2) 1 = 2 * (Real.exp 1 - 1) := by
  rw [expTransfer, payment_eq_of_law_eq_single (o := 1) rfl, reward_nonmonoModel,
    curvedTransform_of_ne (by norm_num)]
  norm_num; ring

/-! ## main.tex Example 20 (disconnected `Λ_2`) -/

noncomputable def discLaw0 : StdSimplex ℝ (Fin 4) :=
  simplexOfFun ![2/5, 0, 1/2, 1/10] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)

noncomputable def discLaw1 : StdSimplex ℝ (Fin 4) :=
  simplexOfFun ![1/5, 1/2, 1/10, 1/5] (fun x => by fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)

/-- The instance of main.tex Example 20, with `c_2 = 1`. -/
noncomputable def disconnectedModel : Model (Fin 2) (Fin 4) where
  law := ![discLaw0, discLaw1]
  cost := ![0, 1]
  cost_nonneg i := by fin_cases i <;> norm_num
  reward := ![0, 1, 2, 3]

theorem cost_disconnectedModel : disconnectedModel.cost = ![0, 1] := rfl
theorem reward_disconnectedModel : disconnectedModel.reward = ![0, 1, 2, 3] := rfl

theorem isDisconnectedExample_disconnectedModel : IsDisconnectedExample disconnectedModel :=
  ⟨rfl, fun o => by rw [show disconnectedModel.law 0 = discLaw0 from rfl, discLaw0,
      simplexOfFun_weights],
    fun o => by rw [show disconnectedModel.law 1 = discLaw1 from rfl, discLaw1,
      simplexOfFun_weights], rfl, by norm_num [cost_disconnectedModel]⟩

theorem payment_disconnectedModel (t : Fin 4 → ℝ) :
    disconnectedModel.payment t 0 = 2/5 * t 0 + 1/2 * t 2 + 1/10 * t 3 ∧
      disconnectedModel.payment t 1 = 1/5 * t 0 + 1/2 * t 1 + 1/10 * t 2 + 1/5 * t 3 := by
  constructor
  · rw [Model.payment, show disconnectedModel.law 0 = discLaw0 from rfl, discLaw0,
      expectedUtility_simplexOfFun, Fin.sum_univ_four]
    norm_num
  · rw [Model.payment, show disconnectedModel.law 1 = discLaw1 from rfl, discLaw1,
      expectedUtility_simplexOfFun, Fin.sum_univ_four]
    norm_num

theorem expTransfer_disconnectedModel (lam : ℝ) :
    expTransfer disconnectedModel lam 0 =
        1/2 * curvedTransform lam 2 + 1/10 * curvedTransform lam 3 ∧
      expTransfer disconnectedModel lam 1 = 1/2 * curvedTransform lam 1 +
        1/10 * curvedTransform lam 2 + 1/5 * curvedTransform lam 3 := by
  obtain ⟨h0, h1⟩ :=
    payment_disconnectedModel (fun j => curvedTransform lam (disconnectedModel.reward j))
  rw [expTransfer, expTransfer, h0, h1]
  simp [reward_disconnectedModel, curvedTransform_zero_right]

/-- Example 20 satisfies the weak setting but not A1 (equal means `1.3`). -/
theorem isWeakSetting_disconnectedModel :
    IsWeakSetting disconnectedModel ∧ ¬ IsSetting disconnectedModel := by
  have hR : expReward disconnectedModel 0 = 13/10 ∧ expReward disconnectedModel 1 = 13/10 := by
    obtain ⟨h0, h1⟩ := payment_disconnectedModel disconnectedModel.reward
    rw [expReward, expReward, h0, h1, reward_disconnectedModel]
    norm_num
  obtain ⟨h0, h1⟩ := hR
  refine ⟨⟨fun j => by fin_cases j <;> norm_num [reward_disconnectedModel],
    ⟨0, fun a => ?_, fun a ha => ?_⟩, ⟨0, rfl⟩⟩, fun h => ?_⟩
  · fin_cases a <;> norm_num [h0, h1, cost_disconnectedModel]
  · have := ha 0; revert this; fin_cases a <;> norm_num [h0, h1, cost_disconnectedModel]
  · have := h.2.1.1 (a₁ := 0) (a₂ := 1) (by rw [h0, h1])
    exact absurd this (by decide)

/-- `0 ∉ Λ_2`: equal means and `c_2 > c_1` (main.tex: `Λ_2 = (−∞, 0) ∪ (log 2, ∞)`). -/
theorem zero_notMem_curvatureSet_disconnectedModel :
    (0 : ℝ) ∉ curvatureSet disconnectedModel 1 := by
  obtain ⟨h0, h1⟩ := expTransfer_disconnectedModel 0
  simp only [curvedTransform_zero_left] at h0 h1
  rintro hmem
  obtain ⟨α, -, hbr⟩ := (mem_curvatureSet_iff _).1 hmem
  have := hbr 0
  rw [h0, h1] at this
  norm_num [cost_disconnectedModel] at this

/-- `log 3 ∈ Λ_2` (sufficiently convex). -/
theorem log3_mem_curvatureSet_disconnectedModel :
    Real.log 3 ∈ curvatureSet disconnectedModel 1 := by
  obtain ⟨p1, p2, p3⟩ := phi_log 3 (by norm_num) (by norm_num)
  obtain ⟨h0, h1⟩ := expTransfer_disconnectedModel (Real.log 3)
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine (mem_curvatureSet_iff _).2 ⟨5 / 2 * Real.log 3, by positivity, fun b => ?_⟩
  fin_cases b
  · simp only [Fin.zero_eta, h0, h1, p1, p2, p3, cost_disconnectedModel]
    norm_num
    field_simp
    norm_num
  · simp

/-- `log (3/2) ∉ Λ_2` (mildly convex). -/
theorem log_three_halves_notMem_curvatureSet_disconnectedModel :
    Real.log (3/2) ∉ curvatureSet disconnectedModel 1 := by
  obtain ⟨p1, p2, p3⟩ := phi_log (3/2) (by norm_num) (by norm_num)
  obtain ⟨h0, h1⟩ := expTransfer_disconnectedModel (Real.log (3/2))
  have hL : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  rintro hmem
  obtain ⟨α, hα, hbr⟩ := (mem_curvatureSet_iff _).1 hmem
  have := hbr 0
  rw [h0, h1, p1, p2, p3] at this
  simp only [cost_disconnectedModel] at this
  norm_num at this
  have hq : 0 ≤ α / Real.log (3/2) := div_nonneg hα hL.le
  have e : ∀ c d : ℝ, α * c * (d / Real.log (3/2)) = (c * d) * (α / Real.log (3/2)) :=
    fun c d => by ring
  simp only [mul_add, ← mul_assoc, e] at this
  norm_num at this
  linarith

/-- `log (1/2) ∈ Λ_2` (concave). -/
theorem log_half_mem_curvatureSet_disconnectedModel :
    Real.log (1/2) ∈ curvatureSet disconnectedModel 1 := by
  obtain ⟨p1, p2, p3⟩ := phi_log (1/2) (by norm_num) (by norm_num)
  obtain ⟨h0, h1⟩ := expTransfer_disconnectedModel (Real.log (1/2))
  have hL : Real.log (1/2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  refine (mem_curvatureSet_iff _).2 ⟨-(80/3) * Real.log (1/2), by nlinarith, fun b => ?_⟩
  fin_cases b
  · simp only [Fin.zero_eta, h0, h1, p1, p2, p3, cost_disconnectedModel]
    norm_num
    field_simp
    norm_num
  · simp

/-! ## main.tex Remark 23 -/

theorem exists_isThreeActionDetInstance (cA cH : ℝ) (hA : 0 ≤ cA) (hH : 0 ≤ cH) :
    ∃ M : Model (Fin 3) (Fin 3), IsThreeActionDetInstance M cA cH :=
  ⟨{ law := fun i => StdSimplex.single i, cost := ![0, cA, cH],
     cost_nonneg := fun i => by fin_cases i <;> simp [hA, hH], reward := ![0, 1, 2] },
    rfl, fun _ => rfl, rfl⟩

/-! ## Round 2: the junk values recorded in the docstrings -/

section JunkDocs

variable [Fintype O] (M : Model A O)

theorem payment_eq_zero_iff {f : O → ℝ} (hf : ∀ j, 0 ≤ f j) (a : A) :
    M.payment f a = 0 ↔ ∀ j, (M.law a).weights j = 0 ∨ f j = 0 := by
  simp only [Model.payment, expectedUtility]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg ((M.law a).nonneg j) (hf j)]
  simp [mul_eq_zero]

/-- With nonnegative rewards, `Φ_a(λ) = 0 ↔ R_a = 0`, for every `λ` (the junk condition stated in
the docstrings of `curvatureElasticity` and `transferRatio`). -/
theorem expTransfer_eq_zero_iff (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) (a : A) :
    expTransfer M lam a = 0 ↔ expReward M a = 0 := by
  rw [expTransfer, expReward, payment_eq_zero_iff M (fun j => curvedTransform_nonneg (hr j)),
    payment_eq_zero_iff M hr]
  simp only [(curvedTransform_strictMono lam).injective.eq_iff' (curvedTransform_zero_right lam)]

theorem transferRatio_of_expReward_eq_zero (hr : ∀ j, 0 ≤ M.reward j) {a : A}
    (h : expReward M a = 0) (lam : ℝ) (k : A) : transferRatio M lam k a = 0 := by
  rw [transferRatio, (expTransfer_eq_zero_iff M hr lam a).2 h, div_zero]

theorem curvatureElasticity_of_expReward_eq_zero (hr : ∀ j, 0 ≤ M.reward j) {a : A}
    (h : expReward M a = 0) (lam : ℝ) : curvatureElasticity M lam a = 0 := by
  rw [curvatureElasticity, (expTransfer_eq_zero_iff M hr lam a).2 h, div_zero]

theorem indiffShareCurved_of_eq {lam : ℝ} {a a' : A}
    (h : expTransfer M lam a = expTransfer M lam a') : indiffShareCurved M lam a a' = 0 := by
  rw [indiffShareCurved, h, sub_self, div_zero]

theorem curvedUtility_of_notMem {lam : ℝ} {a : A} (h : lam ∉ curvatureSet M a) :
    curvedUtility M lam a = expReward M a := by
  rw [curvedUtility, (minCurvedPayment_of_notMem M h).1, sub_zero]

end JunkDocs

/-! ## Round 2: `OnUpperEnvelopeWelfare` -/

section Welfare

variable [Fintype O] (M : Model A O)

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

/-- At `λ = 0`: the principal's tie-break among linear best responses. -/
theorem implements_linearWage_iff_onUpperEnvelopeWelfare (α : ℝ) (a : A) :
    Implements M (linearWage M α) a ↔
      OnUpperEnvelopeWelfare (expReward M) (expReward M) M.cost α a := by
  have := implements_curvedWage_iff_onUpperEnvelopeWelfare M α 0 a
  rwa [curvedWage_zero, show expTransfer M 0 = expReward M from funext (expTransfer_zero M)]
    at this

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

/-- At `α = 1` the two tie-breaks agree under A2 (a tie on the envelope at `α = 1` is a tie of
welfare maximizers). -/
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

/-- For `α > 1` they differ: `R = (0, 1)`, `c = (0, 2)`, `α = 2` ties both actions; welfare picks
action `0`, DRT's highest-`R` tie-break picks action `1`. -/
example : OnUpperEnvelopeWelfare ![0, 1] ![0, 1] ![0, 2] 2 (0 : Fin 2) ∧
    ¬ OnUpperEnvelope ![0, 1] ![0, 2] 2 (0 : Fin 2) := by
  refine ⟨⟨by norm_num, fun b => by fin_cases b <;> norm_num,
    fun b _ => by fin_cases b <;> norm_num⟩, fun h => ?_⟩
  have := h.2.2 1 (by norm_num)
  norm_num at this

/-- At `λ = 0` and `α < 1`: `OnUpperEnvelopeWelfare` with `Φ(0)` is DRT's `OnUpperEnvelope`. -/
theorem onUpperEnvelopeWelfare_zero_iff {α : ℝ} (hα : α < 1) (a : A) :
    OnUpperEnvelopeWelfare (expTransfer M 0) (expReward M) M.cost α a ↔
      OnUpperEnvelope (expReward M) M.cost α a := by
  rw [show expTransfer M 0 = expReward M from funext (expTransfer_zero M)]
  exact onUpperEnvelopeWelfare_iff_onUpperEnvelope hα a

/-- Consistency with Stage B: both routes give DRT's `implements_linearWage_iff_onUpperEnvelope`. -/
example {α : ℝ} (hα : α < 1) (a : A) :
    Implements M (linearWage M α) a ↔ OnUpperEnvelope (expReward M) M.cost α a :=
  (implements_linearWage_iff_onUpperEnvelopeWelfare M α a).trans
    (onUpperEnvelopeWelfare_iff_onUpperEnvelope hα a)

/-- `port_lemma2_welfare` is definitional (it holds for every `α`, without `IsSetting`). -/
example : port_lemma2_welfare :=
  fun M _ lam α _ a => implements_curvedWage_iff_onUpperEnvelopeWelfare M α lam a

end Welfare

/-! ### Example 35 at `(log 4/40, log 4)`: the two tie-breaks differ -/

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

/-- DRT's slope tie-break (`OnUpperEnvelope` with slopes `Φ(log 4)`) selects action `2` instead. -/
theorem onUpperEnvelope_convexModel_log4 :
    ¬ OnUpperEnvelope (expTransfer convexModel (Real.log 4)) convexModel.cost (Real.log 4 / 40) 1 ∧
      OnUpperEnvelope (expTransfer convexModel (Real.log 4)) convexModel.cost
        (Real.log 4 / 40) 2 := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_convexModel_log4
  have hL := log4_pos
  refine ⟨fun h => ?_, ⟨by rw [agentLine_convexModel_log4]; norm_num,
    fun b => by rw [agentLine_convexModel_log4, agentLine_convexModel_log4], fun b _ => ?_⟩⟩
  · have := h.2.2 2 (by rw [agentLine_convexModel_log4, agentLine_convexModel_log4])
    rw [h1, h2, div_le_div_iff_of_pos_right hL] at this
    norm_num at this
  · fin_cases b
    · show expTransfer convexModel (Real.log 4) 0 ≤ expTransfer convexModel (Real.log 4) 2
      rw [h0, h2, div_le_div_iff_of_pos_right hL]; norm_num
    · show expTransfer convexModel (Real.log 4) 1 ≤ expTransfer convexModel (Real.log 4) 2
      rw [h1, h2, div_le_div_iff_of_pos_right hL]; norm_num
    · exact le_rfl

/-- So the contract `(log 4/40, log 4)` implements action `1`, with payoff `13/8` (main.tex
Example 35's optimum). -/
theorem implements_convexModel_log4 :
    Implements convexModel (curvedWage convexModel (Real.log 4 / 40) (Real.log 4)) 1 ∧
      payoff convexModel (curvedWage convexModel (Real.log 4 / 40) (Real.log 4)) = 13 / 8 := by
  have hi := (implements_curvedWage_iff_onUpperEnvelopeWelfare convexModel _ _ 1).2
    onUpperEnvelopeWelfare_convexModel_log4
  refine ⟨hi, ?_⟩
  rw [payoff_eq hi, profit_curvedWage, expReward_convexModel, expTransfer_convexModel_log4.2.1]
  field_simp [log4_pos.ne']
  norm_num

/-- Hence `port_lemma2` (slope tie-break) fails on Example 35, an `IsSetting` instance, at
`λ = log 4`, `α = log 4/40 ∈ [0, 1]`, action `1`: a second exact witness for its expected
refutation, beside PORTING's witness W. -/
example : ¬ port_lemma2 := by
  intro h
  have hα : Real.log 4 / 40 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos log4_pos (by norm_num)).le, by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      rw [div_le_one (by norm_num)]; linarith⟩
  exact onUpperEnvelope_convexModel_log4.1
    ((h convexModel isSetting_convexModel _ _ hα 1).1 implements_convexModel_log4.1)

end CurvedContracts.DefinitionTests
