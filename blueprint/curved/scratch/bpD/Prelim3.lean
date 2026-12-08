import CurvedContracts
import LinearContractTheory

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts

namespace BpD3

variable {A O : Type*} [Fintype O] {M : Model A O}

theorem payment_curvedWage (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a :=
  payment_linearWage (transformedModel M lam) α a

theorem agentUtility_curvedWage (α lam : ℝ) (a : A) :
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage]

omit [Fintype O] in
theorem limitedLiability_curvedWage (hr : ∀ j, 0 ≤ M.reward j) {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    Model.LimitedLiability (curvedWage M α lam) := fun j =>
  mul_nonneg hα (DefinitionTests.curvedTransform_nonneg (hr j))

/-- **CURat is attained** (no IsSetting: nonnegative rewards and A3). -/
theorem exists_isGreatest_payoff_curvedWage [Finite A] (hr : ∀ j, 0 ≤ M.reward j)
    (hz : HasZeroCostAction M.cost) (lam : ℝ) :
    ∃ α, 0 ≤ α ∧ ∀ β, 0 ≤ β → payoff M (curvedWage M β lam) ≤ payoff M (curvedWage M α lam) := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨z, hz0⟩ := hz
  set R := expReward M
  set Φ := expTransfer M lam
  set K : ℝ := ∑ a, R a / Φ a
  have hΦ0 : ∀ a, 0 ≤ Φ a := DefinitionTests.expTransfer_nonneg M hr lam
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
  obtain ⟨y, hy⟩ := exists_implements ⟨z, hz0⟩ (limitedLiability_curvedWage hr hαI.1 lam)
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
  obtain ⟨b, hb⟩ := exists_implements ⟨z, hz0⟩ (limitedLiability_curvedWage hr hβ lam)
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
    · have h1 : R b = 0 := (DefinitionTests.expTransfer_eq_zero_iff M hr lam b).1 h0.symm
      have h2 : β * Φ b = 0 := by rw [← h0, mul_zero]
      linarith
    · have h1 := hK b
      rw [div_le_iff₀ hpos] at h1
      nlinarith

end BpD3

namespace BpD3
namespace Amb

variable {A O : Type*} [Fintype O] {S : AmbiguousSetting A O}

theorem payment_curvedContract_of_compatibleAt {lam : ℝ} {T : A → ℝ}
    {F : A → StdSimplex ℝ O} (hF : S.CompatibleAt lam T F) (α : ℝ) (a : A) :
    (S.toModel F).payment (S.curvedContract α lam) a = α * T a := by
  rw [show S.curvedContract α lam = curvedWage (S.toModel F) α lam from rfl, payment_curvedWage]
  exact congrArg (α * ·) (hF.2 a)

theorem payoff_curvedContract_congrAt {lam : ℝ} {T : A → ℝ} {F G : A → StdSimplex ℝ O}
    (hF : S.CompatibleAt lam T F) (hG : S.CompatibleAt lam T G) (α : ℝ) :
    payoff (S.toModel F) (S.curvedContract α lam) = payoff (S.toModel G) (S.curvedContract α lam) :=
  payoff_congr (M := S.toModel F) (M' := S.toModel G) (fun _ => rfl)
    (fun b => (hF.1 b).trans (hG.1 b).symm)
    (fun b => (payment_curvedContract_of_compatibleAt hF α b).trans
      (payment_curvedContract_of_compatibleAt hG α b).symm)

theorem isGLB_worstCaseAt {lam : ℝ} {T : A → ℝ} (hS : S.IsAmbiguousAt lam T) (t : O → ℝ) :
    IsGLB {payoff (S.toModel F) t | (F) (_ : S.CompatibleAt lam T F)} (S.worstCaseAt lam T t) := by
  obtain ⟨⟨-, hr, -⟩, ⟨F, hF⟩⟩ := hS
  exact isGLB_csInf ⟨_, F, hF, rfl⟩
    ⟨-∑ j, |t j|, by rintro _ ⟨G, -, rfl⟩; exact S.neg_sum_abs_le_payoff hr G t⟩

variable [Fintype A]

theorem port_optimalLinear_exists_b_true : port_optimalLinear_exists_b := by
  intro A O _ _ S lam T hS
  obtain ⟨hSa, F₀, hF₀⟩ := hS
  have hset := AmbiguousSetting.isSetting_toModel hSa hF₀.1
  obtain ⟨α, hα, hmax⟩ := exists_isGreatest_payoff_curvedWage hset.1 hset.hasZeroCostAction lam
  refine ⟨α, hα, fun F hF β hβ => ?_⟩
  rw [payoff_curvedContract_congrAt hF hF₀, payoff_curvedContract_congrAt hF hF₀ α]
  exact hmax β hβ

/-- Obs 5 port, generic form (Prelim1). -/
theorem payoff_const_add_le {M : Model A O} (hz : HasZeroCostAction M.cost) {t : O → ℝ}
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

theorem port_corollary5_b_true : port_corollary5_b := by
  intro A O _ _ S lam T hS α₀ α₁ h₀ h₁
  refine ⟨α₁, h₁, (isGLB_worstCaseAt hS (S.curvedContract α₁ lam)).2 ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  have hset := AmbiguousSetting.isSetting_toModel hS.1 hG.1
  calc S.worstCaseAt lam T (S.affineCurvedContract α₀ α₁ lam)
      ≤ payoff (S.toModel G) (S.affineCurvedContract α₀ α₁ lam) :=
        (isGLB_worstCaseAt hS _).1 ⟨G, hG, rfl⟩
    _ ≤ payoff (S.toModel G) (S.curvedContract α₁ lam) :=
        payoff_const_add_le hset.hasZeroCostAction
          (limitedLiability_curvedWage (M := S.toModel G) hset.1 h₁ lam) h₀

theorem port_corollary5_a_true : port_corollary5_a := by
  intro A O _ _ S lam hS α₀ α₁ h₀ h₁
  refine ⟨α₁, h₁, (S.isGLB_worstCase hS (S.curvedContract α₁ lam)).2 ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  have hset := AmbiguousSetting.isSetting_toModel hS hG
  calc S.worstCase (S.affineCurvedContract α₀ α₁ lam)
      ≤ payoff (S.toModel G) (S.affineCurvedContract α₀ α₁ lam) :=
        (S.isGLB_worstCase hS _).1 ⟨G, hG, rfl⟩
    _ ≤ payoff (S.toModel G) (S.curvedContract α₁ lam) :=
        payoff_const_add_le hset.hasZeroCostAction
          (limitedLiability_curvedWage (M := S.toModel G) hset.1 h₁ lam) h₀

end Amb
end BpD3
