import CurvedContracts
import LinearContractTheory

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts

namespace BpD

variable {A O : Type*} [Fintype O] (M : Model A O)

/-! transformedModel bridge -/

theorem linearWage_transformedModel (α lam : ℝ) :
    linearWage (transformedModel M lam) α = curvedWage M α lam := rfl

theorem expReward_transformedModel (lam : ℝ) :
    expReward (transformedModel M lam) = expTransfer M lam := rfl

theorem bestResponse_transformedModel_iff (lam : ℝ) (t : O → ℝ) (a : A) :
    (transformedModel M lam).BestResponse t a ↔ M.BestResponse t a := Iff.rfl

theorem participates_transformedModel_iff (lam : ℝ) (t : O → ℝ) (a : A) :
    (transformedModel M lam).Participates 0 t a ↔ M.Participates 0 t a := Iff.rfl

variable {M}

/-- Monotone comparative statics, by Stage B on `G_λ`. -/
theorem expTransfer_le_of_bestResponse_curvedWage {lam α α' : ℝ} (hαα' : α < α') {a a' : A}
    (ha : M.BestResponse (curvedWage M α lam) a) (ha' : M.BestResponse (curvedWage M α' lam) a') :
    expTransfer M lam a ≤ expTransfer M lam a' :=
  expReward_le_of_bestResponse_linearWage (M := transformedModel M lam) hαα' ha ha'

theorem payment_curvedWage (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a :=
  payment_linearWage (transformedModel M lam) α a

theorem agentUtility_curvedWage (α lam : ℝ) (a : A) :
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage]

/-- Two best responses (to any curved contracts of curvature `λ`, any shares) with equal `Φ`
have equal costs. -/
theorem cost_eq_of_bestResponse {lam α β : ℝ} {a b : A}
    (ha : M.BestResponse (curvedWage M α lam) a) (hb : M.BestResponse (curvedWage M β lam) b)
    (hΦ : expTransfer M lam a = expTransfer M lam b) : M.cost a = M.cost b := by
  have h1 := ha b
  have h2 := hb a
  rw [agentUtility_curvedWage, agentUtility_curvedWage, hΦ] at h1 h2
  linarith

/-- Lemma 1(b) core (adapted from `Lemma1.onUpperEnvelope_lt`: A1 on `(T, c)` replaced by
injective `c` and `0 ≤ α`). -/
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

end BpD

namespace BpD
open CurvedContracts

theorem port_observation5_true : port_observation5 := by
  intro A O _ _ M hM α₀ α₁ h₀ h₁ lam
  have hr := hM.1
  have hLL : Model.LimitedLiability (curvedWage M α₁ lam) := fun j =>
    mul_nonneg h₁ (DefinitionTests.curvedTransform_nonneg (hr j))
  exact payoff_const_add_le hM.hasZeroCostAction hLL h₀

theorem port_corollary2_b_true : port_corollary2_b := by
  intro A O _ _ M _ lam e he i hi
  obtain ⟨α, hα, himp⟩ : e (i + 1) ∈ curvedImpl M lam := he.2 ▸ ⟨i + 1, hi, rfl⟩
  have hlt : expTransfer M lam (e i) < expTransfer M lam (e (i + 1)) :=
    he.1 (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
  have hbr := himp.1.1 (e i)
  rw [agentUtility_curvedWage, agentUtility_curvedWage] at hbr
  nlinarith [mul_le_mul_of_nonneg_right hα.2 (sub_nonneg.2 hlt.le)]

theorem port_exists_linImplEnum_true : port_exists_linImplEnum := by
  intro A O _ _ M hM lam
  obtain ⟨z, -⟩ := hM.hasZeroCostAction
  have : Nonempty A := ⟨z⟩
  refine LinImplEnum.exists_strictMonoOn_enum (Set.toFinite _) ?_
  rintro a ⟨α, -, ha⟩ b ⟨β, -, hb⟩ hab
  exact hM.noDominatedActions.cost_injective (cost_eq_of_bestResponse ha.1.1 hb.1.1 hab)

theorem port_lemma1_b_true : port_lemma1_b := by
  intro A O _ _ M hM lam α α' hα hαα' hα' a ha
  exact ⟨Lemma1.exists_onUpperEnvelope_of_le
      (DefinitionTests.expTransfer_nonneg M hM.1 lam) hαα'.le ha,
    fun _ ha' => onUpperEnvelope_lt_of_cost_injective hM.noDominatedActions.cost_injective
      hα hαα' hα' ha ha'⟩

theorem port_observation1_true : port_observation1 := fun M lam α a =>
  ⟨DefinitionTests.agentUtility_curvedWage M α lam a, DefinitionTests.profit_curvedWage M α lam a⟩

theorem port_corollary4_a_true : port_corollary4_a := by
  intro A O A' O' _ _ _ _ M M' _ _ b hR hc lam hΦ α _
  have hc' : ∀ a, M.cost a = M'.cost (b a) := fun a => (hc a).symm
  have hR' : ∀ a, expReward M a = expReward M' (b a) := fun a => (hR a).symm
  have hp : ∀ a, M.payment (curvedWage M α lam) a = M'.payment (curvedWage M' α lam) (b a) :=
    fun a => by rw [payment_curvedWage, payment_curvedWage, hΦ]
  exact ⟨implements_congr_equiv b hc' hR' hp, payoff_congr_equiv b hc' hR' hp⟩

end BpD
