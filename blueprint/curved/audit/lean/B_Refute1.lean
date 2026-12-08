import CurvedContracts.Showcase
import LinearContractTheory.Prelims

/-! Auditor B, round 1: Lean refutations of four cheap SUSPECT claims. -/

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts
open Filter Topology Asymptotics

namespace AuditB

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

/-- **Prop 14(a) is false**: an action whose reward is `0` surely has `U_P ≡ 0`. -/
theorem not_prop_breaks_a : ¬ prop_breaks_a := by
  intro h
  have := h unitModel unitModel_setting () 1 one_pos (show (0 : ℝ) < 1 from one_pos)
  simp only [unit_expTransfer, unit_expReward] at this
  exact lt_irrefl _ this

theorem unit_topReward : topReward unitModel () = 0 := by
  unfold topReward
  have hne : ({j | 0 < (unitModel.law ()).weights j} : Set Unit).Nonempty :=
    ⟨(), by simp [unitModel]⟩
  have : (unitModel.reward '' {j | 0 < (unitModel.law ()).weights j}) = {0} :=
    hne.image_const 0
  rw [this, csSup_singleton]

theorem unit_topProb : topProb unitModel () = 1 := by
  unfold topProb
  rw [unit_topReward]
  simp [unitModel]

/-- **Prop 10 (`λ → +∞`) is false**: for a reward-`0` action, `Φ ≡ 0` but
`p̄ e^{λ x̄}/λ = 1/λ`. -/
theorem not_prop_extreme_top : ¬ prop_extreme_top := by
  intro h
  have h1 := h unitModel unitModel_setting ()
  simp only [unit_expTransfer, unit_topProb, unit_topReward, mul_zero, Real.exp_zero,
    one_mul] at h1
  have h2 := (isEquivalent_zero_iff_eventually_zero.1 h1.symm)
  obtain ⟨l, hl⟩ := (h2.and (eventually_gt_atTop (0 : ℝ))).exists
  exact one_div_ne_zero hl.2.ne' hl.1

/-- **Prop 4(b) is false** when every reward is `0`. -/
theorem not_prop_limits_b : ¬ prop_limits_b := by
  intro h
  have h1 := h (O := Unit) (fun _ => 0) (fun _ => le_rfl) 1 zero_le_one ()
  have hmax : maxReward (fun _ : Unit => (0 : ℝ)) = 0 := by simp [maxReward]
  simp only [hmax, curvedTransform_zero_right, mul_zero, ite_true] at h1
  exact absurd (tendsto_nhds_unique tendsto_const_nhds h1) (by norm_num)

/-- **Prop 4, "not closed", is false**: with one outcome of reward `1`, the "top-outcome bonus"
`β = 1` is the linear (hence curved) contract `α = 1`, `λ = 0`. -/
theorem not_prop_limits_not_closed : ¬ prop_limits_not_closed := by
  intro h
  have h1 := (h (O := Unit) (fun _ => 1) (fun _ => zero_le_one) 1 one_pos).1
  apply h1
  have hmax : maxReward (fun _ : Unit => (1 : ℝ)) = 1 := by simp [maxReward]
  refine ⟨1, 0, zero_le_one, ?_⟩
  funext j
  simp [hmax, curvedTransform]

/-- Two actions with the same (point-mass, reward-`0`) law and costs `0 < 1`. -/
noncomputable def twinModel : Model (Fin 2) Unit where
  law _ := StdSimplex.single ()
  cost := ![0, 1]
  cost_nonneg i := by fin_cases i <;> simp
  reward _ := 0

theorem twin_payment (a : Fin 2) (t : Unit → ℝ) : twinModel.payment t a = t () :=
  payment_eq_of_law_eq_single rfl t

theorem twin_expReward (a : Fin 2) : expReward twinModel a = 0 := twin_payment a _

theorem twin_weak : IsWeakSetting twinModel := by
  refine ⟨fun _ => le_rfl, ⟨0, fun a' => ?_, fun y hy => ?_⟩, ⟨0, rfl⟩⟩
  · rw [twin_expReward, twin_expReward]
    fin_cases a' <;> simp [twinModel]
  · have := hy 0
    rw [twin_expReward, twin_expReward] at this
    by_contra hne
    have hy1 : y = 1 := by fin_cases y <;> simp_all
    subst hy1
    simp [twinModel] at this
    linarith

/-- **Cor 21 (equal means) is false** in its mean-preserving-spread conjunct: a trivial spread
(identical laws) has `Φ_i ≡ Φ_k`. -/
theorem not_cor_equal_means : ¬ cor_equal_means := by
  intro h
  have h1 := h twinModel twin_weak 1 0 (by rw [twin_expReward, twin_expReward])
    (by simp [twinModel])
  have hmps : IsMeanPreservingSpread twinModel 1 0 := fun f _ => by simp [twin_payment]
  have h2 := h1.2.2.2.2.2.1 hmps 1 one_pos
  simp [expTransfer, twin_payment] at h2

/-- Remark 23's instance with `c_A = c_H = 1`. -/
noncomputable def detModel : Model (Fin 3) (Fin 3) where
  law i := StdSimplex.single i
  cost := ![0, 1, 1]
  cost_nonneg i := by fin_cases i <;> simp
  reward := ![0, 1, 2]

/-- **Remark 23 is false** at `c_H = c_A`: the monotone contract `t = (0, c_A, c_A)` makes the
middle action a best response (all three actions give the agent `0`). -/
theorem not_rem_curved_vs_general : ¬ rem_curved_vs_general := by
  intro h
  have h1 := (h detModel 1 1 ⟨rfl, fun _ => rfl, rfl⟩ one_pos).2.2.1
  refine lt_irrefl (1 : ℝ) (h1.1 ⟨![0, 1, 1], fun o => by fin_cases o <;> simp, ?_, ?_⟩)
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.le_def]
  · intro j
    simp only [Model.agentUtility, payment_eq_of_law_eq_single (M := detModel) rfl]
    fin_cases j <;> simp [detModel]

end AuditB

#print axioms AuditB.not_prop_breaks_a
#print axioms AuditB.not_prop_extreme_top
#print axioms AuditB.not_prop_limits_b
#print axioms AuditB.not_prop_limits_not_closed
#print axioms AuditB.not_cor_equal_means
#print axioms AuditB.not_rem_curved_vs_general
