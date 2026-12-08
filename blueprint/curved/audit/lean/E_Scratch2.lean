import CurvedContracts.Showcase

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts
open Filter Topology Asymptotics

namespace AuditE

-- precedence of `∑ … + 2` in `prop_orders_c`
example (Z : Finset ℝ) (f : ℝ → ℕ∞) : (∑ l ∈ Z, f l + 2) = (∑ l ∈ Z, f l) + 2 := rfl

/-- F: `prop_limits_b` is false when every reward is `0`. -/
theorem not_prop_limits_b : ¬ prop_limits_b := by
  intro h
  have h1 := @h (Fin 1) _ (fun _ => 0) (fun _ => le_rfl) 1 zero_le_one 0
  have hmax : maxReward (fun _ : Fin 1 => (0:ℝ)) = 0 := by simp [maxReward]
  have h0 : (fun lam : ℝ => (1 * lam * Real.exp (-(lam * maxReward (fun _ : Fin 1 => (0:ℝ))))) *
      curvedTransform lam 0) = fun _ => 0 := by
    funext lam; simp [curvedTransform]
  rw [h0, hmax] at h1
  simp only [ite_true] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- F: `prop_limits_not_closed` is false for `x = (0, 1)`: the top bonus is the linear contract. -/
theorem not_prop_limits_not_closed : ¬ prop_limits_not_closed := by
  intro h
  have h1 := (@h (Fin 2) _ ![0, 1] (by intro j; fin_cases j <;> simp) 1 one_pos).1
  apply h1
  have hmax : maxReward (![0, 1] : Fin 2 → ℝ) = 1 := by
    refine le_antisymm (ciSup_le ?_) (le_ciSup (f := (![0, 1] : Fin 2 → ℝ)) (Set.finite_range _).bddAbove 1)
    intro j; fin_cases j <;> simp
  refine ⟨1, 0, zero_le_one, ?_⟩
  funext j; fin_cases j <;> simp [hmax, curvedTransform]

/-- One action, one outcome, reward `0`, cost `0`. -/
noncomputable def M0 : Model (Fin 1) (Fin 1) where
  law := fun _ => StdSimplex.single 0
  cost := fun _ => 0
  cost_nonneg := fun _ => le_rfl
  reward := fun _ => 0

theorem M0_setting : IsSetting M0 := by
  refine ⟨fun _ => le_rfl, ⟨fun a b _ => Subsingleton.elim a b, fun a a' h => ?_⟩,
    ⟨0, fun a' => ?_, fun b _ => Subsingleton.elim b 0⟩, ⟨0, rfl⟩⟩
  · rw [Subsingleton.elim a a'] at h; exact absurd h (lt_irrefl _)
  · rw [Subsingleton.elim a' 0]

theorem M0_expTransfer (lam : ℝ) (a : Fin 1) : expTransfer M0 lam a = 0 := by
  simp [expTransfer, Model.payment, M0, expectedUtility_single, curvedTransform]

/-- F: `prop_breaks_a` is false for an action with reward `0` surely. -/
theorem not_prop_breaks_a : ¬ prop_breaks_a := by
  intro h
  have h01 := h M0 M0_setting 0 1 one_pos (show (0:ℝ) < 1 from one_pos)
  simp [M0_expTransfer] at h01

theorem M0_topReward : topReward M0 0 = 0 := by
  have hne : ({j | 0 < ((M0.law 0).weights j)} : Set (Fin 1)).Nonempty :=
    ⟨0, by simp [M0, StdSimplex.weights_single]⟩
  have : M0.reward '' {j | 0 < ((M0.law 0).weights j)} = {0} := hne.image_const 0
  rw [topReward, this, csSup_singleton]

theorem M0_topProb : topProb M0 0 = 1 := by
  rw [topProb, M0_topReward]
  simp [M0, StdSimplex.weights_single]

/-- F: `prop_extreme_top` is false for an action with reward `0` surely. -/
theorem not_prop_extreme_top : ¬ prop_extreme_top := by
  intro h
  have h1 := h M0 M0_setting 0
  have hu : (fun l => expTransfer M0 l 0) = (0 : ℝ → ℝ) := funext fun l => M0_expTransfer l 0
  rw [hu, M0_topReward, M0_topProb] at h1
  have h2 := isEquivalent_zero_iff_eventually_zero.mp h1.symm
  obtain ⟨l, hl, hl0⟩ := (h2.and (eventually_gt_atTop (0:ℝ))).exists
  simp at hl
  exact hl0.ne' hl

/-- `y = (0, 1, 2)`, `c = (0, 1, 1)`: main.tex Remark 23's instance at `c_H = c_A = 1`. -/
noncomputable def M3 : Model (Fin 3) (Fin 3) where
  law := fun i => StdSimplex.single i
  cost := ![0, 1, 1]
  cost_nonneg := by intro a; fin_cases a <;> simp
  reward := ![0, 1, 2]

/-- F: `rem_curved_vs_general` is false at `c_H = c_A`: `t = (0, 1, 1)` is monotone and makes the
middle action a best response. -/
theorem not_rem_curved_vs_general : ¬ rem_curved_vs_general := by
  intro h
  have h1 := (h M3 1 1 ⟨rfl, fun _ => rfl, rfl⟩ one_pos).2.2.1
  have hm : MonotonelyImplementable M3 1 := by
    refine ⟨![0, 1, 1], ?_, ?_, ?_⟩
    · intro o; fin_cases o <;> simp
    · rw [Fin.monotone_iff_le_succ]
      intro i; fin_cases i <;> simp
    · intro j
      simp only [Model.agentUtility, Model.payment, M3, expectedUtility_single]
      fin_cases j <;> simp
  exact lt_irrefl _ (h1.mp hm)

/-- Two actions with the same law (reward `1` surely) and costs `0`, `1`. -/
noncomputable def M2 : Model (Fin 2) (Fin 1) where
  law := fun _ => StdSimplex.single 0
  cost := ![0, 1]
  cost_nonneg := by intro a; fin_cases a <;> simp
  reward := fun _ => 1

theorem M2_R (a : Fin 2) : expReward M2 a = 1 := by
  simp [expReward, Model.payment, M2, expectedUtility_single]

theorem M2_weak : IsWeakSetting M2 := by
  refine ⟨fun _ => zero_le_one, ⟨0, fun a' => ?_, fun b hb => ?_⟩, ⟨0, rfl⟩⟩
  · simp only [M2_R]
    fin_cases a' <;> simp [M2]
  · have := hb 0
    simp only [M2_R] at this
    fin_cases b
    · rfl
    · simp [M2] at this
      exact absurd this (by norm_num)

/-- F: `cor_equal_means` is false for a trivial mean-preserving spread (identical laws). -/
theorem not_cor_equal_means : ¬ cor_equal_means := by
  intro h
  have h1 := h M2 M2_weak 1 0 rfl (by simp [M2])
  have h6 := h1.2.2.2.2.2.1 (fun f _ => le_rfl) 1 one_pos
  exact lt_irrefl _ h6

end AuditE
#print axioms AuditE.not_prop_limits_b
#print axioms AuditE.not_prop_limits_not_closed
#print axioms AuditE.not_prop_breaks_a
#print axioms AuditE.not_prop_extreme_top
#print axioms AuditE.not_rem_curved_vs_general
#print axioms AuditE.not_cor_equal_means
