import CurvedContracts.Showcase

/-! Auditor D, round 1: scratch refutations of degenerate-case claims. -/

open Domains.Economics.HiddenAction MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts Filter Topology

/-- `prop_limits_b` fails for the all-zero reward vector (one outcome, `β = 1`). -/
theorem not_prop_limits_b : ¬ prop_limits_b := by
  intro h
  have key := h (O := Unit) (fun _ => 0) (fun _ => le_rfl) 1 zero_le_one ()
  have hmax : maxReward (fun _ : Unit => (0 : ℝ)) = 0 := by simp [maxReward]
  have h0 : (fun lam : ℝ => (1 * lam * Real.exp (-(lam * maxReward (fun _ : Unit => (0 : ℝ))))) *
      curvedTransform lam ((fun _ : Unit => (0 : ℝ)) ())) = fun _ => 0 := by
    funext lam; simp [curvedTransform]
  rw [h0] at key
  simp only [hmax, ite_true] at key
  have := tendsto_nhds_unique tendsto_const_nhds key
  norm_num at this

/-- One action, one outcome, reward `0`, cost `0`. -/
noncomputable def M1 : Model Unit Unit where
  law _ := StdSimplex.single ()
  cost _ := 0
  cost_nonneg _ := le_rfl
  reward _ := 0

lemma M1_isSetting : IsSetting M1 := by
  refine ⟨fun _ => le_rfl, ⟨fun a b _ => Subsingleton.elim a b, ?_⟩,
    ⟨(), fun _ => le_rfl, fun y _ => Subsingleton.elim y ()⟩, ⟨(), rfl⟩⟩
  intro a a' h
  exact absurd h (by rw [Subsingleton.elim a a']; exact lt_irrefl _)

lemma M1_expTransfer (lam : ℝ) : expTransfer M1 lam () = 0 := by
  simp [expTransfer, Model.payment, M1, expectedUtility_single, curvedTransform]

/-- `prop_breaks_a` fails for an action whose reward is `0` surely. -/
theorem not_prop_breaks_a : ¬ prop_breaks_a := by
  intro h
  have := h M1 M1_isSetting () 1 one_pos
  have hlt := this (show (0 : ℝ) < 1 by norm_num)
  simp only [M1_expTransfer] at hlt
  exact lt_irrefl _ hlt

/-- The instance of Remark 23 with `c_A = c_H = 1`. -/
noncomputable def M3 : Model (Fin 3) (Fin 3) where
  law i := StdSimplex.single i
  cost := ![0, 1, 1]
  cost_nonneg a := by fin_cases a <;> simp
  reward := ![0, 1, 2]

/-- `rem_curved_vs_general` fails at `c_H = c_A`: the monotone contract `(0, 1, 1)` makes the
middle action a best response. -/
theorem not_rem_curved_vs_general : ¬ rem_curved_vs_general := by
  intro h
  have hinst : IsThreeActionDetInstance M3 1 1 := ⟨rfl, fun _ => rfl, rfl⟩
  obtain ⟨-, -, hmon, -⟩ := h M3 1 1 hinst one_pos
  have hm : MonotonelyImplementable M3 1 := by
    refine ⟨![0, 1, 1], ?_, ?_, ?_⟩
    · intro o; fin_cases o <;> simp
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · intro j
      fin_cases j <;>
        simp [Model.agentUtility, Model.payment, M3, expectedUtility_single]
  exact lt_irrefl (1 : ℝ) (hmon.1 hm)

#print axioms not_prop_limits_b
#print axioms not_prop_breaks_a
#print axioms not_rem_curved_vs_general

lemma M1_topReward : topReward M1 () = 0 := by
  have hne : ({j | 0 < (M1.law ()).weights j} : Set Unit).Nonempty :=
    ⟨(), by simp [M1, StdSimplex.weights_single]⟩
  have : M1.reward '' {j | 0 < (M1.law ()).weights j} = {0} := by
    ext r; constructor
    · rintro ⟨j, -, rfl⟩; rfl
    · rintro rfl; obtain ⟨j, hj⟩ := hne; exact ⟨j, hj, rfl⟩
  rw [topReward, this, csSup_singleton]

lemma M1_topProb : topProb M1 () = 1 := by
  unfold topProb; rw [M1_topReward]; simp [M1, StdSimplex.weights_single]

/-- `prop_extreme_top` fails for an action whose reward is `0` surely: `Φ ≡ 0` but the claimed
equivalent is `1/λ`. -/
theorem not_prop_extreme_top : ¬ prop_extreme_top := by
  intro h
  have key := h M1 M1_isSetting ()
  simp only [M1_expTransfer, M1_topReward, M1_topProb, mul_zero, Real.exp_zero, one_mul] at key
  have h2 := Asymptotics.isEquivalent_zero_iff_eventually_zero.mp key.symm
  obtain ⟨l, hl⟩ := (h2.and (eventually_gt_atTop (0 : ℝ))).exists
  simp only [Pi.zero_apply] at hl
  exact (one_div_pos.mpr hl.2).ne' hl.1

/-- Two actions with the same law (one outcome), costs `0 < 1`: a weak setting. -/
noncomputable def M2 : Model (Fin 2) Unit where
  law _ := StdSimplex.single ()
  cost := ![0, 1]
  cost_nonneg a := by fin_cases a <;> simp
  reward _ := 0

/-- `cor_equal_means` fails for a trivial mean-preserving spread (identical reward laws). -/
theorem not_cor_equal_means : ¬ cor_equal_means := by
  intro h
  have hw : IsWeakSetting M2 := by
    refine ⟨fun _ => le_rfl, ⟨0, ?_, ?_⟩, ⟨0, rfl⟩⟩
    · intro a'; fin_cases a' <;> simp [expReward, Model.payment, M2, expectedUtility_single]
    · intro y hy
      fin_cases y
      · rfl
      · have := hy 0; simp [expReward, Model.payment, M2, expectedUtility_single] at this
        exact absurd this (by norm_num)
  have hR : expReward M2 1 = expReward M2 0 := by simp [expReward, Model.payment, M2]
  obtain ⟨-, -, -, -, -, hmps, -⟩ := h M2 hw 1 0 hR (by simp [M2])
  have hspread : IsMeanPreservingSpread M2 1 0 := fun f _ => by simp [Model.payment, M2]
  have := hmps hspread 1 one_pos
  simp [expTransfer, Model.payment, M2] at this

#print axioms not_prop_extreme_top
#print axioms not_cor_equal_means

/-- `prop_limits_not_closed` fails for `x = (0, 1)`: the top-outcome bonus `(0, 1)` is the linear
(curved, `λ = 0`) contract `α = 1`. -/
theorem not_prop_limits_not_closed : ¬ prop_limits_not_closed := by
  intro h
  let x : Fin 2 → ℝ := ![0, 1]
  have hx : ∀ j, 0 ≤ x j := by intro j; fin_cases j <;> simp [x]
  have hmax : maxReward x = 1 := by
    apply le_antisymm
    · exact ciSup_le fun j => by fin_cases j <;> simp [x]
    · exact le_ciSup_of_le (Set.finite_range x).bddAbove 1 (by simp [x])
  obtain ⟨hb, -⟩ := h x hx 1 one_pos
  apply hb
  refine ⟨1, 0, zero_le_one, ?_⟩
  funext j
  fin_cases j <;> simp [x, hmax, curvedTransform]

#print axioms not_prop_limits_not_closed
