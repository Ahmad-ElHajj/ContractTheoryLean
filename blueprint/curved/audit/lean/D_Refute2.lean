import CurvedContracts.Showcase

/-! Auditor D, round 2: refutation of the strict reading of `prop_carry_e` (degenerate case). -/

open Domains.Economics.HiddenAction MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts Filter Topology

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

theorem not_prop_carry_e : ¬ prop_carry_e := by
  intro h
  obtain ⟨h1, -⟩ := h M1 M1_isSetting 0
  have hbr : ∀ α : ℝ, M1.BestResponse (curvedWage M1 α 0) () := fun _ j => le_refl _
  have hs := h1 () ⟨0, le_rfl, hbr 0⟩
  have h0 : (0 : ℝ) ∈ {α : ℝ | 0 ≤ α ∧ M1.BestResponse (curvedWage M1 α 0) ()} := ⟨le_rfl, hbr 0⟩
  have h1' : (1 : ℝ) ∈ {α : ℝ | 0 ≤ α ∧ M1.BestResponse (curvedWage M1 α 0) ()} :=
    ⟨zero_le_one, hbr 1⟩
  have := hs h0 h1' zero_lt_one
  simp only [M1_expTransfer, mul_zero] at this
  exact lt_irrefl _ this

#print axioms not_prop_carry_e
