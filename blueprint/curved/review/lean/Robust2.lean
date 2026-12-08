import CurvedContracts.Results.PortCorollary4
import CurvedContracts.Results.PropBreaks
open CurvedContracts LinearContractTheory

/-! Reviewer scratch (not part of the project): the `R_a = 0` refutations do not depend on the
one-action, one-outcome model. `PortCorollary4.C4M` is a two-action, three-outcome `IsSetting`
model (`x = (0, 2, 4)`; action 0 is `δ₀` with cost 0, action 1 is `δ₂` with cost 1). -/

theorem C4M_setting : IsSetting PortCorollary4.C4M :=
  PortCorollary4.setting_of _ rfl rfl PortCorollary4.expR_M

theorem C4M_expTransfer0 (lam : ℝ) : expTransfer PortCorollary4.C4M lam 0 = 0 := by
  rw [expTransfer, (PortCorollary4.pay_M _).1]
  show curvedTransform lam (PortCorollary4.C4M.reward 0) = 0
  rw [PortCorollary4.C4M_reward]
  simpa using PropBreaks.curvedTransform_zero_right lam

theorem C4M_expReward0 : expReward PortCorollary4.C4M 0 = 0 := by
  rw [PortCorollary4.expR_M]; rfl

/-- `prop_breaks_a` fails at the zero-reward action of a two-action setting. -/
theorem not_prop_breaks_a_twoAction : ¬ prop_breaks_a := by
  intro h
  have := h PortCorollary4.C4M C4M_setting 0 1 one_pos (show (0 : ℝ) < 1 from one_pos)
  simp only [C4M_expTransfer0, C4M_expReward0] at this
  exact lt_irrefl _ this

#print axioms not_prop_breaks_a_twoAction
