import CurvedContracts.Showcase

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts LinearContractTheory
open CurvedContracts Convexity

namespace AuditC

variable {A O : Type} [Fintype O] (M : Model A O)

example : curvedWage M α 0 = linearWage M α := by
  funext j; simp [curvedWage, curvedTransform, linearWage]

example : expTransfer M 0 = expReward M := by
  funext a; simp [expTransfer, curvedTransform, expReward]

example : curvedImpl M 0 = linImpl M := by
  ext a; simp only [curvedImpl, linImpl, Set.mem_setOf_eq]
  have : ∀ α, curvedWage M α 0 = linearWage M α := fun α => by
    funext j; simp [curvedWage, curvedTransform, linearWage]
  simp [this]

example : indiffShareCurved M 0 = indiffShare M := by
  funext a b; simp [indiffShareCurved, indiffShare, expTransfer, curvedTransform, expReward]

example (e : ℕ → A) : IsCurvedImplEnum M 0 e ↔ IsLinImplEnum M e := by
  have h1 : ∀ α, curvedWage M α 0 = linearWage M α := fun α => by
    funext j; simp [curvedWage, curvedTransform, linearWage]
  have h2 : curvedImpl M 0 = linImpl M := by
    ext a; simp [curvedImpl, linImpl, h1]
  have h3 : expTransfer M 0 = expReward M := by
    funext a; simp [expTransfer, curvedTransform, expReward]
  simp [IsCurvedImplEnum, IsLinImplEnum, Ncurved, N, h2, h3]

example (e : ℕ → A) : chainShareCurved M 0 e = chainShare M e := by
  have h3 : expTransfer M 0 = expReward M := by
    funext a; simp [expTransfer, curvedTransform, expReward]
  funext i; simp [chainShareCurved, chainShare, indiffShareCurved, indiffShare, h3]

example (S : AmbiguousSetting A O) (α : ℝ) : S.IsOptimalCurved 0 α ↔ S.IsOptimalLinear α := by
  have : ∀ β, S.curvedContract β 0 = S.linearContract β := fun β => by
    funext j; simp [AmbiguousSetting.curvedContract, curvedTransform,
      AmbiguousSetting.linearContract]
  simp [AmbiguousSetting.IsOptimalCurved, AmbiguousSetting.IsOptimalLinear, this]

example (S : AmbiguousSetting A O) (F : A → StdSimplex ℝ O) :
    S.CompatibleAt 0 S.expReward F ↔ S.Compatible F := by
  simp only [AmbiguousSetting.CompatibleAt, curvedTransform, if_true]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

end AuditC

#check @port_corollary6_a
set_option pp.coercions true in
#print port_corollary6_a
set_option pp.coercions true in
#print port_corollary7_a
