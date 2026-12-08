import CurvedContracts.Showcase

/-! Auditor C, round 2, scratch: `port_lemma2_welfare` is provable by unfolding, for every `α ∈ ℝ`
and every model (neither `IsSetting` nor `α ∈ [0, 1]` is used). -/

open Domains.Economics.HiddenAction LinearContractTheory CurvedContracts Convexity
open MathlibExt.Economics.ExpectedUtility

namespace AuditC2

lemma payment_curvedWage {A O : Type} [Fintype O] (M : Model A O) (α lam : ℝ) (b : A) :
    M.payment (curvedWage M α lam) b = α * expTransfer M lam b := by
  simp only [Model.payment, expTransfer, curvedWage, expectedUtility, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The general fact: no hypothesis on `M` or `α`. -/
theorem implements_iff_welfare {A O : Type} [Fintype O] (M : Model A O) (lam α : ℝ) (a : A) :
    Implements M (curvedWage M α lam) a ↔
      OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a := by
  have hu : ∀ b, M.agentUtility (curvedWage M α lam) b = α * expTransfer M lam b - M.cost b :=
    fun b => by rw [Model.agentUtility, payment_curvedWage]
  have hp : ∀ b, M.profit (curvedWage M α lam) b = expReward M b - α * expTransfer M lam b :=
    fun b => by rw [Model.profit, payment_curvedWage, expReward]
  simp only [Implements, Model.Selected, Model.BestResponse, Model.Participates,
    OnUpperEnvelopeWelfare, hu, hp]
  constructor
  · rintro ⟨⟨hbr, hsel⟩, hir⟩
    refine ⟨hir, hbr, fun b hb => ?_⟩
    have := hsel b (fun j => (hbr j).trans hb.ge)
    linarith
  · rintro ⟨hir, hbr, htie⟩
    refine ⟨⟨hbr, fun j hj => ?_⟩, hir⟩
    have heq : α * expTransfer M lam j - M.cost j = α * expTransfer M lam a - M.cost a :=
      le_antisymm (hbr j) (hj a)
    have := htie j heq
    linarith

theorem port_lemma2_welfare_true : port_lemma2_welfare :=
  fun M _ lam α _ a => implements_iff_welfare M lam α a

#print axioms port_lemma2_welfare_true

end AuditC2
