import CurvedContracts.Showcase

/-! Auditor C, round 2, scratch: at `λ = 0`, under A2 and for `α ∈ [0, 1]`, the welfare tie-break
envelope is DRT's `OnUpperEnvelope` (ties to the highest `R`). So `port_lemma2_welfare` at `λ = 0`
is DRT Lemma 2. -/

open LinearContractTheory CurvedContracts

namespace AuditC2

theorem welfare_envelope_eq_drt {A : Type} (R c : A → ℝ) (hA2 : UniqueWelfareMaximizer R c)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    OnUpperEnvelopeWelfare R R c α a ↔ OnUpperEnvelope R c α a := by
  obtain ⟨h0, h1⟩ := hα
  rcases h1.lt_or_eq with hlt | heq
  · -- α < 1: at a tie, `W_b − W_a = (1 − α)(R_b − R_a)`
    simp only [OnUpperEnvelopeWelfare, OnUpperEnvelope]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun b =>
      imp_congr_right fun ht => ?_
    have h1a : 0 < 1 - α := by linarith
    constructor
    · intro hw; nlinarith
    · intro hr; nlinarith
  · -- α = 1: tied envelope actions are welfare maximizers, hence equal by A2
    subst heq
    obtain ⟨w, -, hw⟩ := hA2
    simp only [OnUpperEnvelopeWelfare, OnUpperEnvelope, one_mul]
    refine and_congr_right fun _ => and_congr_right fun hmax => forall_congr' fun b =>
      imp_congr_right fun ht => ?_
    have ha : a = w := hw a hmax
    have hb : b = w := hw b (fun a' => (hmax a').trans ht.ge)
    subst ha; subst hb
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

#print axioms welfare_envelope_eq_drt

end AuditC2
