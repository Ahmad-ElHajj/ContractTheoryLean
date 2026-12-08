/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Phi

/-!
# main.tex Remark 23: curved versus general implementability (§5)

Source: main.tex §5, Remark 23; with the companion `rem_curved_vs_general_ne` (fix pass 2, not in
main.tex).
Blueprint: `blueprint/curved/RemCurvedVsGeneral.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `rem_curved_vs_general`: **suspect**: probably false (see the `-- SUSPECT` comment).
* `rem_curved_vs_general_ne`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace RemCurvedVsGeneral

/-! ### Helpers for the refutation of `rem_curved_vs_general`

Ported from auditor B (`blueprint/curved/audit/lean/B_Refute1.lean`). -/

/-- Remark 23's instance with `c_A = c_H = 1`. -/
noncomputable def detModel : Model (Fin 3) (Fin 3) where
  law i := StdSimplex.single i
  cost := ![0, 1, 1]
  cost_nonneg i := by fin_cases i <;> simp
  reward := ![0, 1, 2]

theorem detModel_isInstance : IsThreeActionDetInstance detModel 1 1 := ⟨rfl, fun _ => rfl, rfl⟩

/-! ### Helpers for `rem_curved_vs_general_ne` -/

/-- On Remark 23's instance, `λ ∈ Λ_A` iff some `α ≥ 0` has `c_A ≤ α φ_λ(1)` (constraint against
the first action) and `α e^λ φ_λ(1) ≤ c_H − c_A` (constraint against `H`, since
`φ_λ(2) − φ_λ(1) = e^λ φ_λ(1)`). -/
theorem mem_curvatureSet_one_iff {M : Model (Fin 3) (Fin 3)} {cA cH : ℝ}
    (hM : IsThreeActionDetInstance M cA cH) (lam : ℝ) :
    lam ∈ curvatureSet M 1 ↔ ∃ α : ℝ, 0 ≤ α ∧ cA ≤ α * curvedTransform lam 1 ∧
      α * (Real.exp lam * curvedTransform lam 1) ≤ cH - cA := by
  obtain ⟨hr, hlaw, hc⟩ := hM
  have hΦ : ∀ i, expTransfer M lam i = curvedTransform lam (M.reward i) := fun i =>
    payment_eq_of_law_eq_single (hlaw i) _
  have h0 : expTransfer M lam 0 = 0 := by
    rw [hΦ, hr]; exact curvedTransform_zero_right lam
  have h1 : expTransfer M lam 1 = curvedTransform lam 1 := by rw [hΦ, hr]; rfl
  have h2 : expTransfer M lam 2 = curvedTransform lam 1 + Real.exp lam * curvedTransform lam 1 := by
    rw [hΦ, hr]
    show curvedTransform lam 2 = _
    rw [show (2 : ℝ) = 1 + 1 by norm_num, curvedTransform_add, mul_one]
  have c0 : M.cost 0 = 0 := by rw [hc]; rfl
  have c1 : M.cost 1 = cA := by rw [hc]; rfl
  have c2 : M.cost 2 = cH := by rw [hc]; rfl
  rw [CurvedContracts.mem_curvatureSet_iff]
  refine exists_congr fun α => and_congr_right fun _ => ?_
  constructor
  · intro h
    have e0 := h 0
    have e2 := h 2
    rw [h0, h1, c0, c1] at e0
    rw [h1, h2, c1, c2] at e2
    constructor <;> linarith
  · rintro ⟨e0, e2⟩ b
    fin_cases b
    · show α * expTransfer M lam 0 - M.cost 0 ≤ _
      rw [h0, h1, c0, c1]; linarith
    · exact le_rfl
    · show α * expTransfer M lam 2 - M.cost 2 ≤ _
      rw [h1, h2, c1, c2]; linarith

end RemCurvedVsGeneral

-- SUSPECT: the equivalence with monotone implementability fails at `c_H = c_A`. Then the middle
-- action is not curved-implementable (the constraint against `H` forces `α = 0`, and the one
-- against the first action then fails since `c_A > 0`), but the monotone contract
-- `t = (0, c_A, c_A)` makes it a best response (all three actions give the agent `0`).
-- main.tex's (and the proposal's) "implementable" is "a best response", i.e. DRT's
-- `MonotonelyImplementable`.
/-- **main.tex Remark 23 (curved versus general implementability).** In the deterministic
three-action instance `y = (0, 1, 2)`, `c = (0, c_A, c_H)`, the middle action has
`Λ = (−∞, log(c_H/c_A − 1)]`; it is curved-implementable iff `c_H > c_A`, which is exactly when
it is implementable by a monotone contract; it is linearly implementable only if `c_H ≥ 2 c_A`.

Stated for the instance, without `IsSetting`: the remark ranges over `c_H ≤ c_A`, which A1
excludes. `0 < c_A` is assumed (the formula divides by `c_A`); the formula for `Λ` is stated where
it is meaningful, `c_H > c_A`. -/
def rem_curved_vs_general : Prop :=
  ∀ (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ), IsThreeActionDetInstance M cA cH → 0 < cA →
    (cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1))) ∧
    (CurvedImplementable M 1 ↔ cA < cH) ∧
    (MonotonelyImplementable M 1 ↔ cA < cH) ∧
    (0 ∈ curvatureSet M 1 → 2 * cA ≤ cH)

theorem rem_curved_vs_general_verdict : ¬ rem_curved_vs_general := by
  -- Witness (auditor B): the instance with `c_A = c_H = 1`. The monotone contract
  -- `t = (0, 1, 1)` makes the middle action a best response (all three actions give the agent
  -- `0`), but `c_A < c_H` fails.
  intro h
  have h1 := (h RemCurvedVsGeneral.detModel 1 1 RemCurvedVsGeneral.detModel_isInstance
    one_pos).2.2.1
  refine lt_irrefl (1 : ℝ) (h1.1 ⟨![0, 1, 1], fun o => by fin_cases o <;> simp, ?_, ?_⟩)
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.le_def]
  · intro j
    simp only [Model.agentUtility,
      payment_eq_of_law_eq_single (M := RemCurvedVsGeneral.detModel) rfl]
    fin_cases j <;> simp [RemCurvedVsGeneral.detModel]

/-- **Companion (repaired variant) of `rem_curved_vs_general`; not in main.tex.** As
`rem_curved_vs_general`, with the added hypothesis `c_A ≠ c_H`. It excludes the tie identified by
auditors B, D and E (round 1, F5/F6): at `c_A = c_H` the monotone contract `t = (0, c_A, c_A)`
makes the middle action a best response (all three actions give the agent `0`), while
`c_A < c_H` fails. -/
def rem_curved_vs_general_ne : Prop :=
  ∀ (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ), IsThreeActionDetInstance M cA cH → 0 < cA →
    cA ≠ cH →
    (cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1))) ∧
    (CurvedImplementable M 1 ↔ cA < cH) ∧
    (MonotonelyImplementable M 1 ↔ cA < cH) ∧
    (0 ∈ curvatureSet M 1 → 2 * cA ≤ cH)

theorem rem_curved_vs_general_ne_verdict : rem_curved_vs_general_ne := by
  intro M cA cH hM hA hne
  obtain ⟨hr, hlaw, hc⟩ := id hM
  have c1 : M.cost 1 = cA := by rw [hc]; rfl
  have c2 : M.cost 2 = cH := by rw [hc]; rfl
  -- the curvature set for `c_A < c_H`
  have hset : cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1)) := by
    intro hlt
    have hpos : 0 < cH / cA - 1 := by
      rw [sub_pos, one_lt_div hA]; exact hlt
    ext lam
    rw [RemCurvedVsGeneral.mem_curvatureSet_one_iff hM, Set.mem_Iic, Real.le_log_iff_exp_le hpos,
      le_sub_iff_add_le, le_div_iff₀ hA]
    have hp : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
    have hu := Real.exp_pos lam
    constructor
    · rintro ⟨α, -, e0, e2⟩
      nlinarith [mul_le_mul_of_nonneg_left e0 hu.le]
    · intro h
      refine ⟨cA / curvedTransform lam 1, by positivity, by rw [div_mul_cancel₀ _ hp.ne'], ?_⟩
      rw [show cA / curvedTransform lam 1 * (Real.exp lam * curvedTransform lam 1) =
        Real.exp lam * cA by field_simp]
      linarith
  -- no `α ≥ 0` works when `c_H < c_A`
  have hnot : cH < cA → ∀ lam, lam ∉ curvatureSet M 1 := by
    intro hlt lam hmem
    obtain ⟨α, hα, -, e2⟩ := (RemCurvedVsGeneral.mem_curvatureSet_one_iff hM lam).1 hmem
    have : 0 ≤ α * (Real.exp lam * curvedTransform lam 1) :=
      mul_nonneg hα (mul_nonneg (Real.exp_pos lam).le (curvedTransform_pos one_pos).le)
    linarith
  refine ⟨hset, ⟨fun ⟨lam, hlam⟩ => ?_, fun hlt => ?_⟩, ⟨fun ⟨t, _, hmono, hbr⟩ => ?_, fun hlt => ?_⟩,
    fun h0 => ?_⟩
  · by_contra hge
    exact hnot (lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hne)) lam hlam
  · exact ⟨Real.log (cH / cA - 1), by rw [hset hlt]; exact le_rfl⟩
  · have h := hbr 2
    simp only [Model.agentUtility, payment_eq_of_law_eq_single (hlaw _), c1, c2] at h
    have := hmono (show (1 : Fin 3) ≤ 2 by decide)
    exact lt_of_le_of_ne (by linarith) hne
  · refine ⟨![0, cA, cA], fun o => by fin_cases o <;> simp [hA.le], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [Fin.le_def, hA.le]
    · intro j
      simp only [Model.agentUtility, payment_eq_of_law_eq_single (hlaw _), hc]
      fin_cases j <;> simp [hlt.le]
  · obtain ⟨α, -, e0, e2⟩ := (RemCurvedVsGeneral.mem_curvatureSet_one_iff hM 0).1 h0
    rw [curvedTransform_zero_left] at e0 e2
    rw [Real.exp_zero] at e2
    linarith

end CurvedContracts
