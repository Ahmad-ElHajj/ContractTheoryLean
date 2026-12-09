/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Results.PropBreaks
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# main.tex Example 37: raising `α` lowers the expected reward (§8)

Source: main.tex §8, Example 37.
Blueprint: `blueprint/curved/ExNonmono.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `ex_nonmono`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace ExNonmono

open PropBreaks

/-- Every model of main.tex Example 37 is `PropBreaks.nonmonoModel`. -/
theorem eq_nonmonoModel {M : Model (Fin 3) (Fin 3)} (h : IsNonmonoExample M) :
    M = nonmonoModel := by
  obtain ⟨hr, h0, h1, h2, hc⟩ := h
  have hl : M.law = nonmonoModel.law := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · apply StdSimplex.ext
      ext o
      show (M.law 2).weights o = (nonmonoModel.law 2).weights o
      rw [h2 o, show nonmonoModel.law 2 = nonmonoGamble from rfl, nonmonoGamble,
        simplexOfFun_weights]
  cases M with
  | mk law cost cost_nonneg reward =>
    simp only at hr hl hc
    subst hr hc hl
    rfl

theorem forall_fin3 {P : Fin 3 → Prop} : (∀ b, P b) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ b => by fin_cases b <;> assumption⟩

end ExNonmono

/-- **main.tex Example 37 (raising `α` lowers the expected reward)** (weak setting: A2, A3, no A1;
user decision). At `λ = 1/2`, `Φ = (0, 3.44, 5.11)` (exactly `(0, 2(e − 1), (4/5)(e² − 1))`) while
`R = (0, 2, 1.6)`. The agent chooses `O` for `α < 0.058`, `A` for `α ∈ [0.058, 0.179]` and `G` for
`α > 0.179`, the thresholds being exactly `α₁ = 1/(10(e − 1))` and `α₂ = 3/(4(e − 1)(2e − 3))`:
increasing the commission beyond `α₂` makes the agent switch to a costlier action with a lower
expected reward. With `λ = 0` action `G` is never chosen. -/
def ex_nonmono : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsNonmonoExample M →
    IsWeakSetting M ∧
    expTransfer M (1/2) 0 = 0 ∧ expTransfer M (1/2) 1 = 2 * (Real.exp 1 - 1) ∧
    expTransfer M (1/2) 2 = 4/5 * (Real.exp 2 - 1) ∧
    |expTransfer M (1/2) 1 - 344/100| < 5/1000 ∧ |expTransfer M (1/2) 2 - 511/100| < 5/1000 ∧
    expReward M 0 = 0 ∧ expReward M 1 = 2 ∧ expReward M 2 = 8/5 ∧
    (∀ α : ℝ, 0 ≤ α →
      (Implements M (curvedWage M α (1/2)) 0 ↔ α < 1 / (10 * (Real.exp 1 - 1))) ∧
      (Implements M (curvedWage M α (1/2)) 1 ↔ 1 / (10 * (Real.exp 1 - 1)) ≤ α ∧
        α ≤ 3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3))) ∧
      (Implements M (curvedWage M α (1/2)) 2 ↔ 3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3)) < α)) ∧
    |1 / (10 * (Real.exp 1 - 1)) - 58/1000| < 5/10000 ∧
    |3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3)) - 179/1000| < 5/10000 ∧
    ∀ α : ℝ, 0 ≤ α → ¬ Implements M (curvedWage M α 0) 2

theorem ex_nonmono_verdict : ex_nonmono := by
  intro M hM
  obtain rfl := ExNonmono.eq_nonmonoModel hM
  obtain ⟨e0, e1, e2⟩ := PropBreaks.expTransfer_nonmonoModel (1/2)
  obtain ⟨r0, r1, r2⟩ := PropBreaks.expReward_nonmonoModel
  have hφ2 : curvedTransform (1/2) 2 = 2 * (Real.exp 1 - 1) := by
    rw [curvedTransform_of_ne (by norm_num), show (1/2 : ℝ) * 2 = 1 by norm_num]
    ring
  have hφ4 : curvedTransform (1/2) 4 = 2 * (Real.exp 2 - 1) := by
    rw [curvedTransform_of_ne (by norm_num), show (1/2 : ℝ) * 4 = 2 by norm_num]
    ring
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hT1 : expTransfer PropBreaks.nonmonoModel (1/2) 1 = 2 * (Real.exp 1 - 1) := by
    rw [e1, hφ2]
  have hT2 : expTransfer PropBreaks.nonmonoModel (1/2) 2 = 4/5 * (Real.exp 2 - 1) := by
    rw [e2, hφ4]; ring
  have hc0 : PropBreaks.nonmonoModel.cost 0 = 0 := by simp [PropBreaks.cost_nonmonoModel]
  have hc1 : PropBreaks.nonmonoModel.cost 1 = 1/5 := by simp [PropBreaks.cost_nonmonoModel]
  have hc2 : PropBreaks.nonmonoModel.cost 2 = 1/2 := by simp [PropBreaks.cost_nonmonoModel]
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have hsq_lo : (2.7182818283 : ℝ) * 2.7182818283 < Real.exp 1 * Real.exp 1 :=
    mul_lt_mul'' hlo hlo (by norm_num) (by norm_num)
  have hsq_hi : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 :=
    mul_lt_mul'' hhi hhi (Real.exp_pos 1).le (Real.exp_pos 1).le
  have hp : 0 < 10 * (Real.exp 1 - 1) := by linarith
  have hD : 0 < 4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3) := by nlinarith
  refine ⟨PropBreaks.isWeakSetting_nonmonoModel, e0, hT1, hT2, ?_, ?_, r0, r1, r2, ?_, ?_, ?_, ?_⟩
  · rw [hT1, abs_sub_lt_iff]; constructor <;> linarith
  · rw [hT2, hexp2, abs_sub_lt_iff]; constructor <;> linarith
  · intro α hα
    have hαp : 0 ≤ α * (Real.exp 1 - 1) := mul_nonneg hα (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [implements_curvedWage_iff_onUpperEnvelopeWelfare]
      unfold OnUpperEnvelopeWelfare
      rw [ExNonmono.forall_fin3, ExNonmono.forall_fin3, e0, hT1, hT2, hexp2, r0, r1, r2, hc0,
        hc1, hc2, lt_div_iff₀ hp]
      constructor
      · rintro ⟨-, ⟨-, h1, -⟩, -, ht1, -⟩
        by_contra hcon
        replace hcon := not_lt.1 hcon
        have := ht1 (by linarith)
        norm_num at this
      · intro h
        have hA : α * (2 * (Real.exp 1 - 1)) - 1/5 < 0 := by linarith
        have hG : α * (4/5 * (Real.exp 1 * Real.exp 1 - 1)) - 1/2 < 0 := by
          nlinarith [mul_lt_mul_of_pos_left h (by linarith : (0 : ℝ) < Real.exp 1 + 1)]
        refine ⟨by simp, ⟨by simp, by linarith, by linarith⟩, fun _ => by simp,
          fun h' => by linarith, fun h' => by linarith⟩
    · rw [implements_curvedWage_iff_onUpperEnvelopeWelfare]
      unfold OnUpperEnvelopeWelfare
      rw [ExNonmono.forall_fin3, ExNonmono.forall_fin3, e0, hT1, hT2, hexp2, r0, r1, r2, hc0,
        hc1, hc2, div_le_iff₀ hp, le_div_iff₀ hD]
      constructor
      · rintro ⟨h0, ⟨-, -, h2⟩, -⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, ⟨by linarith, le_rfl, by linarith⟩, fun _ => by norm_num,
          fun _ => le_rfl, fun _ => by norm_num⟩
    · rw [implements_curvedWage_iff_onUpperEnvelopeWelfare]
      unfold OnUpperEnvelopeWelfare
      rw [ExNonmono.forall_fin3, ExNonmono.forall_fin3, e0, hT1, hT2, hexp2, r0, r1, r2, hc0,
        hc1, hc2, div_lt_iff₀ hD]
      constructor
      · rintro ⟨-, ⟨-, h1, -⟩, -, ht1, -⟩
        by_contra hcon
        replace hcon := not_lt.1 hcon
        have := ht1 (by linarith)
        norm_num at this
      · intro h
        have hs : 2 * Real.exp 1 - 3 ≤ 2.45 := by linarith
        have hk := mul_le_mul_of_nonneg_left hs hαp
        have hA : α * (2 * (Real.exp 1 - 1)) - 1/5 < α * (4/5 * (Real.exp 1 * Real.exp 1 - 1)) - 1/2 := by
          linarith
        have hG : 0 ≤ α * (4/5 * (Real.exp 1 * Real.exp 1 - 1)) - 1/2 := by linarith
        refine ⟨hG, ⟨by linarith, by linarith, le_rfl⟩, fun _ => by norm_num,
          fun h' => by linarith, fun _ => le_rfl⟩
  · rw [abs_sub_lt_iff]
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; linarith
    · rw [sub_lt_comm, lt_div_iff₀ hp]; linarith
  · rw [abs_sub_lt_iff]
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hD]; linarith
    · rw [sub_lt_comm, lt_div_iff₀ hD]; linarith
  · intro α hα h
    have := (bestResponse_curvedWage_iff _ 0).1 h.1.1 1
    rw [expTransfer_zero, expTransfer_zero, r1, r2, hc1, hc2] at this
    linarith

end CurvedContracts
