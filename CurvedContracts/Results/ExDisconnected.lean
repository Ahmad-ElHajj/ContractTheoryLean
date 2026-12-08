/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Phi

/-!
# main.tex Example 20: a disconnected `Λ_a` (§5)

Source: main.tex §5, Example 20.
Blueprint: `blueprint/curved/ExDisconnected.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `ex_disconnected`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Example 20 (a disconnected `Λ_a` with two actions)** (weak setting: A2, A3, no A1;
user decision). Both actions have mean `1.3`; `S_2 − S_1 = 0.1 · (2, −3, 1)` on `[0, 1)`, `[1, 2)`,
`[2, 3)`; with `u = e^λ`, `Φ_2(λ) − Φ_1(λ) = 0.1 φ_λ(1) (u − 1)(u − 2)`; hence
`Λ_2 = (−∞, 0) ∪ (log 2, ∞)`, which is not closed. -/
def ex_disconnected : Prop :=
  ∀ M : Model (Fin 2) (Fin 4), IsDisconnectedExample M →
    IsWeakSetting M ∧ expReward M 0 = 13/10 ∧ expReward M 1 = 13/10 ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1, survival M 1 s - survival M 0 s = 2/10) ∧
    (∀ s ∈ Set.Ico (1 : ℝ) 2, survival M 1 s - survival M 0 s = -3/10) ∧
    (∀ s ∈ Set.Ico (2 : ℝ) 3, survival M 1 s - survival M 0 s = 1/10) ∧
    (∀ lam : ℝ, expTransfer M lam 1 - expTransfer M lam 0 =
      1/10 * curvedTransform lam 1 * (Real.exp lam - 1) * (Real.exp lam - 2)) ∧
    curvatureSet M 1 = Set.Iio 0 ∪ Set.Ioi (Real.log 2) ∧ ¬ IsClosed (curvatureSet M 1)

namespace ExDisconnected

variable {M : Model (Fin 2) (Fin 4)}

/-- The expected payments of Example 20. -/
theorem payment_eq (hM : IsDisconnectedExample M) (t : Fin 4 → ℝ) :
    M.payment t 0 = 2/5 * t 0 + 1/2 * t 2 + 1/10 * t 3 ∧
      M.payment t 1 = 1/5 * t 0 + 1/2 * t 1 + 1/10 * t 2 + 1/5 * t 3 := by
  obtain ⟨-, h0, h1, -, -⟩ := hM
  constructor
  · simp only [Model.payment, expectedUtility, Fin.sum_univ_four, h0]
    simp
  · simp only [Model.payment, expectedUtility, Fin.sum_univ_four, h1]
    simp

/-- The survival functions of Example 20, as sums over the four outcomes. -/
theorem survival_eq (hM : IsDisconnectedExample M) (a : Fin 2) (s : ℝ) :
    survival M a s = ∑ j : Fin 4, if s < ![0, 1, 2, 3] j then (M.law a).weights j else 0 := by
  rw [survival, Finset.sum_filter, hM.1]

end ExDisconnected

theorem ex_disconnected_verdict : ex_disconnected := by
  intro M hM
  obtain ⟨hr, hw0, hw1, hc0, hc1⟩ := id hM
  have r0 : M.reward 0 = 0 := by rw [hr]; rfl
  have r1 : M.reward 1 = 1 := by rw [hr]; rfl
  have r2 : M.reward 2 = 2 := by rw [hr]; rfl
  have r3 : M.reward 3 = 3 := by rw [hr]; rfl
  obtain ⟨p0, p1⟩ := ExDisconnected.payment_eq hM M.reward
  have hR0 : expReward M 0 = 13/10 := by
    rw [expReward, p0, r0, r2, r3]; norm_num
  have hR1 : expReward M 1 = 13/10 := by
    rw [expReward, p1, r0, r1, r2, r3]; norm_num
  -- the transfer difference
  have hD : ∀ lam : ℝ, expTransfer M lam 1 - expTransfer M lam 0 =
      1/10 * curvedTransform lam 1 * (Real.exp lam - 1) * (Real.exp lam - 2) := by
    intro lam
    obtain ⟨q0, q1⟩ := ExDisconnected.payment_eq hM (fun j => curvedTransform lam (M.reward j))
    rw [expTransfer, expTransfer, q0, q1, r0, r1, r2, r3]
    have h2 : curvedTransform lam 2 = curvedTransform lam 1 + Real.exp lam * curvedTransform lam 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, curvedTransform_add, mul_one]
    have h3 : curvedTransform lam 3 =
        curvedTransform lam 1 + Real.exp lam * curvedTransform lam 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, curvedTransform_add, mul_one]
    rw [curvedTransform_zero_right, h3, h2]
    ring
  -- `Λ_2`
  have hset : curvatureSet M 1 = Set.Iio 0 ∪ Set.Ioi (Real.log 2) := by
    ext lam
    rw [mem_curvatureSet_iff]
    have hp : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
    have hiff : (∃ α : ℝ, 0 ≤ α ∧ ∀ b : Fin 2,
        α * expTransfer M lam b - M.cost b ≤ α * expTransfer M lam 1 - M.cost 1) ↔
        0 < expTransfer M lam 1 - expTransfer M lam 0 := by
      constructor
      · rintro ⟨α, hα, h⟩
        have := h 0
        rw [hc0] at this
        by_contra hneg
        replace hneg := not_lt.1 hneg
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hα hneg]
      · intro hpos
        refine ⟨M.cost 1 / (expTransfer M lam 1 - expTransfer M lam 0), by positivity,
          fun b => ?_⟩
        fin_cases b
        · show _ * expTransfer M lam 0 - M.cost 0 ≤ _
          rw [hc0]
          have : M.cost 1 / (expTransfer M lam 1 - expTransfer M lam 0) *
              (expTransfer M lam 1 - expTransfer M lam 0) = M.cost 1 := by field_simp
          nlinarith
        · exact le_rfl
    rw [hiff, hD]
    have hu := Real.exp_pos lam
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    rw [show 1/10 * curvedTransform lam 1 * (Real.exp lam - 1) * (Real.exp lam - 2) =
      (1/10 * curvedTransform lam 1) * ((Real.exp lam - 1) * (Real.exp lam - 2)) by ring,
      mul_pos_iff_of_pos_left (by positivity), mul_pos_iff]
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; linarith
      · left; exact Real.exp_lt_one_iff.1 (by linarith)
    · rintro (h | h)
      · right; have := Real.exp_lt_one_iff.2 h; constructor <;> linarith
      · left; constructor <;> linarith
  refine ⟨⟨fun j => by rw [hr]; fin_cases j <;> norm_num, ⟨0, fun a => ?_, fun a ha => ?_⟩,
    ⟨0, hc0⟩⟩, hR0, hR1, ?_, ?_, ?_, hD, hset, ?_⟩
  · fin_cases a
    · exact le_rfl
    · show expReward M 1 - M.cost 1 ≤ expReward M 0 - M.cost 0
      rw [hR0, hR1, hc0]; linarith
  · have := ha 0
    fin_cases a
    · rfl
    · exfalso
      change expReward M 0 - M.cost 0 ≤ expReward M 1 - M.cost 1 at this
      rw [hR0, hR1, hc0] at this
      linarith
  · intro s hs
    rw [ExDisconnected.survival_eq hM, ExDisconnected.survival_eq hM, Fin.sum_univ_four,
      Fin.sum_univ_four]
    have e0 : ¬ s < 0 := not_lt.2 hs.1
    have e2 : s < 2 := by linarith [hs.2]
    have e3 : s < 3 := by linarith [hs.2]
    simp [e0, hs.2, e2, e3, hw0, hw1]
    norm_num
  · intro s hs
    rw [ExDisconnected.survival_eq hM, ExDisconnected.survival_eq hM, Fin.sum_univ_four,
      Fin.sum_univ_four]
    have e0 : ¬ s < 0 := not_lt.2 (by linarith [hs.1])
    have e1 : ¬ s < 1 := not_lt.2 hs.1
    have e3 : s < 3 := by linarith [hs.2]
    simp [e0, e1, hs.2, e3, hw0, hw1]
    norm_num
  · intro s hs
    rw [ExDisconnected.survival_eq hM, ExDisconnected.survival_eq hM, Fin.sum_univ_four,
      Fin.sum_univ_four]
    have e0 : ¬ s < 0 := not_lt.2 (by linarith [hs.1])
    have e1 : ¬ s < 1 := not_lt.2 (by linarith [hs.1])
    have e2 : ¬ s < 2 := not_lt.2 hs.1
    simp [e0, e1, e2, hs.2, hw0, hw1]
    norm_num
  · intro hcl
    have h0 : (0 : ℝ) ∈ closure (curvatureSet M 1) := by
      refine closure_mono (hset ▸ Set.subset_union_left) ?_
      rw [closure_Iio]
      exact le_rfl
    rw [hcl.closure_eq, hset] at h0
    rcases h0 with h0 | h0
    · exact lt_irrefl _ h0
    · exact absurd (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (not_lt.2 (le_of_lt h0))

end CurvedContracts
