/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Results.PortLemma2

/-!
# Port of DRT Corollary 1

Source: DRT Cor 1 (PORTING #14, group G1).
Blueprint: `blueprint/curved/PortCorollary1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary1`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortCorollary1

/-! ### Witness: main.tex Example 35 at `λ = log 3`

`PortLemma2.convexModel`: deterministic rewards `y = (1, 2, 3)`, costs `c = (0, 3/10, 3/2)`, so
`R = (1, 2, 3)` and welfare `(1, 17/10, 3/2)`. At `λ = log 3`, `Φ = (2, 8, 26)/log 3`, and the
agent's line at `α = s log 3` is `s (2, 8, 26) − c`. Each action is the unique best response at
some `α ∈ [0, 1]` (`s = 0`, `3/50`, `1/10`), so `curvedImpl = {0, 1, 2}`, enumerated as `0, 1, 2`.
-/

open PortLemma2

theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem log3_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith

theorem expTransfer_convexModel_log3 :
    expTransfer convexModel (Real.log 3) 0 = 2 / Real.log 3 ∧
      expTransfer convexModel (Real.log 3) 1 = 8 / Real.log 3 ∧
      expTransfer convexModel (Real.log 3) 2 = 26 / Real.log 3 := by
  obtain ⟨h1, h2, h3⟩ := PortLemma2.phi_log 3 (by norm_num) (by norm_num)
  simp only [expTransfer_convexModel]
  norm_num [h1, h2, h3]

/-- The agent's line at `α = s log 3`, `λ = log 3`. -/
theorem line_convexModel_log3 (s : ℝ) (b : Fin 3) :
    s * Real.log 3 * expTransfer convexModel (Real.log 3) b - convexModel.cost b =
      s * ![2, 8, 26] b - ![0, 3/10, 3/2] b := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_convexModel_log3
  have hL : Real.log 3 ≠ 0 := log3_pos.ne'
  fin_cases b <;> simp [h0, h1, h2, cost_convexModel] <;> field_simp

theorem implements_convexModel_log3 {s : ℝ} (hs : 0 ≤ s) {a : Fin 3}
    (h : ∀ j, j ≠ a →
      s * ![2, 8, 26] j - ![0, 3/10, 3/2] j < s * ![2, 8, 26] a - ![0, 3/10, 3/2] a) :
    Implements convexModel (curvedWage convexModel (s * Real.log 3) (Real.log 3)) a := by
  refine implements_of_strict_of_zero_cost (z := 0)
    (limitedLiability_curvedWage _ _ (mul_nonneg hs log3_pos.le) isSetting_convexModel.1) rfl
    fun j hj => ?_
  rw [agentUtility_curvedWage, agentUtility_curvedWage, line_convexModel_log3,
    line_convexModel_log3]
  exact h j hj

theorem curvedImpl_convexModel_log3 : curvedImpl convexModel (Real.log 3) = Set.univ := by
  have hL := log3_pos
  have hL2 := log3_le_two
  ext a
  simp only [Set.mem_univ, iff_true]
  fin_cases a
  · refine ⟨0 * Real.log 3, ⟨by simp, by simp⟩, implements_convexModel_log3 le_rfl ?_⟩
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num
  · refine ⟨3 / 50 * Real.log 3, ⟨by positivity, by linarith⟩,
      implements_convexModel_log3 (by norm_num) ?_⟩
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num
  · refine ⟨1 / 10 * Real.log 3, ⟨by positivity, by linarith⟩,
      implements_convexModel_log3 (by norm_num) ?_⟩
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num

theorem Ncurved_convexModel_log3 : Ncurved convexModel (Real.log 3) = 3 := by
  rw [Ncurved, curvedImpl_convexModel_log3, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The enumeration `0, 1, 2` of `curvedImpl convexModel (log 3)`. -/
def enum (i : ℕ) : Fin 3 := if i = 0 then 0 else if i = 1 then 1 else 2

theorem isCurvedImplEnum_convexModel_log3 :
    IsCurvedImplEnum convexModel (Real.log 3) enum := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_convexModel_log3
  have hL := log3_pos
  refine ⟨?_, ?_⟩
  · rw [Ncurved_convexModel_log3]
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    interval_cases i <;> interval_cases j <;>
      simp only [enum, h0, h1, h2, ite_true, ite_false, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one] <;>
      exact (div_lt_div_iff_of_pos_right hL).2 (by norm_num)
  · rw [Ncurved_convexModel_log3, curvedImpl_convexModel_log3]
    ext a
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_univ, iff_true]
    fin_cases a
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩

/-- At `α = log 3/15` the lines of actions 1 and 2 tie on top (`7/30`; action 0 has `2/15`), and
the principal's welfare tie-break keeps action 1 (welfare `17/10 > 3/2`). -/
theorem implements_one_log3 :
    Implements convexModel (curvedWage convexModel (1 / 15 * Real.log 3) (Real.log 3)) 1 := by
  rw [implements_curvedWage_iff_onUpperEnvelopeWelfare]
  refine ⟨?_, fun b => ?_, fun b _ => ?_⟩
  · rw [line_convexModel_log3]; norm_num
  · rw [line_convexModel_log3, line_convexModel_log3]; fin_cases b <;> norm_num
  · simp only [expReward_convexModel, cost_convexModel]; fin_cases b <;> norm_num

/-- `α_{e 2}(log 3) = α_{1,2}(log 3) = (3/2 − 3/10)/(18/log 3) = log 3/15` (`minShareCurved_succ`,
the proved part of Cor 3: an infimum, not attained). -/
theorem minShareCurved_two_log3 :
    minShareCurved convexModel (Real.log 3) (enum 2) = 1 / 15 * Real.log 3 := by
  obtain ⟨-, h1, h2⟩ := expTransfer_convexModel_log3
  have hL := log3_pos
  have hs := minShareCurved_succ isSetting_convexModel isCurvedImplEnum_convexModel_log3 (j := 1)
    (by rw [Ncurved_convexModel_log3]; norm_num)
  refine hs.trans ?_
  have e1 : enum 1 = 1 := rfl
  have e2 : enum (1 + 1) = 2 := rfl
  rw [e1, e2, indiffShareCurved, h1, h2, cost_convexModel]
  field_simp
  norm_num

end PortCorollary1

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`, `i = 0`, `α = α* = 3 ln 2/13`: action 0
-- is implemented at `α*`, but `α* < α_{e 1}(λ) = α*` fails.
/-- **Port of DRT Cor 1 (fixed λ).** (PORTING #14.) Along an enumeration `e` of `curvedImpl M λ`
by increasing `Φ(λ)`, for `α ∈ [0, 1]`: if `i + 1 < N_λ`, the curved contract `(α, λ)` implements
`e i` iff `α_{e i}(λ) ≤ α < α_{e (i+1)}(λ)`; for the last action, iff `α_{e i}(λ) ≤ α`. -/
def port_corollary1 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i < Ncurved M lam →
      ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        (i + 1 < Ncurved M lam → (Implements M (curvedWage M α lam) (e i) ↔
          minShareCurved M lam (e i) ≤ α ∧ α < minShareCurved M lam (e (i + 1)))) ∧
        (i + 1 = Ncurved M lam → (Implements M (curvedWage M α lam) (e i) ↔
          minShareCurved M lam (e i) ≤ α))

theorem port_corollary1_verdict : ¬ port_corollary1 := by
  -- Witness: main.tex Example 35 (`PortLemma2.convexModel`) at `λ = log 3`, `i = 1`,
  -- `α = log 3/15`: `curvedImpl = {0, 1, 2}` (enumerated `0, 1, 2`), action 1 is implemented at
  -- `α` (tie with action 2, welfare tie-break), but `α_{e 2}(log 3) = log 3/15 = α`, so
  -- `α < α_{e 2}(log 3)` fails.
  intro h
  have hα : 1 / 15 * Real.log 3 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by have := PortCorollary1.log3_pos; positivity, by
      have := PortCorollary1.log3_le_two; linarith⟩
  have key := ((h PortLemma2.convexModel PortLemma2.isSetting_convexModel (Real.log 3)
    PortCorollary1.enum PortCorollary1.isCurvedImplEnum_convexModel_log3 1
    (by rw [PortCorollary1.Ncurved_convexModel_log3]; norm_num) _ hα).1
    (by rw [PortCorollary1.Ncurved_convexModel_log3]; norm_num)).1
    PortCorollary1.implements_one_log3
  rw [PortCorollary1.minShareCurved_two_log3] at key
  exact lt_irrefl _ key.2

end CurvedContracts
