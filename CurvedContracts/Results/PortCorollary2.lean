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
# Port of DRT Corollary 2

Source: DRT Cor 2 (PORTING #15, group G1).
Blueprint: `blueprint/curved/PortCorollary2.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary2_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_corollary2_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortCorollary2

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

end PortCorollary2

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`: `e = (0, 1)`, with welfare `1`, then
-- `1/2`.
/-- **Port of DRT Cor 2 (fixed λ; welfare `R − c`).** (PORTING #15(a); orchestrator
decision 2.) Welfare `R − c` increases along the enumeration of `curvedImpl M λ`. -/
def port_corollary2_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i + 1 < Ncurved M lam →
      welfare M (e i) ≤ welfare M (e (i + 1))

theorem port_corollary2_a_verdict : ¬ port_corollary2_a := by
  -- Witness: main.tex Example 35 (`PortLemma2.convexModel`) at `λ = log 3`: `curvedImpl` is
  -- `{0, 1, 2}`, enumerated by increasing `Φ = (2, 8, 26)/log 3`, and welfare goes
  -- `1, 17/10, 3/2`; it drops from `e 1` to `e 2`.
  intro h
  have := h PortLemma2.convexModel PortLemma2.isSetting_convexModel (Real.log 3)
    PortCorollary2.enum PortCorollary2.isCurvedImplEnum_convexModel_log3 1
    (by rw [PortCorollary2.Ncurved_convexModel_log3]; norm_num)
  simp only [PortCorollary2.enum, welfare, PortLemma2.expReward_convexModel,
    PortLemma2.cost_convexModel] at this
  norm_num at this

/-- **Port of DRT Cor 2 (fixed λ; welfare `Φ − c`).** (PORTING #15(b); orchestrator
decision 2.) The welfare of `G_λ`, `Φ(λ) − c`, increases along the enumeration of
`curvedImpl M λ`. -/
def port_corollary2_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i + 1 < Ncurved M lam →
      expTransfer M lam (e i) - M.cost (e i) ≤ expTransfer M lam (e (i + 1)) - M.cost (e (i + 1))

theorem port_corollary2_b_verdict : port_corollary2_b := by
  intro A O _ _ M _ lam e he i hi
  obtain ⟨α, hα, himp⟩ := he.mem hi
  have hlt : expTransfer M lam (e i) < expTransfer M lam (e (i + 1)) :=
    he.expTransfer_lt (Nat.lt_succ_self i) hi
  have hbr := himp.1.1 (e i)
  rw [agentUtility_curvedWage, agentUtility_curvedWage] at hbr
  nlinarith [mul_le_mul_of_nonneg_right hα.2 (sub_nonneg.2 hlt.le)]

end CurvedContracts
