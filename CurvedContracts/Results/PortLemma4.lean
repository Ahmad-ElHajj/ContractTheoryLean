/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Results.PortObservation6

/-!
# Port of DRT Lemma 4

Source: DRT Lemma 4 (PORTING #25, group G1).
Blueprint: `blueprint/curved/PortLemma4.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma4`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortLemma4

open PortObservation6

/-! ### Witness P (PORTING §4) at `λ = ln 2`

The model `PM` of `PortObservation6`: `x = (0, 3, 4)`; action `0` is `¾δ₀ + ¼δ₄` (cost `0`),
action `1` is `δ₃` (cost `19/10`). At `L = ln 2`, `Φ = (15/4, 7)/L`; `α = 0` implements action `0`
and `α = 1` implements action `1`, so `curvedImpl = {0, 1}`. -/

theorem expTransfer_PM :
    expTransfer PM (Real.log 2) 0 = 15 / 4 / Real.log 2 ∧
      expTransfer PM (Real.log 2) 1 = 7 / Real.log 2 := by
  have hL0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e0 : Real.exp (Real.log 2 * 0) = 1 := by simp
  have e3 : Real.exp (Real.log 2 * 3) = 8 := by
    have := exp_log_two_mul 3; norm_num at this; exact this
  have e4 : Real.exp (Real.log 2 * 4) = 16 := by
    have := exp_log_two_mul 4; norm_num at this; exact this
  constructor
  · rw [expTransfer, (pay_P _).1]
    simp only [curvedTransform, hL0, ite_false, PM_reward, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [e0, e4]; field_simp; norm_num
  · rw [expTransfer, (pay_P _).2]
    simp only [curvedTransform, hL0, ite_false, PM_reward, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [e3]; norm_num

theorem curvedImpl_PM : curvedImpl PM (Real.log 2) = Set.univ := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 < 65 / 38 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hLL : ∀ α : ℝ, 0 ≤ α → Model.LimitedLiability (curvedWage PM α (Real.log 2)) :=
    fun α hα => limitedLiability_curvedWage PM _ hα PM_setting.1
  refine Set.eq_univ_of_forall fun b => ?_
  fin_cases b
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    refine implements_of_strict_of_zero_cost (z := 0) (hLL 0 le_rfl) (by simp [PM_cost]) ?_
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp [agentUtility_curvedWage, PM_cost]
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    refine implements_of_strict_of_zero_cost (z := 0) (hLL 1 zero_le_one) (by simp [PM_cost]) ?_
    intro j hj
    fin_cases j
    · simp only [Fin.zero_eta, Fin.mk_one, agentUtility_curvedWage, PM_cost, one_mul]
      rw [expTransfer_PM.1, expTransfer_PM.2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (15 / 4 / Real.log 2 - 0 : ℝ) = 15 / 4 / Real.log 2 by ring, div_sub' hL.ne',
        div_lt_div_iff_of_pos_right hL]
      nlinarith
    · exact absurd rfl hj

theorem Ncurved_PM : Ncurved PM (Real.log 2) = 2 := by
  rw [Ncurved, curvedImpl_PM, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end PortLemma4

-- EXPECTED FALSE: witness P (PORTING §4) at `λ = ln 2`, `k = 1`: `W_{e 1} = 11/10`, while the sum
-- is `1 − 71/65 = −6/65`.
/-- **Port of DRT Lemma 4 (fixed λ).** (PORTING #25.) Along an enumeration `e` of
`curvedImpl M λ`, for every `k < N_λ`,
`R_{e k} − c_{e k} ≤ ∑_{i ≤ k} (R_{e i} − α_{e (i−1), e i}(λ) Φ_{e i}(λ))`. -/
def port_lemma4 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ k : ℕ, k < Ncurved M lam →
      welfare M (e k) ≤
        ∑ i ∈ Finset.range (k + 1),
          (expReward M (e i) - chainShareCurved M lam e i * expTransfer M lam (e i))

theorem port_lemma4_verdict : ¬ port_lemma4 := by
  -- Witness P at `λ = ln 2`, `e = (0, 1)`, `k = 1`: `W_{e 1} = 11/10`, while the sum is
  -- `R_0 + (R_1 − α_{0,1}(ln 2) Φ_1(ln 2)) = 1 + (3 − 266/65) = −6/65`.
  intro h
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT := PortLemma4.expTransfer_PM
  have he : IsCurvedImplEnum PortObservation6.PM (Real.log 2)
      (fun i => if i = 0 then 0 else 1) := by
    rw [IsCurvedImplEnum, PortLemma4.Ncurved_PM, PortLemma4.curvedImpl_PM]
    refine ⟨fun i hi j hj hij => ?_, ?_⟩
    · simp only [Set.mem_Iio] at hi hj
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simp only [ite_true, one_ne_zero, ite_false, hT.1, hT.2]
      exact div_lt_div_of_pos_right (by norm_num) hL
    · refine Set.eq_univ_of_forall fun b => ?_
      fin_cases b
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have key := h PortObservation6.PM PortObservation6.PM_setting (Real.log 2) _ he 1
    (by rw [PortLemma4.Ncurved_PM]; norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chainShareCurved, indiffShareCurved,
    welfare, one_ne_zero, ite_true, ite_false, zero_add, Nat.sub_self, hT.1, hT.2,
    PortObservation6.expR_P, PortObservation6.PM_cost] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
  field_simp at key
  norm_num at key

end CurvedContracts
