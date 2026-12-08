/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# Port of DRT's example after Observation 3 (App. D.1)

Source: DRT App. D.1, the example after Obs 3 (PORTING #10, group G1).
Blueprint: `blueprint/curved/PortObservation3Example.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_observation3_example`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortObservation3Example

/-! ### Helpers for the refutation of `port_observation3_example`: witness O3 (PORTING §4)

Ported from auditor C (`blueprint/curved/audit/lean/C_C_RefuteO3.lean`). -/

/-- DRT's Observation 3 example: `x = (1, 3, 6)`, action `i` leads to outcome `i`,
`c = (0, 1, 2)`. -/
noncomputable def O3M : Model (Fin 3) (Fin 3) where
  law i := StdSimplex.single i
  cost := ![0, 1, 2]
  cost_nonneg := by intro a; fin_cases a <;> simp
  reward := ![1, 3, 6]

theorem O3M_isExample : IsObservation3Example O3M := ⟨rfl, fun _ => rfl, rfl⟩

theorem exp_neg_log_two_mul (n : ℕ) : Real.exp (-Real.log 2 * n) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [show -Real.log 2 * (n : ℝ) = Real.log (((2 : ℝ) ^ n)⁻¹) by
    rw [Real.log_inv, Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

theorem payment_O3M (w : Fin 3 → ℝ) (a : Fin 3) : O3M.payment w a = w a := by
  simp [Model.payment, O3M, expectedUtility_single]

end PortObservation3Example

-- EXPECTED FALSE: witness O3 (PORTING §4: DRT's own example) at `λ = −ln 2`:
-- `curvedImpl = {0}` (the least share at which action 2 is a best response is
-- `α_{1,2} = 64 ln 2/7 ≈ 6.34 > 1`; `128 ln 2/31` is only its indifference share with action 0),
-- and the share `64 ln 2/7` implements action 2. (Both conjuncts hold for `λ > λ̄ ≈ −0.1644`;
-- auditor E, round 1.)
/-- **Port of DRT App. D.1, the example after Obs 3 (fixed λ).** (PORTING #10.) In DRT's example
(`x = (1, 3, 6)`, action `i` leads to outcome `i` surely, `c = (0, 1, 2)`), for every curvature
`λ`, exactly the first and the last action are implemented by curved contracts with
`α ∈ [0, 1]`, and the curved contract at the indifference share `α_{1,2}(λ)` (of the middle and
the last action) implements the first action. -/
def port_observation3_example : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsObservation3Example M → ∀ lam : ℝ,
    curvedImpl M lam = {0, 2} ∧
      Implements M (curvedWage M (indiffShareCurved M lam 1 2) lam) 0

theorem port_observation3_example_verdict : ¬ port_observation3_example := by
  -- Witness O3 (auditor C), DRT's own example, at `λ = −ln 2`: at the share `α_{1,2}(λ)` the
  -- agent gets `7` from the middle action and only `32/7` from the first, so the first action
  -- is not a best response (the second conjunct fails).
  intro h
  have himp := (h PortObservation3Example.O3M PortObservation3Example.O3M_isExample
    (-Real.log 2)).2
  have hbr := himp.1.1 1
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL0 : -L ≠ 0 := by linarith
  have e1 : Real.exp (-L * 1) = 1 / 2 := by
    have := PortObservation3Example.exp_neg_log_two_mul 1; norm_num at this ⊢; simpa using this
  have e3 : Real.exp (-L * 3) = 1 / 8 := by
    have := PortObservation3Example.exp_neg_log_two_mul 3; norm_num at this ⊢; linarith [this]
  have e6 : Real.exp (-L * 6) = 1 / 64 := by
    have := PortObservation3Example.exp_neg_log_two_mul 6; norm_num at this ⊢; linarith [this]
  have hr : PortObservation3Example.O3M.reward = ![1, 3, 6] := rfl
  have hc : PortObservation3Example.O3M.cost = ![0, 1, 2] := rfl
  simp only [Model.agentUtility, PortObservation3Example.payment_O3M, curvedWage,
    indiffShareCurved, expTransfer, curvedTransform, hL0, ite_false, hr, hc] at hbr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hbr
  rw [e1, e3, e6] at hbr
  have key : (2 - 1) / ((1 / 64 - 1) / -L - (1 / 8 - 1) / -L) * ((1 / 8 - 1) / -L) - 1 =
        (7 : ℝ) ∧
      (2 - 1) / ((1 / 64 - 1) / -L - (1 / 8 - 1) / -L) * ((1 / 2 - 1) / -L) - 0 =
        (32 / 7 : ℝ) := by
    constructor <;> field_simp <;> ring
  rw [key.1, key.2] at hbr
  norm_num at hbr

end CurvedContracts
