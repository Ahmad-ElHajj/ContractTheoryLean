/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction

/-!
# Port of DRT Corollary 4

Source: DRT Cor 4 (PORTING #17, group G1).
Blueprint: `blueprint/curved/PortCorollary4.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_corollary4_a`: true (PORTING).
* `port_corollary4_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortCorollary4

/-! ### Helpers for the refutation of `port_corollary4_b`: witness C4 (PORTING §4)

Ported from auditor C (`blueprint/curved/audit/lean/C_C_RefuteC4.lean`). -/

/-- C4, setting `M`: `x = (0, 2, 4)`, action 0 is `δ₀` (cost 0), action 1 is `δ₂` (cost 1). -/
noncomputable def C4M : Model (Fin 2) (Fin 3) where
  law i := StdSimplex.single (![0, 1] i)
  cost := ![0, 1]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 2, 4]

/-- C4, setting `M′`: same rewards and costs; action 1 is `½δ₀ + ½δ₄`. -/
noncomputable def C4M' : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then StdSimplex.single 0
    else mix (1 / 2) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)
  cost := ![0, 1]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 2, 4]

theorem C4M_reward : C4M.reward = ![0, 2, 4] := rfl
theorem C4M_cost : C4M.cost = ![0, 1] := rfl
theorem C4M'_reward : C4M'.reward = ![0, 2, 4] := rfl
theorem C4M'_cost : C4M'.cost = ![0, 1] := rfl

theorem pay_M (w : Fin 3 → ℝ) : C4M.payment w 0 = w 0 ∧ C4M.payment w 1 = w 1 := by
  simp [Model.payment, C4M, expectedUtility_single]

theorem pay_M' (w : Fin 3 → ℝ) :
    C4M'.payment w 0 = w 0 ∧ C4M'.payment w 1 = 1 / 2 * w 0 + 1 / 2 * w 2 := by
  refine ⟨by simp [Model.payment, C4M', expectedUtility_single], ?_⟩
  simp only [Model.payment, C4M', one_ne_zero, ite_false, expectedUtility_mix,
    expectedUtility_single]
  norm_num

theorem expR_M (a : Fin 2) : expReward C4M a = ![0, 2] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_M _).1, C4M_reward]; simp
  · simp only [expReward]; rw [(pay_M _).2, C4M_reward]; simp

theorem expR_M' (a : Fin 2) : expReward C4M' a = ![0, 2] a := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [expReward]; rw [(pay_M' _).1, C4M'_reward]; simp
  · simp only [expReward]; rw [(pay_M' _).2, C4M'_reward]; simp; norm_num

theorem setting_of (M : Model (Fin 2) (Fin 3)) (hr : M.reward = ![0, 2, 4])
    (hc : M.cost = ![0, 1]) (hR : ∀ a, expReward M a = ![0, 2] a) : IsSetting M := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [hr]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab
    rw [hR, hR] at hab
    revert hab
    fin_cases a <;> fin_cases b <;> norm_num [hc]
  · refine ⟨1, ?_, ?_⟩
    · intro a'; fin_cases a' <;> simp [hR, hc]
    · intro y hy
      have h1 := hy 1
      fin_cases y
      · simp [hR, hc] at h1
      · rfl
  · exact ⟨0, by simp [hc]⟩

theorem exp_log_two_mul (n : ℕ) : Real.exp (Real.log 2 * n) = 2 ^ n := by
  rw [show Real.log 2 * (n : ℝ) = Real.log (2 ^ n) by rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

end PortCorollary4

/-- **Port of DRT Cor 4 (fixed λ; both roles of `R` preserved).** (PORTING #17(a).) Two settings
whose actions correspond by a bijection `b` preserving expected rewards (the revenue), costs and
expected transfers `Φ(λ)` (the slope) have the same implementability and the same principal
payoff under every curved contract `(α, λ)` with `α ∈ [0, 1]`. Hypothesis added: `b` preserves
`Φ(λ)` (DRT's "same `R`" carries both roles of `R`). -/
def port_corollary4_a : Prop :=
  ∀ {A O A' O' : Type} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O'), IsSetting M → IsSetting M' → ∀ b : A ≃ A',
    (∀ a, expReward M' (b a) = expReward M a) → (∀ a, M'.cost (b a) = M.cost a) →
    ∀ lam : ℝ, (∀ a, expTransfer M' lam (b a) = expTransfer M lam a) →
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      (∀ a, Implements M (curvedWage M α lam) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧
        payoff M (curvedWage M α lam) = payoff M' (curvedWage M' α lam)

theorem port_corollary4_a_verdict : port_corollary4_a := by
  intro A O A' O' _ _ _ _ M M' _ _ b hR hc lam hΦ α _
  have hc' : ∀ a, M.cost a = M'.cost (b a) := fun a => (hc a).symm
  have hR' : ∀ a, expReward M a = expReward M' (b a) := fun a => (hR a).symm
  have hp : ∀ a, M.payment (curvedWage M α lam) a = M'.payment (curvedWage M' α lam) (b a) :=
    fun a => by rw [payment_curvedWage, payment_curvedWage, hΦ]
  exact ⟨implements_congr_equiv b hc' hR' hp, payoff_congr_equiv b hc' hR' hp⟩

-- EXPECTED FALSE: witness C4 (PORTING §4) at `λ = ln 2`, `α = ln 2/5`: both settings have
-- `R = (0, 2)` and the same costs, but `M` implements action 0 and `M′` action 1. (DRT: "This
-- property is special to linear contracts.")
/-- **Port of DRT Cor 4 (fixed λ; literal).** (PORTING #17(b).) As `port_corollary4_a`, but `b`
preserves only expected rewards and costs, as in DRT. -/
def port_corollary4_b : Prop :=
  ∀ {A O A' O' : Type} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O'), IsSetting M → IsSetting M' → ∀ b : A ≃ A',
    (∀ a, expReward M' (b a) = expReward M a) → (∀ a, M'.cost (b a) = M.cost a) →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      (∀ a, Implements M (curvedWage M α lam) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧
        payoff M (curvedWage M α lam) = payoff M' (curvedWage M' α lam)

theorem port_corollary4_b_verdict : ¬ port_corollary4_b := by
  -- Witness C4 (auditor C) at `λ = ln 2`, `α = ln 2/5`, with `b = id`: both settings have
  -- `R = (0, 2)` and costs `(0, 1)`, but `M′` implements action 1 (agent utilities `(0, 1/2)`)
  -- while in `M` action 1 is not a best response (agent utilities `(0, −2/5)`).
  intro h
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL0 : L ≠ 0 := hL.ne'
  have hα : L / 5 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have key := (h PortCorollary4.C4M PortCorollary4.C4M'
    (PortCorollary4.setting_of _ rfl rfl PortCorollary4.expR_M)
    (PortCorollary4.setting_of _ rfl rfl PortCorollary4.expR_M')
    (Equiv.refl _) (fun a => by simp [PortCorollary4.expR_M, PortCorollary4.expR_M'])
    (fun a => rfl) L (L / 5) hα).1 1
  have e0 : Real.exp (L * 0) = 1 := by simp
  have e2 : Real.exp (L * 2) = 4 := by
    have := PortCorollary4.exp_log_two_mul 2; norm_num at this; exact this
  have e4 : Real.exp (L * 4) = 16 := by
    have := PortCorollary4.exp_log_two_mul 4; norm_num at this; exact this
  have uM0 : PortCorollary4.C4M.agentUtility (curvedWage PortCorollary4.C4M (L / 5) L) 0 = 0 := by
    rw [Model.agentUtility, (PortCorollary4.pay_M _).1]
    simp [curvedWage, curvedTransform, hL0, PortCorollary4.C4M_reward, PortCorollary4.C4M_cost]
  have uM1 : PortCorollary4.C4M.agentUtility (curvedWage PortCorollary4.C4M (L / 5) L) 1 =
      -2 / 5 := by
    rw [Model.agentUtility, (PortCorollary4.pay_M _).2]
    simp only [curvedWage, curvedTransform, hL0, ite_false, PortCorollary4.C4M_reward,
      PortCorollary4.C4M_cost, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [e2]; field_simp; norm_num
  have uM'0 : PortCorollary4.C4M'.agentUtility (curvedWage PortCorollary4.C4M' (L / 5) L) 0 =
      0 := by
    rw [Model.agentUtility, (PortCorollary4.pay_M' _).1]
    simp [curvedWage, curvedTransform, hL0, PortCorollary4.C4M'_reward, PortCorollary4.C4M'_cost]
  have uM'1 : PortCorollary4.C4M'.agentUtility (curvedWage PortCorollary4.C4M' (L / 5) L) 1 =
      1 / 2 := by
    rw [Model.agentUtility, (PortCorollary4.pay_M' _).2]
    simp only [curvedWage, curvedTransform, hL0, ite_false, PortCorollary4.C4M'_reward,
      PortCorollary4.C4M'_cost, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [e0, e4]; field_simp; norm_num
  have hM' : Implements PortCorollary4.C4M' (curvedWage PortCorollary4.C4M' (L / 5) L) 1 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j; fin_cases j
      · simp only [Fin.zero_eta, uM'0, uM'1]; norm_num
      · exact le_rfl
    · intro j hj; fin_cases j
      · have := hj 1; simp only [uM'1, Fin.zero_eta, uM'0] at this
        norm_num at this
      · exact le_rfl
    · show 0 ≤ _; rw [uM'1]; norm_num
  have hM := key.mpr hM'
  have := hM.1.1 0
  rw [uM0, uM1] at this
  norm_num at this

end CurvedContracts
