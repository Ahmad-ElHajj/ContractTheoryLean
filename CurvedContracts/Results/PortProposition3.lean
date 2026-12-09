/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Proposition3

/-!
# Port of DRT Proposition 3

Source: DRT Prop 3 (PORTING #37, group G2).
Blueprint: `blueprint/curved/PortProposition3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition3`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortProposition3

/-! ### Witness P3 (PORTING §4)

Outcomes `x = (0, 1, 2, 3)`; action `0` is `δ₁` (cost `0`), action `1` is `(3/10)δ₀ + (7/10)δ₂`
(cost `1/2`), action `2` is `(3/10, 1/10, 3/10, 3/10)` (cost `11/20`). The monotone contract
`(0, 0, 5/7, 5/7)` makes action `1` a best response, so by DRT Prop 3 no cheaper rival mixture
dominates it. But curved increments over equally spaced rewards are geometric: with `r = e^λ` and
`s = α φ_λ(1)`, the constraints against actions `0` and `2` read `s (7r − 3)/10 ≥ 1/2` and
`s (3r² − r)/10 ≤ 1/20`, which force `0.15 r² − 0.085 r + 0.015 ≤ 0`, impossible (negative
discriminant). So `Λ_1 = ∅`. -/

/-- The outcome distributions of witness P3. -/
noncomputable def P3Weights : Fin 3 → Fin 4 → ℝ :=
  ![![0, 1, 0, 0], ![3 / 10, 0, 7 / 10, 0], ![3 / 10, 1 / 10, 3 / 10, 3 / 10]]

theorem P3Weights_nonneg (i : Fin 3) (o : Fin 4) : 0 ≤ P3Weights i o := by
  fin_cases i <;> fin_cases o <;> norm_num [P3Weights]

theorem P3Weights_sum (i : Fin 3) : ∑ o, P3Weights i o = 1 := by
  fin_cases i <;> simp [P3Weights, Fin.sum_univ_four] <;> norm_num

/-- **Witness P3**: rewards `(0, 1, 2, 3)`, laws `δ₁`, `(3/10, 0, 7/10, 0)`,
`(3/10, 1/10, 3/10, 3/10)`, costs `(0, 1/2, 11/20)`. -/
noncomputable def P3 : Model (Fin 3) (Fin 4) where
  law i := simplexOfFun (P3Weights i) (P3Weights_nonneg i) (P3Weights_sum i)
  cost := ![0, 1 / 2, 11 / 20]
  cost_nonneg := by intro a; fin_cases a <;> norm_num
  reward := ![0, 1, 2, 3]

theorem P3_reward : P3.reward = ![0, 1, 2, 3] := rfl
theorem P3_cost : P3.cost = ![0, 1 / 2, 11 / 20] := rfl

theorem payment_P3 (t : Fin 4 → ℝ) :
    P3.payment t 0 = t 1 ∧ P3.payment t 1 = 3 / 10 * t 0 + 7 / 10 * t 2 ∧
      P3.payment t 2 = 3 / 10 * t 0 + 1 / 10 * t 1 + 3 / 10 * t 2 + 3 / 10 * t 3 := by
  simp only [Model.payment, P3, expectedUtility_simplexOfFun, Fin.sum_univ_four, P3Weights]
  simp

theorem monotone_P3_reward : Monotone P3.reward := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (norm_num at hij; done) | norm_num [P3_reward]

/-- The monotone contract `(0, 0, 5/7, 5/7)` makes action `1` a best response. -/
theorem monotonelyImplementable_P3 : MonotonelyImplementable P3 1 := by
  refine ⟨![0, 0, 5 / 7, 5 / 7], fun o => ?_, fun i j hij => ?_, fun j => ?_⟩
  · fin_cases o <;> norm_num
  · fin_cases i <;> fin_cases j <;> first | (norm_num at hij; done) | norm_num
  · obtain ⟨h0, h1, h2⟩ := payment_P3 ![0, 0, 5 / 7, 5 / 7]
    simp only [Model.agentUtility, P3_cost]
    fin_cases j <;> simp [h0, h1, h2] <;> norm_num

/-- At no curvature is action `1` of P3 a best response to a curved contract: `Λ_1 = ∅`. -/
theorem not_curvedImplementable_P3 : ¬ CurvedImplementable P3 1 := by
  rintro ⟨lam, α, hα, hbr⟩
  have h0 := hbr 0
  have h2 := hbr 2
  rw [agentUtility_curvedWage, agentUtility_curvedWage] at h0 h2
  have hφ0 : curvedTransform lam 0 = 0 := curvedTransform_zero_right lam
  have hφ2 : curvedTransform lam 2 = curvedTransform lam 1 * (1 + Real.exp lam) := by
    have := curvedTransform_two_mul lam 1
    rwa [mul_one, mul_one] at this
  have hφ3 : curvedTransform lam 3 =
      curvedTransform lam 1 * (1 + Real.exp lam + Real.exp lam ^ 2) := by
    have := curvedTransform_three_mul lam 1
    rwa [mul_one, mul_one] at this
  obtain ⟨p0, p1, p2⟩ := payment_P3 fun j => curvedTransform lam (P3.reward j)
  have T0 : expTransfer P3 lam 0 = curvedTransform lam 1 := by
    rw [expTransfer, p0, P3_reward]; simp
  have T1 : expTransfer P3 lam 1 = 7 / 10 * curvedTransform lam 2 := by
    rw [expTransfer, p1, P3_reward]; simp [hφ0]
  have T2 : expTransfer P3 lam 2 = 1 / 10 * curvedTransform lam 1 +
      3 / 10 * curvedTransform lam 2 + 3 / 10 * curvedTransform lam 3 := by
    rw [expTransfer, p2, P3_reward]; simp [hφ0]
  rw [T0, T1, hφ2, P3_cost] at h0
  rw [T1, T2, hφ2, hφ3, P3_cost] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h2
  set r := Real.exp lam with hr
  set s := α * curvedTransform lam 1 with hs
  have hs0 : 0 ≤ s := mul_nonneg hα (curvedTransform_pos one_pos).le
  have hA : 1 / 2 ≤ s * (7 / 10 * r - 3 / 10) := by
    rw [hs]; nlinarith
  have hB : s * (3 / 10 * r ^ 2 - 1 / 10 * r) ≤ 1 / 20 := by
    rw [hs]; nlinarith
  have hp : 0 < 7 / 10 * r - 3 / 10 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 hcon]
  have hq : 0 < 3 / 10 * r ^ 2 - 1 / 10 * r := by nlinarith
  have e1 := mul_le_mul_of_nonneg_left hA hq.le
  have e2 := mul_le_mul_of_nonneg_left hB hp.le
  nlinarith [sq_nonneg (r - 17 / 60)]

end PortProposition3

-- EXPECTED FALSE: witness P3 (PORTING §4; `IsSetting`, sorted rewards): the monotone contract
-- `t = (0, 0, 5/7, 5/7)` makes action 1 a best response, but `Λ_1 = ∅`. (Only `⟸` fails; `⟹` is
-- main.tex Cor 22, first sentence.)
/-- **Port of DRT Prop 3 (sup over λ).** (PORTING #37; orchestrator decision 6.) An action is
curved-implementable (`Λ_a ≠ ∅`: a best response to some curved contract; DRT: monotonely
implementable) iff no convex combination of the other actions has a first-order stochastically
dominating distribution at a lower cost. Hypothesis added: `Monotone M.reward`, which ties the
outcome order (of first-order dominance) to the rewards that curved contracts see; DRT's §2
convention assumes it.

Note (auditor D, round 1): as in Stage B, there is no setting hypothesis, and in particular no
hypothesis of nonnegative rewards. With negative rewards curved contracts need not have limited
liability, unlike DRT's monotone contracts. The expected refutation (witness P3) is an
`IsSetting` instance, so this does not affect it. -/
def port_proposition3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O), Monotone M.reward →
    ∀ a : A, (CurvedImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a)

theorem port_proposition3_verdict : ¬ port_proposition3 := by
  -- Witness P3: no cheaper rival mixture dominates action `1` (it is monotonely implementable),
  -- yet `Λ_1 = ∅`.
  intro h
  have hdom : ¬ HasCheaperDominatingRivalMixture PortProposition3.P3 1 :=
    (proposition3 PortProposition3.P3 1).1 PortProposition3.monotonelyImplementable_P3
  exact PortProposition3.not_curvedImplementable_P3
    ((h PortProposition3.P3 PortProposition3.monotone_P3_reward 1).2 hdom)

end CurvedContracts
