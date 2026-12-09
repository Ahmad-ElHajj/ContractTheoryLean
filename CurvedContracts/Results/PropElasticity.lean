/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Transfer

/-!
# main.tex Prop 24: a first-order test for curvature (§6)

Source: main.tex §6, Proposition 24.
Blueprint: `blueprint/curved/PropElasticity.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_elasticity`: not flagged (main.tex's claim).
* `prop_elasticity_zero`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropElasticity

variable {A O : Type*} [Fintype O] {M : Model A O}

/-- `P-UBC1`: a unique binding constraint persists near `λ₀`. -/
theorem uniqueBindingConstraint_eventually [Finite A] {lam₀ : ℝ} {i k : A}
    (h : UniqueBindingConstraint M lam₀ i k) :
    ∀ᶠ lam in 𝓝 lam₀, UniqueBindingConstraint M lam i k := by
  obtain ⟨hΦ, hc, hj⟩ := h
  have hcont : ∀ a, Continuous fun l => expTransfer M l a := fun a => continuous_expTransfer M a
  have hD : ContinuousAt (fun l => indiffShareCurved M l k i) lam₀ := by
    unfold indiffShareCurved
    exact continuousAt_const.div ((hcont i).sub (hcont k)).continuousAt (sub_ne_zero.2 hΦ.ne')
  have h1 : ∀ᶠ lam in 𝓝 lam₀, expTransfer M lam k < expTransfer M lam i :=
    (hcont k).continuousAt.eventually_lt (hcont i).continuousAt hΦ
  have h3 : ∀ᶠ lam in 𝓝 lam₀, ∀ j, j ≠ i → j ≠ k →
      indiffShareCurved M lam k i * expTransfer M lam j - M.cost j <
        indiffShareCurved M lam k i * expTransfer M lam i - M.cost i := by
    rw [Filter.eventually_all]
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h => absurd hji h
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun _ _ h => absurd hjk h
    have := ((hD.mul (hcont j).continuousAt).sub continuousAt_const).eventually_lt
      ((hD.mul (hcont i).continuousAt).sub continuousAt_const) (hj j hji hjk)
    exact this.mono fun _ h _ _ => h
  filter_upwards [h1, h3] with lam h1 h3
  exact ⟨h1, hc, h3⟩

/-- `P-UBC2`: under a unique binding constraint, `U_i = R_i − (c_i − c_k) Φ_i/(Φ_i − Φ_k)`. -/
theorem curvedUtility_eq_of_uniqueBindingConstraint (hr : ∀ j, 0 ≤ M.reward j) {lam : ℝ}
    {i k : A} (h : UniqueBindingConstraint M lam i k) :
    curvedUtility M lam i = expReward M i - (M.cost i - M.cost k) *
      (expTransfer M lam i / (expTransfer M lam i - expTransfer M lam k)) := by
  obtain ⟨-, hmem, hs⟩ := h.minCurvedShare_eq
  rw [curvedUtility, minCurvedPayment_eq M hr hmem, hs, indiffShareCurved]
  ring

/-- The derivative of `U_i` at a unique binding constraint against `k`, with `Φ'` written as
`transferDeriv M 1`. -/
theorem hasDerivAt_curvedUtility [Finite A] (hr : ∀ j, 0 ≤ M.reward j) {lam₀ : ℝ} {i k : A}
    (h : UniqueBindingConstraint M lam₀ i k) :
    HasDerivAt (fun lam => curvedUtility M lam i)
      ((M.cost i - M.cost k) * (transferDeriv M 1 lam₀ i * expTransfer M lam₀ k -
        expTransfer M lam₀ i * transferDeriv M 1 lam₀ k) /
          (expTransfer M lam₀ i - expTransfer M lam₀ k) ^ 2) lam₀ := by
  have hD : expTransfer M lam₀ i - expTransfer M lam₀ k ≠ 0 := sub_ne_zero.2 h.1.ne'
  have hloc : (fun lam => curvedUtility M lam i) =ᶠ[𝓝 lam₀] fun lam => expReward M i -
      (M.cost i - M.cost k) * (expTransfer M lam i / (expTransfer M lam i - expTransfer M lam k)) :=
    (uniqueBindingConstraint_eventually h).mono fun lam hl =>
      curvedUtility_eq_of_uniqueBindingConstraint hr hl
  have hd := (((hasDerivAt_expTransfer M lam₀ i).div ((hasDerivAt_expTransfer M lam₀ i).sub
    (hasDerivAt_expTransfer M lam₀ k)) hD).const_mul (M.cost i - M.cost k)).const_sub
      (expReward M i)
  refine (hd.congr_of_eventuallyEq hloc).congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp
  ring

end PropElasticity

/-- **main.tex Prop 24 (first-order test for curvature).** If at `λ₀` action `i` is implemented
with a unique binding constraint, against `k` with `c_k < c_i` and `R_k > 0`, then `U_i` is
differentiable at `λ₀` and
`U_i'(λ₀) = (c_i − c_k) ρ_{ki}(λ₀)/(1 − ρ_{ki}(λ₀))² · (η_i(λ₀) − η_k(λ₀))`. -/
def prop_elasticity : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (i k : A) (lam₀ : ℝ), UniqueBindingConstraint M lam₀ i k → 0 < expReward M k →
      HasDerivAt (fun lam => curvedUtility M lam i)
        ((M.cost i - M.cost k) * (transferRatio M lam₀ k i / (1 - transferRatio M lam₀ k i) ^ 2) *
          (curvatureElasticity M lam₀ i - curvatureElasticity M lam₀ k)) lam₀

theorem prop_elasticity_verdict : prop_elasticity := by
  intro A O _ _ M hM i k lam₀ h hRk
  have hr := hM.1
  have hk : 0 < expTransfer M lam₀ k := expTransfer_pos M hr hRk lam₀
  have hi : 0 < expTransfer M lam₀ i := hk.trans h.1
  refine (PropElasticity.hasDerivAt_curvedUtility hr h).congr_deriv ?_
  simp only [transferRatio, curvatureElasticity, deriv_expTransfer]
  have hD : expTransfer M lam₀ i - expTransfer M lam₀ k ≠ 0 := sub_ne_zero.2 h.1.ne'
  have h1 : 1 - expTransfer M lam₀ k / expTransfer M lam₀ i ≠ 0 := by
    rw [one_sub_div hi.ne']; exact div_ne_zero hD hi.ne'
  field_simp

/-- **main.tex Prop 24, at a linear contract.** Under the same hypotheses at `λ₀ = 0`,
`U_i'(0) = (c_i − c_k)(μ_{i,2} R_k − μ_{k,2} R_i)/(2 (R_i − R_k)²)`. -/
def prop_elasticity_zero : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, UniqueBindingConstraint M 0 i k → 0 < expReward M k →
      HasDerivAt (fun lam => curvedUtility M lam i)
        ((M.cost i - M.cost k) * (moment M 2 i * expReward M k - moment M 2 k * expReward M i) /
          (2 * (expReward M i - expReward M k) ^ 2)) 0

theorem prop_elasticity_zero_verdict : prop_elasticity_zero := by
  intro A O _ _ M hM i k h hRk
  refine (PropElasticity.hasDerivAt_curvedUtility hM.1 h).congr_deriv ?_
  have hD := h.1
  rw [expTransfer_zero, expTransfer_zero] at hD ⊢
  rw [transferDeriv_zero_lam, transferDeriv_zero_lam]
  have hD' : expReward M i - expReward M k ≠ 0 := sub_ne_zero.2 hD.ne'
  push_cast
  field_simp
  ring

end CurvedContracts
