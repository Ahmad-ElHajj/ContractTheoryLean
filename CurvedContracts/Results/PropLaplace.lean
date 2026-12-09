/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Reduction

/-!
# main.tex Prop 7: the survival-function representation of `Φ_a` (§3)

Source: main.tex §3, Proposition 7 and (a)–(c).
Blueprint: `blueprint/curved/PropLaplace.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_laplace`: not flagged (main.tex's claim).
* `prop_laplace_a`: not flagged (main.tex's claim).
* `prop_laplace_b`: not flagged (main.tex's claim).
* `prop_laplace_c`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 7 (survival-function representation).** For every action `a` and `λ`,
`Φ_a(λ) = ∫_0^∞ e^{λs} S_a(s) ds = ∑_{k ≥ 1} μ_{a,k} λ^{k−1}/k!`. -/
def prop_laplace : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ (a : A) (lam : ℝ),
    expTransfer M lam a = ∫ s in Set.Ioi (0 : ℝ), Real.exp (lam * s) * survival M a s ∧
      HasSum (fun k : ℕ => moment M (k + 1) a / (k + 1).factorial * lam ^ k)
        (expTransfer M lam a)

theorem prop_laplace_verdict : prop_laplace := by
  intro A O _ _ M hM a lam
  exact ⟨expTransfer_eq_setIntegral_survival M hM.1 lam a, hasSum_expTransfer M lam a⟩

/-- **main.tex Prop 7(a).** Assuming `R_a > 0`:
`Φ_a^{(k)}(λ) = ∫_0^∞ s^k e^{λs} S_a(s) ds > 0` for all `k ≥ 0`, so `Φ_a` is positive, strictly
increasing and convex in `λ` (absolutely monotone). -/
def prop_laplace_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      (∀ (k : ℕ) (lam : ℝ),
        iteratedDeriv k (fun l => expTransfer M l a) lam =
            ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (lam * s) * survival M a s ∧
          0 < iteratedDeriv k (fun l => expTransfer M l a) lam) ∧
      (∀ lam, 0 < expTransfer M lam a) ∧ StrictMono (fun l => expTransfer M l a) ∧
      ConvexOn ℝ Set.univ (fun l => expTransfer M l a)

theorem prop_laplace_a_verdict : prop_laplace_a := by
  intro A O _ _ M hM a hR
  refine ⟨fun k lam => ?_, expTransfer_pos M hM.1 hR, strictMono_expTransfer M hM.1 hR,
    convexOn_expTransfer M hM.1 a⟩
  rw [iteratedDeriv_expTransfer M k a]
  exact ⟨transferDeriv_eq_setIntegral_survival M hM.1 k lam a, transferDeriv_pos M hM.1 hR k lam⟩

/-- **main.tex Prop 7(b).** Assuming `R_a > 0`: `Φ_a` is log-convex in `λ`; the curvature
elasticity is `η_a(λ) = ∫ s e^{λs} S_a / ∫ e^{λs} S_a`, with `η_a(0) = μ_{a,2}/(2 R_a)`, and it is
non-decreasing in `λ`. -/
def prop_laplace_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      ConvexOn ℝ Set.univ (fun l => Real.log (expTransfer M l a)) ∧
      (∀ lam, curvatureElasticity M lam a =
        (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (lam * s) * survival M a s) /
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (lam * s) * survival M a s) ∧
      curvatureElasticity M 0 a = moment M 2 a / (2 * expReward M a) ∧
      Monotone (fun l => curvatureElasticity M l a)

theorem prop_laplace_b_verdict : prop_laplace_b := by
  intro A O _ _ M hM a hR
  refine ⟨convexOn_log_expTransfer M hM.1 hR, fun lam => ?_, ?_,
    monotone_curvatureElasticity M hM.1 hR⟩
  · rw [curvatureElasticity, (hasDerivAt_expTransfer M lam a).deriv,
      transferDeriv_eq_setIntegral_survival M hM.1 1 lam a,
      ← expTransfer_eq_setIntegral_survival M hM.1 lam a]
    simp only [pow_one]
  · rw [curvatureElasticity, (hasDerivAt_expTransfer_zero M a).deriv, expTransfer_zero, div_div]

/-- **main.tex Prop 7(c) (Jensen).** Assuming `R_a > 0`: `Φ_a(λ) ≥ φ_λ(R_a) ≥ R_a` for `λ ≥ 0`,
and `Φ_a(λ) ≤ φ_λ(R_a) ≤ R_a` for `λ ≤ 0`. -/
def prop_laplace_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < expReward M a →
      (∀ lam : ℝ, 0 ≤ lam →
        curvedTransform lam (expReward M a) ≤ expTransfer M lam a ∧
          expReward M a ≤ curvedTransform lam (expReward M a)) ∧
      ∀ lam : ℝ, lam ≤ 0 →
        expTransfer M lam a ≤ curvedTransform lam (expReward M a) ∧
          curvedTransform lam (expReward M a) ≤ expReward M a

namespace PropLaplace

variable {A O : Type*} [Fintype O] (M : Model A O)

/-- `R_a = ∑_j w_j • x_j`. -/
theorem expReward_eq_sum_smul (a : A) :
    expReward M a = ∑ j, (M.law a).weights j • M.reward j := by
  simp [expReward, Model.payment, expectedUtility, smul_eq_mul]

/-- `Φ_a(λ) = ∑_j w_j • φ_λ(x_j)`. -/
theorem expTransfer_eq_sum_smul (lam : ℝ) (a : A) :
    expTransfer M lam a = ∑ j, (M.law a).weights j • curvedTransform lam (M.reward j) := by
  simp [expTransfer, Model.payment, expectedUtility, smul_eq_mul]

end PropLaplace

theorem prop_laplace_c_verdict : prop_laplace_c := by
  intro A O _ _ M hM a hR
  have hw0 : ∀ j ∈ Finset.univ, 0 ≤ (M.law a).weights j := fun j _ => (M.law a).nonneg j
  have hw1 : ∑ j ∈ Finset.univ, (M.law a).weights j = 1 := (M.law a).total_of_fintype
  have hmem : ∀ j ∈ Finset.univ, M.reward j ∈ (Set.univ : Set ℝ) := fun _ _ => Set.mem_univ _
  refine ⟨fun lam hl => ⟨?_, le_curvedTransform hl hR.le⟩,
    fun lam hl => ⟨?_, curvedTransform_le hl hR.le⟩⟩
  · rw [PropLaplace.expReward_eq_sum_smul, PropLaplace.expTransfer_eq_sum_smul]
    exact (convexOn_curvedTransform hl).map_sum_le hw0 hw1 hmem
  · rw [PropLaplace.expReward_eq_sum_smul, PropLaplace.expTransfer_eq_sum_smul]
    exact (concaveOn_curvedTransform hl).le_map_sum hw0 hw1 hmem

end CurvedContracts
