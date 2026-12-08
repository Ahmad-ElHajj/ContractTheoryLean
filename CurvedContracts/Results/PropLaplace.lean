/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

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
  sorry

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
  sorry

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
  sorry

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

theorem prop_laplace_c_verdict : prop_laplace_c := by
  sorry

end CurvedContracts
