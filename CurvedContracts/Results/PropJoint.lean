/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Prop 15: joint structure in `(α, λ)` (§4)

Source: main.tex §4, Proposition 15 (a)–(c).
Blueprint: `blueprint/curved/PropJoint.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_joint_a`: not flagged (main.tex's claim).
* `prop_joint_b`: not flagged (main.tex's claim).
* `prop_joint_c`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 15(a) (joint structure).** `V(α, λ) = max_a (α Φ_a(λ) − c_a)` is
non-decreasing and convex in `α ≥ 0`, non-decreasing and convex in `λ` (for each `α ≥ 0`), and
jointly convex in `(log α, λ)`. -/
def prop_joint_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    (∀ lam : ℝ, MonotoneOn (fun α => agentValue M α lam) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun α => agentValue M α lam)) ∧
    (∀ α : ℝ, 0 ≤ α → Monotone (fun lam => agentValue M α lam) ∧
      ConvexOn ℝ Set.univ (fun lam => agentValue M α lam)) ∧
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => agentValue M (Real.exp p.1) p.2)

theorem prop_joint_a_verdict : prop_joint_a := by
  sorry

/-- **main.tex Prop 15(b) (envelope theorem).** Wherever the best response `i*` is unique,
`∂_λ V = α Φ'_{i*}(λ)` and `∂_α V = Φ_{i*}(λ)`. -/
def prop_joint_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (i : A), 0 ≤ α → M.StrictlyImplements (curvedWage M α lam) i →
      HasDerivAt (fun l => agentValue M α l) (α * deriv (fun l => expTransfer M l i) lam) lam ∧
        HasDerivAt (fun β => agentValue M β lam) (expTransfer M lam i) α

theorem prop_joint_b_verdict : prop_joint_b := by
  sorry

/-- **main.tex Prop 15(c).** The agent is indifferent between `i` and `k` along
`α_{ik}(λ) = (c_i − c_k)/(Φ_i(λ) − Φ_k(λ))` (where `Φ_i(λ) ≠ Φ_k(λ)`). If `i` first-order
dominates `k` and `c_i > c_k`, this curve is decreasing and log-concave in `λ`. "Decreasing" is
read as strictly decreasing (fix pass 2, reading convention).

The second part assumes that the reward laws of `i` and `k` differ: otherwise `Φ_i ≡ Φ_k` and the
curve is undefined (Lean's junk `x/0 = 0` would make it trivially true). -/
def prop_joint_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i k : A,
    (∀ lam : ℝ, expTransfer M lam i ≠ expTransfer M lam k →
      indiffShareCurved M lam k i * expTransfer M lam i - M.cost i =
        indiffShareCurved M lam k i * expTransfer M lam k - M.cost k) ∧
    (RewardDominates M i k → RewardLawsDiffer M i k → M.cost k < M.cost i →
      StrictAnti (fun lam => indiffShareCurved M lam k i) ∧
        ConcaveOn ℝ Set.univ (fun lam => Real.log (indiffShareCurved M lam k i)))

theorem prop_joint_c_verdict : prop_joint_c := by
  sorry

end CurvedContracts
