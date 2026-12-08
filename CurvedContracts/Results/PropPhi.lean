/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Prop 2: properties of `φ_λ` (§2)

Source: main.tex §2, Proposition 2 (`prop:phi`), (a)–(h), and the consequences of (b) for contracts.
Blueprint: `blueprint/curved/PropPhi.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_phi_a`: not flagged (main.tex's claim).
* `prop_phi_b`: not flagged (main.tex's claim).
* `prop_phi_b_contract`: not flagged (main.tex's claim).
* `prop_phi_c`: not flagged (main.tex's claim).
* `prop_phi_d`: not flagged (main.tex's claim).
* `prop_phi_e`: not flagged (main.tex's claim).
* `prop_phi_f`: not flagged (main.tex's claim).
* `prop_phi_g`: not flagged (main.tex's claim).
* `prop_phi_h`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 2(a) (integral form).** For `y ≥ 0`, `φ_λ(y) = ∫_0^y e^{λs} ds`. -/
def prop_phi_a : Prop :=
  ∀ lam y : ℝ, 0 ≤ y → curvedTransform lam y = ∫ s in (0 : ℝ)..y, Real.exp (lam * s)

theorem prop_phi_a_verdict : prop_phi_a := by
  sorry

/-- **main.tex Prop 2(b) (normalisation and monotonicity).** `φ_λ(0) = 0`, `φ_λ'(0) = 1`, and
`φ_λ'(y) = e^{λy} > 0` for `y ≥ 0`. -/
def prop_phi_b : Prop :=
  ∀ lam : ℝ, curvedTransform lam 0 = 0 ∧ HasDerivAt (curvedTransform lam) 1 0 ∧
    ∀ y : ℝ, 0 ≤ y →
      HasDerivAt (curvedTransform lam) (Real.exp (lam * y)) y ∧ 0 < Real.exp (lam * y)

theorem prop_phi_b_verdict : prop_phi_b := by
  sorry

/-- **main.tex Prop 2(b), consequences.** "Hence every curved contract is non-negative (limited
liability holds automatically), pays `0` at reward `0`, and is a strictly monotone contract when
`α > 0`." -/
def prop_phi_b_contract : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ α lam : ℝ, 0 ≤ α →
      Model.LimitedLiability (curvedWage M α lam) ∧
      (∀ j, M.reward j = 0 → curvedWage M α lam j = 0) ∧
      (0 < α → ∀ j j', M.reward j < M.reward j' → curvedWage M α lam j < curvedWage M α lam j')

theorem prop_phi_b_contract_verdict : prop_phi_b_contract := by
  sorry

/-- **main.tex Prop 2(c) (curvature).** For `y ≥ 0`, `φ_λ''(y) = λ e^{λy}`; `φ_λ` is convex (on
`[0, ∞)`) iff `λ ≥ 0` and concave iff `λ ≤ 0`; `φ_λ''/φ_λ' ≡ λ`; and the functions `α φ_λ` are
exactly the solutions of `t'' = λ t'`, `t(0) = 0`.

The ODE is read on `ℝ` (twice differentiable `t : ℝ → ℝ`) and `α` ranges over `ℝ`: with `α ≥ 0`
only, `−φ_λ` would be a solution outside the family and the claim would fail trivially. -/
def prop_phi_c : Prop :=
  ∀ lam : ℝ,
    (∀ y : ℝ, 0 ≤ y → HasDerivAt (deriv (curvedTransform lam)) (lam * Real.exp (lam * y)) y) ∧
    (ConvexOn ℝ (Set.Ici 0) (curvedTransform lam) ↔ 0 ≤ lam) ∧
    (ConcaveOn ℝ (Set.Ici 0) (curvedTransform lam) ↔ lam ≤ 0) ∧
    (∀ y : ℝ, 0 ≤ y →
      deriv (deriv (curvedTransform lam)) y / deriv (curvedTransform lam) y = lam) ∧
    ∀ t : ℝ → ℝ,
      (Differentiable ℝ t ∧ Differentiable ℝ (deriv t) ∧
          (∀ y, deriv (deriv t) y = lam * deriv t y) ∧ t 0 = 0) ↔
        ∃ α : ℝ, t = fun y => α * curvedTransform lam y

theorem prop_phi_c_verdict : prop_phi_c := by
  sorry

/-- **main.tex Prop 2(d) (monotone and convex in `λ`).** For `y > 0`,
`∂^k_λ φ_λ(y) = ∫_0^y s^k e^{λs} ds > 0` for every `k ≥ 0`; so `λ ↦ φ_λ(y)` is strictly
increasing and convex, with `φ_λ(y) → 0` as `λ → −∞` and `→ ∞` as `λ → +∞`. -/
def prop_phi_d : Prop :=
  ∀ y : ℝ, 0 < y →
    (∀ (k : ℕ) (lam : ℝ),
      iteratedDeriv k (fun l => curvedTransform l y) lam =
          ∫ s in (0 : ℝ)..y, s ^ k * Real.exp (lam * s) ∧
        0 < iteratedDeriv k (fun l => curvedTransform l y) lam) ∧
    StrictMono (fun l => curvedTransform l y) ∧
    ConvexOn ℝ Set.univ (fun l => curvedTransform l y) ∧
    Tendsto (fun l => curvedTransform l y) atBot (𝓝 0) ∧
    Tendsto (fun l => curvedTransform l y) atTop atTop

theorem prop_phi_d_verdict : prop_phi_d := by
  sorry

/-- **main.tex Prop 2(e) (cap).** For `λ < 0` and `y ≥ 0`, `φ_λ(y) < 1/|λ|`: a concave curved
contract never pays more than `α/|λ|`. -/
def prop_phi_e : Prop :=
  ∀ lam y : ℝ, lam < 0 → 0 ≤ y →
    curvedTransform lam y < 1 / |lam| ∧ ∀ α : ℝ, 0 ≤ α → α * curvedTransform lam y ≤ α / |lam|

theorem prop_phi_e_verdict : prop_phi_e := by
  sorry

/-- **main.tex Prop 2(f) (translation).** `φ_λ(y + s) = φ_λ(s) + e^{λs} φ_λ(y)` (for `y ≥ 0`;
main.tex puts no condition on `s`). -/
def prop_phi_f : Prop :=
  ∀ lam y s : ℝ, 0 ≤ y →
    curvedTransform lam (y + s) = curvedTransform lam s + Real.exp (lam * s) * curvedTransform lam y

theorem prop_phi_f_verdict : prop_phi_f := by
  sorry

/-- **main.tex Prop 2(g) (scaling).** `φ_λ(k y) = k φ_{kλ}(y)` for `k > 0` (and `y ≥ 0`). -/
def prop_phi_g : Prop :=
  ∀ lam y k : ℝ, 0 ≤ y → 0 < k → curvedTransform lam (k * y) = k * curvedTransform (k * lam) y

theorem prop_phi_g_verdict : prop_phi_g := by
  sorry

/-- **main.tex Prop 2(h) (total positivity).** For `0 < y < y'`, the ratio `φ_λ(y)/φ_λ(y')` is
strictly decreasing in `λ`, with limit `1` as `λ → −∞`, value `y/y'` at `λ = 0`, and limit `0` as
`λ → +∞`. -/
def prop_phi_h : Prop :=
  ∀ y y' : ℝ, 0 < y → y < y' →
    StrictAnti (fun l => curvedTransform l y / curvedTransform l y') ∧
    Tendsto (fun l => curvedTransform l y / curvedTransform l y') atBot (𝓝 1) ∧
    curvedTransform 0 y / curvedTransform 0 y' = y / y' ∧
    Tendsto (fun l => curvedTransform l y / curvedTransform l y') atTop (𝓝 0)

theorem prop_phi_h_verdict : prop_phi_h := by
  sorry

end CurvedContracts
