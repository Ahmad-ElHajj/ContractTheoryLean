/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 4: the spanning condition gives MLRP (App. B.1)

Blueprint: `blueprint/Example4.md`.
The statement is identical to `example4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O] [LinearOrder O]

/-- **Example 4** (spanning condition). If every action is a mixture `(1 − θ_a) F₀ + θ_a F₁` of two
basic distributions with `F₁ / F₀` increasing, and costlier actions put more weight on `F₁`,
MLRP holds. -/
theorem example4 (M : Model A O) (F₀ F₁ : StdSimplex ℝ O)
    (hF : LikelihoodRatioMonotone F₁.weights F₀.weights) (θ : A → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1)
    (hlaw : ∀ a o, (M.law a).weights o = (1 - θ a) * F₀.weights o + θ a * F₁.weights o)
    (hc : ∀ a a', M.cost a < M.cost a' → θ a < θ a') : MLRP M := by
  -- `hθ` is not needed: the identity `key` below holds for every real `θ`.
  intro a a' hcost j j' hjj'
  have hs := hc a a' hcost
  have hm := hF j j' hjj'
  rw [hlaw a, hlaw a, hlaw a', hlaw a']
  have key : ((1 - θ a') * F₀.weights j + θ a' * F₁.weights j) *
        ((1 - θ a) * F₀.weights j' + θ a * F₁.weights j') -
      ((1 - θ a') * F₀.weights j' + θ a' * F₁.weights j') *
        ((1 - θ a) * F₀.weights j + θ a * F₁.weights j) =
      (θ a - θ a') * (F₀.weights j * F₁.weights j' - F₀.weights j' * F₁.weights j) := by
    ring
  have : (θ a - θ a') * (F₀.weights j * F₁.weights j' - F₀.weights j' * F₁.weights j) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

end

end LinearContractTheory
