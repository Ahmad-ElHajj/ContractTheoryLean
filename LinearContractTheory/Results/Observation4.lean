/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Observation 4: payments under two-point distributions (§4)

Blueprint: `blueprint/Observation4.md`.
The statement is identical to `observation4` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory.Observation4

/-- The expected utility under a law supported on `{o₁, o₂}` is a two-term sum. -/
theorem expectedUtility_eq_add_of_support {O : Type*} [Fintype O] (u : O → ℝ)
    {F : StdSimplex ℝ O} {o₁ o₂ : O} (hne : o₁ ≠ o₂)
    (hF : ∀ o, o ≠ o₁ → o ≠ o₂ → F.weights o = 0) :
    expectedUtility u F = F.weights o₁ * u o₁ + F.weights o₂ * u o₂ := by
  unfold expectedUtility
  exact Finset.sum_eq_add o₁ o₂ hne (fun c _ hc => by rw [hF c hc.1 hc.2, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)

/-- A law supported on `{o₁, o₂}` puts total mass `1` on them. -/
theorem weights_add_eq_one_of_support {O : Type*} [Fintype O] {F : StdSimplex ℝ O}
    {o₁ o₂ : O} (hne : o₁ ≠ o₂) (hF : ∀ o, o ≠ o₁ → o ≠ o₂ → F.weights o = 0) :
    F.weights o₁ + F.weights o₂ = 1 := by
  have h := expectedUtility_eq_add_of_support (fun _ => (1 : ℝ)) hne hF
  simp only [expectedUtility, mul_one, StdSimplex.total_of_fintype] at h
  exact h.symm

end LinearContractTheory.Observation4

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- **Observation 4.** If a distribution is supported on two outcomes `x ≠ x'` and has mean `R`,
the expected payment of `t` is `l(R)`, where `l` is the line through `(x, t(x))` and
`(x', t(x'))`. -/
theorem observation4 (x t : O → ℝ) (F : StdSimplex ℝ O) {o₁ o₂ : O} (hx : x o₁ ≠ x o₂)
    (hF : ∀ o, o ≠ o₁ → o ≠ o₂ → F.weights o = 0) :
    expectedUtility t F =
      t o₁ + (t o₂ - t o₁) / (x o₂ - x o₁) * (expectedUtility x F - x o₁) := by
  have hne : o₁ ≠ o₂ := fun h => hx (h ▸ rfl)
  have hd : x o₂ - x o₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 := Observation4.weights_add_eq_one_of_support hne hF
  rw [Observation4.expectedUtility_eq_add_of_support t hne hF,
    Observation4.expectedUtility_eq_add_of_support x hne hF]
  have hw : F.weights o₁ = 1 - F.weights o₂ := by linarith
  rw [hw]
  field_simp
  ring

end

end LinearContractTheory
