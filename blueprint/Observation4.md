# Blueprint: DRT Observation 4 (payments under two-point distributions)

Lean target: `observation4` in `LinearContractTheory/Results/Observation4.lean`.
Paper: DRT §4.1, Observation 4 (used in Claims 3 and 4 of the proof of Lemma 3).

## Statement

```lean
theorem observation4 (x t : O → ℝ) (F : StdSimplex ℝ O) {o₁ o₂ : O} (hx : x o₁ ≠ x o₂)
    (hF : ∀ o, o ≠ o₁ → o ≠ o₂ → F.weights o = 0) :
    expectedUtility t F =
      t o₁ + (t o₂ - t o₁) / (x o₂ - x o₁) * (expectedUtility x F - x o₁)
```

## Paper proof (DRT)

Stated without proof ("simple observation"). With `p = F(o₁)`, `q = F(o₂)`, `p + q = 1`, the
mean is `R = p x₁ + q x₂`, so `q = (R − x₁)/(x₂ − x₁)` and the expected payment is
`p t₁ + q t₂ = t₁ + q (t₂ − t₁) = l(R)`.

## Proposed Lean route

1. `o₁ ≠ o₂`, from `hx` (`fun h => hx (h ▸ rfl)`).
2. Two-term expansion. For any `u : O → ℝ`,
   `expectedUtility u F = F.weights o₁ * u o₁ + F.weights o₂ * u o₂`:
   unfold `expectedUtility` (a `∑ x, p.weights x * u x`) and apply
   `Finset.sum_eq_add o₁ o₂ hne (fun c _ hc => by rw [hF c hc.1 hc.2, zero_mul]) ...`
   (the last two side goals are vacuous, `Finset.mem_univ`).
3. Total mass. Apply the same expansion to `StdSimplex.total_of_fintype F`
   (`∑ i, F.weights i = 1`), i.e. `Finset.sum_eq_add` on `fun o => F.weights o`, to get
   `F.weights o₁ + F.weights o₂ = 1`.
4. Rewrite both `expectedUtility t F` and `expectedUtility x F` by step 2, substitute
   `F.weights o₁ = 1 − F.weights o₂`, then `have : x o₂ - x o₁ ≠ 0 := sub_ne_zero.mpr hx.symm`,
   `field_simp` and `ring`.

The statement does not need `F.weights` to be positive on `o₁, o₂`, nor any order between
`x o₁` and `x o₂`.

## Depends on
- Results: none.
- Definition.lean preliminaries: none.
- atlas: `expectedUtility` (definition only).  ·  Mathlib: `Finset.sum_eq_add`,
  `StdSimplex.total_of_fintype`, `sub_ne_zero`, `field_simp`, `ring`.

## Missing preliminaries

None for this statement. Step 2 is worth stating once as a helper, since Lemma 3 uses it as well
(see `blueprint/Lemma3.md`):

```lean
theorem expectedUtility_eq_add_of_support {u : O → ℝ} {F : StdSimplex ℝ O} {o₁ o₂ : O}
    (hne : o₁ ≠ o₂) (hF : ∀ o, o ≠ o₁ → o ≠ o₂ → F.weights o = 0) :
    expectedUtility u F = F.weights o₁ * u o₁ + F.weights o₂ * u o₂
```

## Notes and risks

- `field_simp` must see `x o₂ - x o₁ ≠ 0` in context; otherwise state the goal after multiplying
  out and finish with `linear_combination`.
- Difficulty: easy.
