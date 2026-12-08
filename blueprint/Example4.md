# Blueprint: DRT Example 4 (spanning condition gives MLRP)

Lean target: `example4` in `LinearContractTheory/Results/Example4.lean`.
Paper: DRT App. B.1, Example 4.

## Statement

```lean
theorem example4 (M : Model A O) (F₀ F₁ : StdSimplex ℝ O)
    (hF : LikelihoodRatioMonotone F₁.weights F₀.weights) (θ : A → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1)
    (hlaw : ∀ a o, (M.law a).weights o = (1 - θ a) * F₀.weights o + θ a * F₁.weights o)
    (hc : ∀ a a', M.cost a < M.cost a' → θ a < θ a') : MLRP M
```

## Paper proof (DRT)

Stated without proof. DRT cite [22] and give only the economic story: two basic actions with MLR,
which the agent can interpolate.

## Proposed Lean route

Write `u = F₀.weights`, `v = F₁.weights`, `s = θ a`, `r = θ a'`.

1. Intro `a a' hcost j j' hjj'`. The goal is
   `(M.law a').weights j * (M.law a).weights j' ≤ (M.law a').weights j' * (M.law a).weights j`.
   Rewrite every weight with `hlaw`.
2. The key identity, by `ring`:
   ```
   ((1-r) u j + r v j) ((1-s) u j' + s v j') − ((1-r) u j' + r v j') ((1-s) u j + s v j)
     = (s − r) * (u j * v j' − u j' * v j)
   ```
   The `u u` and `v v` terms cancel, and the two cross terms combine with coefficient
   `(1-r) s − r (1-s) = s − r`.
3. `s − r < 0` comes from `hc a a' hcost`. `u j * v j' − u j' * v j ≥ 0` is `hF j j' hjj'`,
   rearranged. Conclude with `mul_nonpos_of_nonpos_of_nonneg`, then `sub_nonpos`, or let
   `nlinarith [hF j j' hjj', hc a a' hcost]` close the goal from the identity.

## Depends on

- Results: none.
- Definition.lean: `MLRP`, `LikelihoodRatioMonotone`.
- atlas: none.
- Mathlib: `mul_nonpos_of_nonpos_of_nonneg`, `ring`, `nlinarith`.

## Missing preliminaries

None.

## Notes and risks

- `hθ` is not used: the identity holds for every real `θ`. The hypothesis is harmless because
  `hlaw` and the simplex constraints already make it consistent.
- No zero-probability edge cases arise: the cross-multiplied form of `LikelihoodRatioMonotone`
  lets the identity cover every `j < j'`.
- Difficulty: easy.
