# Blueprint: DRT Observation 3 (the indifference share) and its example

Lean target: `observation3`, `observation3_example` in
`LinearContractTheory/Results/Observation3.lean`.
Paper: DRT §3, Observation 3; proof and example in App. D.1.

## Statement

```lean
theorem observation3 {a a' : A} (hR : expReward M a < expReward M a')
    (hc : M.cost a < M.cost a') :
    indiffShare M a a' * expReward M a - M.cost a =
      indiffShare M a a' * expReward M a' - M.cost a'

theorem observation3_example (M : Model (Fin 3) (Fin 3)) (hM : IsObservation3Example M) :
    linImpl M = {0, 2} ∧ Implements M (linearWage M (indiffShare M 1 2)) 0
```

`IsObservation3Example M := M.reward = ![1, 3, 6] ∧ (∀ i, M.law i = StdSimplex.single i) ∧
M.cost = ![0, 1, 2]`.

## Paper proof (DRT)

Observation 3: by the definition of `α_{a,a'}`. Example: `x = (1,3,6)`, action `i` gives outcome
`i` surely, `c = (0,1,2)`; only `a₁, a₂` are linearly implementable, so `α_{a',a₂}` incentivizes
neither `a'` nor `a₂`.

## Proposed Lean route

**`observation3`.** `unfold indiffShare`; `have : R a' − R a ≠ 0 := (sub_pos.2 hR).ne'`;
`field_simp; ring`. Only `hR` (in fact only `R a ≠ R a'`) is used; `hc` is unused.

**`observation3_example`.** `obtain ⟨hx, hlaw, hc⟩ := hM`.
1. Rewards: `hR : ∀ i, expReward M i = ![1,3,6] i` by the proposed
   `expReward_eq_of_law_eq_single (hlaw i)` and `hx`.
2. Rewrite every implementation with the proposed `implements_linearWage_iff` (agent utilities
   `α R_b − c_b`, principal payoffs `(1 − α) R_b`), then `simp [hR, hc]` reduces each claim to
   arithmetic over `Fin 3` (`fin_cases`, `norm_num`, `linarith`). Utilities: `u₀ = α`,
   `u₁ = 3α − 1`, `u₂ = 6α − 2`.
3. `indiffShare M 1 2 = (2 − 1)/(6 − 3) = 1/3`: utilities `(1/3, 0, 0)`, so `0` is the unique
   best response, IR, and the tie-break clause is vacuous. Second conjunct done.
4. `linImpl M = {0, 2}`: `ext a; fin_cases a`.
   - `a = 0`: witness `α = 0` (utilities `(0, −1, −2)`).
   - `a = 2`: witness `α = 1` (utilities `(1, 2, 4)`).
   - `a = 1`: no `α`: best response needs `α ≤ 3α − 1` (vs `0`) and `6α − 2 ≤ 3α − 1` (vs `2`),
     i.e. `α ≥ 1/2` and `α ≤ 1/3`; `linarith`.

## Depends on
- Results: none (Lemma 2 is not needed; `IsSetting M` is not needed either)
- Definition.lean preliminaries: `agentUtility_linearWage`, `profit_linearWage`
- atlas: none
- Mathlib: `field_simp`, `Convexity.StdSimplex.weights_single`, `Finsupp.single_apply`,
  `Fin.sum_univ_three`, `fin_cases`

## Missing preliminaries

- `expReward_eq_of_law_eq_single {a : A} {o : O} (h : M.law a = StdSimplex.single o) :
  expReward M a = M.reward o` — unfold `expReward, Model.payment, expectedUtility`, rewrite `h`,
  `simp [StdSimplex.weights_single, Finsupp.single_apply]` (`Finset.sum_ite_eq`). Also useful for
  Examples 2 and 1-style settings.
- `implements_linearWage_iff` (see `Lemma2.md` for the signature).

## Notes and risks

- `observation3` is pure algebra; valid without A3 (Theorem 5).
- The example's settings satisfy `IsSetting` (A1: `R = (1,3,6)` and `c = (0,1,2)` co-monotone;
  A2: welfare `(1,2,4)`; A3: `c₀ = 0`), but the statement does not ask for it.
- Risk: `simp` with `![…]` and `Fin 3` literals occasionally needs `Matrix.cons_val_one`,
  `Matrix.head_cons`, `Matrix.cons_val_two`; budget for some fiddling.
- Difficulty: easy (first), easy–medium (example).
