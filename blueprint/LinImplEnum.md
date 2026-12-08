# Blueprint: DRT §3 enumeration of I_N by increasing expected reward

Lean target: `exists_linImplEnum` in `LinearContractTheory/Results/LinImplEnum.lean`.
Paper: DRT §3 ("Index the actions in `I_N` in order of their expected outcomes").

## Statement

```lean
theorem exists_linImplEnum (hM : IsSetting M) : ∃ e, IsLinImplEnum M e
```

with `IsLinImplEnum M e := StrictMonoOn (fun i => expReward M (e i)) (Set.Iio (N M)) ∧
e '' Set.Iio (N M) = linImpl M` and `N M = (linImpl M).ncard`.

## Paper proof (DRT)

Definitional: sort `I_N` by `R` (distinct by A1).

## Proposed Lean route

`hM = ⟨-, ⟨hinj, -⟩, -, ⟨z, -⟩⟩`; `classical`.

1. `t : Finset A := univ.filter (· ∈ linImpl M)`; `(t : Set A) = linImpl M` (`ext; simp [t]`), so
   `t.card = N M` by `Set.ncard_coe_finset`.
2. `s : Finset ℝ := t.image (expReward M)`; `hcard : s.card = N M` by
   `Finset.card_image_of_injective _ hinj`.
3. `g := s.orderEmbOfFin hcard : Fin (N M) ↪o ℝ`. By `Finset.orderEmbOfFin_mem` and
   `Finset.mem_image`, `choose f hf` with `f i ∈ t` and `expReward M (f i) = g i`.
4. `e i := if h : i < N M then f ⟨i, h⟩ else z`.
5. Strict monotonicity on `Iio N`: `R (e i) = g ⟨i, _⟩` and `g.strictMono` with `Fin.mk_lt_mk`.
6. Image: `⊆` from `f i ∈ t`. `⊇`: for `a ∈ linImpl M`, `R a ∈ s = Set.range g`
   (`Finset.range_orderEmbOfFin`), so `R a = g i = R (f i)`, hence `f i = a` by `hinj`; then
   `a = e i` with `i < N M`.

## Depends on
- Results: none
- Definition.lean preliminaries: none
- atlas: none
- Mathlib: `Finset.orderEmbOfFin`, `Finset.orderEmbOfFin_mem`, `Finset.range_orderEmbOfFin`,
  `Finset.card_image_of_injective`, `Set.ncard_coe_finset`, `OrderEmbedding.strictMono`

## Missing preliminaries

None. (Optionally a general lemma `exists_strictMonoOn_enum` for a finite set on which a real
function is injective, if §5 needs enumerations of other sets, e.g. buckets.)

## Notes and risks

- Uses A1 (injectivity of `R`) and only the *existence* of some action from A3, to give `e`
  a value outside `Iio N`. A3-free variant: any `Nonempty A` suffices (A1/A2 do not give it, but
  the §5.3 setting does via A2's `∃!`).
- `N M` may be `0` in principle (not under A3); the construction does not care.
- Alternative: `LinearOrder.lift'` along `R` and `Finset.orderIsoOfFin`; the route above avoids a
  local order instance on `A`.
- Difficulty: easy–medium (bookkeeping with `Fin`/`ℕ` coercions).
