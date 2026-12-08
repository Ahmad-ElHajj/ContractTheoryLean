# Blueprint: DRT Lemma 6 (at most n − 1 positive payments)

Lean target: `lemma6` in `LinearContractTheory/Results/Lemma6.lean`.
Paper: DRT Appendix A.3, Lemma 6 ("proof for completeness" via basic feasible solutions).

## Statement

```lean
theorem lemma6 (hM : IsSetting M) (a : A) (ha : M.WeaklyImplementable a) :
    ∃ t, M.IsMinPay 0 t a ∧ Set.ncard {o | 0 < t o} ≤ Fintype.card A - 1
```

## Paper proof (DRT)

LP (11) is feasible and bounded, so it has an optimal basic feasible solution, with `m` tight
linearly independent constraints. Only `n − 1` of them are IC rows, so at least `m − n + 1`
nonnegativity constraints are tight.

## What exists

- **Atlas.** `Model.exists_minPay_of_zero_cost` gives a minimizer. `Model.minPayMatrix`,
  `minPayMatrix_mulVec` (`= payment w j − payment w a`) and `minPay_feasible_iff` give the LP
  form.
  - `MathlibExt/Analysis/Convex/LinearProgramming*.lean` has only weak/strong duality and Farkas.
  - The private `hull_elim` in `LinearProgrammingDuality.lean` is a conic-Carathéodory support
    reduction, but it is private and about cone membership.
  - Nothing about vertices or basic feasible solutions.
- **Mathlib.**
  - `Mathlib/Analysis/Convex/Extreme.lean` defines extreme points but has no polyhedral "extreme
    point ⇔ active constraints have full rank" theory.
  - `Caratheodory.lean` is affine (convex hulls), and gives `finrank + 1`, not the
    `n − 1` needed here.
  - So use a **direct support-reduction argument** (Carathéodory-style), with linear algebra from
    Mathlib: `LinearMap.ker_ne_bot_of_finrank_lt` and `Submodule.exists_mem_ne_zero_of_ne_bot`.

## Proposed Lean route

Let `n := card A`, `supp w := univ.filter (fun o => 0 < w o)` (a `Finset O`), and
`R := {j : A // j ≠ a}`, with `card R = n − 1` by `Fintype.card_subtype_compl` and
`Fintype.card_subtype_eq`.

**Step 1. A minimizer exists.** `hz : M.cost z = 0` comes from `hM.2.2.2`.
`M.exists_minPay_of_zero_cost hz ha` (since `ha` is literally `∃ w, LL w ∧ BR w a`) gives `w₀`.

**Step 2. Reduction step** (preliminary `exists_minPay_supp_lt`). If `M.IsMinPay 0 w a` and
`n − 1 < (supp w).card`, there is `w'` with `M.IsMinPay 0 w' a` and
`(supp w').card < (supp w).card`.

1. *Kernel vector.* Let
   `f : (O → ℝ) →ₗ[ℝ] (R → ℝ) × ({o // o ∉ supp w} → ℝ)` be
   `(M.minPayMatrix a).mulVecLin.prod (LinearMap.funLeft ℝ ℝ Subtype.val)`.
   - The codomain has finrank `(n − 1) + (m − |S|) < m` (`Module.finrank_prod`,
     `Module.finrank_fintype_fun_eq_card`, `Fintype.card_subtype_compl`, `Fintype.card_coe`).
   - `LinearMap.ker_ne_bot_of_finrank_lt` and `Submodule.exists_mem_ne_zero_of_ne_bot` give
     `d ≠ 0` with two properties:
     - (i) `payment d j = payment d a` for all `j ≠ a` (`minPayMatrix_mulVec`,
       `Matrix.mulVecLin_apply`);
     - (ii) `d o = 0` for `o ∉ S`.
2. *Linearity.* `payment (w + s • d) j = payment w j + s * payment d j` (preliminary
   `payment_add_smul`). By (i), every IC difference `payment v j − payment v a` is the same for
   `v = w + s • d` as for `w`. So `BestResponse` is preserved (`bestResponse_iff`), and IR follows
   from `participates_of_zero_cost`.
3. *Step size.* Let `T := S.filter (d · ≠ 0)`, nonempty since `d ≠ 0` and (ii).
   - Pick `o* ∈ T` minimizing `w o / |d o|` (`Finset.exists_min_image`) and set
     `ε := w o* / |d o*| > 0`.
   - For `|s| ≤ ε`, `w + s • d ≥ 0`: off `T`, `d o = 0`; on `T`, `|s d o| ≤ ε |d o| ≤ w o`.
4. *Objective is flat.* `w ± ε • d` are feasible, so minimality of `w` gives
   `payment w a ≤ payment w a ± ε payment d a`. Hence `payment d a = 0`, and by (i) all
   `payment d j = 0`.
5. *New contract.* Let `w' := w − (w o* / d o*) • d`. Since `|w o* / d o*| = ε`, `w'` is
   feasible. It has `payment w' a = payment w a`, so `IsMinPay`, and `w' o* = 0`.
   - `supp w' ⊆ supp w \ {o*}`: off `S`, `w o = 0` (LL and not positive) and `d o = 0`.
   - `Finset.card_lt_card` finishes.

**Step 3. Minimal support.** Let `P k := ∃ w, M.IsMinPay 0 w a ∧ (supp w).card = k`. Step 1 gives
`∃ k, P k`. Take `k := Nat.find`.
- If `k > n − 1`, step 2 produces a smaller witness, contradicting `Nat.find_min'`.
- So the `Nat.find_spec` witness has `(supp w).card ≤ n − 1`.

Convert with `Set.ncard_coe_finset` and `Finset.coe_filter` (`{o | 0 < t o} = ↑(supp t)`).

**Optional generic form.** Example 1 and `OptimalContract.optimalContract_exists_sparse` may
reuse the reduction for a general LP `min c ⬝ᵥ w` subject to `w ≥ 0` and `L *ᵥ w ≤ b`, with rows
`R`. The proof is the same; replace `payment · a` by `c ⬝ᵥ ·`:

```lean
theorem exists_sparse_minimizer {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (L : Matrix R C ℝ) (b : R → ℝ) (c : C → ℝ) {w : C → ℝ} (hw : 0 ≤ w)
    (hLw : ∀ r, (L *ᵥ w) r ≤ b r)
    (hmin : ∀ v, 0 ≤ v → (∀ r, (L *ᵥ v) r ≤ b r) → c ⬝ᵥ w ≤ c ⬝ᵥ v) :
    ∃ w', 0 ≤ w' ∧ (∀ r, (L *ᵥ w') r ≤ b r) ∧ c ⬝ᵥ w' = c ⬝ᵥ w ∧
      (univ.filter (fun k => w' k ≠ 0)).card ≤ Fintype.card R
```

Lemma 6 is then this with `L := M.minPayMatrix a`, `b := M.minPayBound a`, `c := (M.law a).weights`,
via `minPay_feasible_iff`. Here `c ⬝ᵥ w = payment w a`, by unfolding `dotProduct`,
`Model.payment` and `expectedUtility`.

## Depends on
- Results: none.
- Definition.lean preliminaries: `IsSetting` (A3 component).
- atlas: `Model.exists_minPay_of_zero_cost`, `Model.IsMinPay`, `Model.minPayMatrix`,
  `Model.minPayMatrix_mulVec`, `Model.minPayBound`, `Model.minPay_feasible_iff`,
  `Model.bestResponse_iff`, `Model.participates_of_zero_cost`.
- Mathlib: `LinearMap.ker_ne_bot_of_finrank_lt`, `Submodule.exists_mem_ne_zero_of_ne_bot`,
  `Matrix.mulVecLin`, `Matrix.mulVecLin_apply`, `LinearMap.funLeft`, `LinearMap.funLeft_apply`,
  `LinearMap.prod_apply`, `LinearMap.mem_ker`, `Module.finrank_prod`,
  `Module.finrank_fintype_fun_eq_card`, `Fintype.card_subtype_compl`, `Fintype.card_subtype_eq`,
  `Fintype.card_coe`, `Finset.exists_min_image`, `Finset.card_lt_card`, `Nat.find`,
  `Nat.find_min'`, `Nat.find_spec`, `Set.ncard_coe_finset`, `Finset.coe_filter`.

## Missing preliminaries

```lean
/-- Expected payment is linear in the contract. -/
theorem payment_add_smul (M : Model A O) (w d : O → ℝ) (s : ℝ) (j : A) :
    M.payment (w + s • d) j = M.payment w j + s * M.payment d j
/-- One support-reduction step for min-pay contracts (or the generic `exists_sparse_minimizer`). -/
theorem exists_minPay_supp_lt [DecidableEq A] {z : A} (hz : M.cost z = 0) {a : A} {w : O → ℝ}
    (hw : M.IsMinPay 0 w a)
    (hcard : Fintype.card A - 1 < (Finset.univ.filter (fun o => 0 < w o)).card) :
    ∃ w', M.IsMinPay 0 w' a ∧
      (Finset.univ.filter (fun o => 0 < w' o)).card < (Finset.univ.filter (fun o => 0 < w o)).card
```

## Notes and risks

- **`n = 1`.** `R` is empty, and the bound `0` forces `t = 0`; the argument covers it, since the
  codomain then has rank `m − |S| < m` whenever `S ≠ ∅`.
- **Nat subtraction.** `card A ≥ 1` (A3 gives an action), so `card A − 1 < k ↔ card A ≤ k`.
- **The hard part** is step 2.1, getting the right linear map and its finrank. The arithmetic in
  steps 3–5 (`|·|`, division, signs) is fiddly but elementary.
  - Avoid `|·|` by splitting on the sign of `d o*`, i.e. pick `o*` minimizing `w o / |d o|`
    over `T`, and set `w' := w − (w o*/d o*) • d` directly.
  - Nonnegativity of `w'` then needs: for `o ∈ T`, `(w o*/d o*) d o ≤ w o`. This follows from
    `w o*/|d o*| ≤ w o/|d o|`.
- IR is never an issue under A3 (`participates_of_zero_cost`).
- Difficulty: medium–hard (about 150 lines). It is the main new infrastructure in this group.
