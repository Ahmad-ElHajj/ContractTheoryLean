# Blueprint: DRT Theorem 1 (robust optimality of linear contracts)

Lean targets: `optimalLinear_exists`, `theorem1` in `LinearContractTheory/Results/Theorem1.lean`.
Paper: DRT §4 (statement and the remark after it), §4.2 (proof of Theorem 1), Corollary 4 (§3).

## Statement

```lean
theorem optimalLinear_exists (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) :
    ∃ α, S.IsOptimalLinear α

theorem theorem1 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α : ℝ} (hα : S.IsOptimalLinear α)
    (t : O → ℝ) (ht : Model.LimitedLiability t) :
    S.worstCase t ≤ S.worstCase (S.linearContract α)
```

## Paper proof (DRT)

- **Well-definedness.** By Corollary 4, a linear contract has the same payoff under all compatible
  distributions. So "optimal linear contract" means optimal for any one compatible `F`.
- **Theorem 1.** By Lemma 3, each `t` has some compatible `F` and some affine contract that does
  at least as well as `t` under `F`. An affine contract's payoff is the same for all compatible
  `F`. By Corollary 5 some linear contract has even higher worst-case payoff, and the optimal
  linear contract beats that one.

## Proposed Lean route

**Linear invariance (used twice).** For compatible `F, G` and `β ∈ [0, 1]`,
`corollary4 (S.toModel F) (S.toModel G) (isSetting_toModel hS hF) (isSetting_toModel hS hG)
(Equiv.refl A) hR (fun _ => rfl) hβ` (Results/Corollary4) gives
`payoff (S.toModel F) (S.linearContract β) = payoff (S.toModel G) (S.linearContract β)`.
- Both reward terms equal `S.expReward a` by `expReward_toModel`.
- `linearWage_toModel` is `rfl`.

For `β > 1`, Corollary 4 does not apply, but `payoff (S.toModel F) (S.linearContract β) ≤ 0`:
the contract has limited liability, so it implements some `b`, and `profit_linearWage` gives
`(1 − β) R_b ≤ 0`. Call this `payoff_linear_nonpos_of_one_lt`. Likewise, for `β ∈ [0, 1]` the
payoff is `≥ 0` (`payoff_linear_nonneg`).

**`optimalLinear_exists`.**
1. Take a compatible `F₀` from `hS` and let `M₀ := S.toModel F₀`, which `IsSetting` by
   `isSetting_toModel`.
2. `linearShare_le_one_wlog M₀ _` (Results/LinearShareWlog) gives `α ∈ [0, 1]` with
   `payoff M₀ (linearWage M₀ α) = ALG M₀`. By `isLUB_ALG.1`, `ALG M₀` bounds
   `payoff M₀ (linearWage M₀ β)` for every `β ≥ 0`.
3. Given compatible `F` and `β ≥ 0`:
   - if `β ≤ 1`, move both sides to `F₀` by linear invariance (`α, β ∈ [0, 1]`) and use step 2;
   - if `β > 1`, `payoff_F (lin β) ≤ 0 ≤ payoff_F (lin α)`.

**`theorem1`.**
1. `lemma3 S hS t ht` (Results/Lemma3) gives a compatible `F`, `α₀, α₁ ≥ 0` and
   `payoff_F t ≤ payoff_F (affine α₀ α₁)`.
2. `observation5 (S.toModel F) (isSetting_toModel hS hF) h₀ h₁` (Results/Observation5) gives
   `≤ payoff_F (lin α₁)`.
3. `hα.2 F hF α₁ h₁` gives `≤ payoff_F (lin α)`. Call this value `v`.
4. `worstCase t ≤ payoff_F t` by `(isGLB_worstCase hS t).1 ⟨F, hF, rfl⟩`. So `worstCase t ≤ v`.
5. For every compatible `G`, `v ≤ payoff_G (lin α)`:
   - if `α ≤ 1`, by linear invariance (equality);
   - if `α > 1`, `v ≤ 0` by `payoff_linear_nonpos_of_one_lt`, and
     `0 ≤ payoff_G (lin 0) ≤ payoff_G (lin α)` by `payoff_linear_nonneg` and `hα.2 G hG 0 le_rfl`.
6. `(isGLB_worstCase hS (S.linearContract α)).2` gives `v ≤ worstCase (lin α)`. Combine with
   step 4.

This uses Observation 5 directly instead of Corollary 5. The Corollary 5 route also works, but it
additionally needs the affine contract's payoff to be invariant (`payoff_congr`, see Lemma3).

**Shortcut.** With `payoff_congr` (a preliminary needed by Lemma 3 anyway), linear invariance holds
for *all* `β` in one line, since payments are `β R_a`. That removes both `β > 1` case splits and
the dependency on Corollary 4.

## Depends on
- Results: `Lemma3` (`lemma3`), `Observation5` (`observation5`), `Corollary4` (`corollary4`),
  `LinearShareWlog` (`linearShare_le_one_wlog`).
- Definition.lean preliminaries: `AmbiguousSetting.isGLB_worstCase`, `linearWage_toModel`,
  `isLUB_ALG`, `exists_implements`, `payoff_eq`, `profit_linearWage`.
- atlas: `limitedLiability_linearWage`, `Model.payment_nonneg`.  ·  Mathlib: `IsGLB`, `IsLUB`,
  `Equiv.refl`.

## Missing preliminaries

- `AmbiguousSetting.expReward_toModel`, `AmbiguousSetting.isSetting_toModel` (see Corollary5 /
  Lemma3 blueprints).
- Linear-payoff sign facts, for `IsSetting M`:

```lean
theorem payoff_linearWage_nonneg (hM : IsSetting M) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    0 ≤ payoff M (linearWage M β)
theorem payoff_linearWage_nonpos (hM : IsSetting M) {β : ℝ} (h1 : 1 ≤ β) :
    payoff M (linearWage M β) ≤ 0
```

- Optional: `payoff_congr` (Lemma3 blueprint) for the shortcut.

## Notes and risks

- **`IsOptimalLinear` quantifies over every compatible `F`.** `theorem1` only uses it at Lemma 3's
  `F` and at each `G` (for `α > 1`).
- **`α > 1` is not excluded by `IsOptimalLinear`.** Such an `α` is optimal only if every
  payoff is `0`, which is why step 5 splits cases.
- **Corollary 4's hypothesis.** It requires `IsSetting` for both models; `isSetting_toModel`
  provides it.
- Difficulty: easy given Lemma 3 (assembly only).
