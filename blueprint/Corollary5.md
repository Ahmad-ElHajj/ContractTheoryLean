# Blueprint: DRT Corollary 5 (linear contracts beat affine ones in the worst case)

Lean target: `corollary5` in `LinearContractTheory/Results/Corollary5.lean`.
Paper: DRT §4.2, Corollary 5 (stated after Observation 5; no separate proof).

## Statement

```lean
theorem corollary5 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁) :
    ∃ α ≥ 0, S.worstCase (S.affineContract α₀ α₁) ≤ S.worstCase (S.linearContract α)
```

## Paper proof (DRT)

Immediate from Observation 5. For every compatible `F`, the linear contract `α₁` does at least as
well as the affine contract `(α₀, α₁)`. Taking the infimum over `F` preserves the inequality.

## Proposed Lean route

1. Take `α := α₁` (`h₁`).
2. Fix a compatible `G`. Then:
   - `isSetting_toModel hS hG : IsSetting (S.toModel G)` (preliminary, see Lemma3 blueprint);
   - `observation5 (S.toModel G) _ h₀ h₁` (Results/Observation5), rewritten with
     `affineWage_toModel`, `linearWage_toModel`, gives
     `payoff (S.toModel G) (S.affineContract α₀ α₁) ≤ payoff (S.toModel G) (S.linearContract α₁)`.
3. `(S.isGLB_worstCase hS (S.affineContract α₀ α₁)).1 ⟨G, hG, rfl⟩` gives
   `worstCase (affine) ≤ payoff_G (affine)`. Chain with step 2.
4. So `worstCase (affine)` is a lower bound of `{payoff (S.toModel G) (S.linearContract α₁) | …}`.
   Then `(S.isGLB_worstCase hS (S.linearContract α₁)).2` gives the claim (`rintro _ ⟨G, hG, rfl⟩`).

## Depends on
- Results: `Observation5` (`observation5`).
- Definition.lean preliminaries: `AmbiguousSetting.isGLB_worstCase`,
  `AmbiguousSetting.affineWage_toModel`, `AmbiguousSetting.linearWage_toModel`.
- atlas: none directly.  ·  Mathlib: `IsGLB`, `lowerBounds`.

## Missing preliminaries

Shared with Lemma 3 (see `blueprint/Lemma3.md`):

```lean
theorem AmbiguousSetting.expReward_toModel {F} (hF : S.Compatible F) :
    expReward (S.toModel F) = S.expReward
theorem AmbiguousSetting.isSetting_toModel (hS : S.IsAmbiguous) {F} (hF : S.Compatible F) :
    IsSetting (S.toModel F)
```

Proof of `expReward_toModel`: `funext a`. `expReward (S.toModel F) a` unfolds definitionally to
`expectedUtility S.reward (F a)`, which is `hF a`. `isSetting_toModel` is
`⟨hS.2.1, expReward_toModel hF ▸ hS.2.2.2.2.1⟩`, where `(S.toModel F).cost = S.cost` holds by `rfl`.

## Notes and risks

- No invariance across `F` is needed; the argument is pointwise in `F`.
- Difficulty: easy.
