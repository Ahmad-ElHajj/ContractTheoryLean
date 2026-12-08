# Blueprint: main.tex Prop 11 (common additive noise)

Lean file: `CurvedContracts/Results/PropNoise.lean`, claim `prop_noise`. Source: main.tex §3,
Proposition 11.

**Expected verdict: true.** It is not flagged. A_round1 checked `noisyModel` (`E[x+Z] = R + E[Z]`).
B_round1 notes that the hypothesis `λ ≠ 0` on the lump-sum formula guards against `/0` and is not
recorded in the module departure list. That is harmless.

## `prop_noise`

```lean
def prop_noise : Prop :=
  ∀ {A O K : Type} [Fintype A] [Fintype O] [Fintype K] (M : Model A O), IsSetting M →
    ∀ (ν : StdSimplex ℝ K) (z : K → ℝ), (∀ k, 0 ≤ z k) →
      (∀ (lam : ℝ) (a : A),
        expTransfer (noisyModel M ν z) lam a =
          expectedUtility (fun k => Real.exp (lam * z k)) ν * expTransfer M lam a +
            expectedUtility (fun k => curvedTransform lam (z k)) ν) ∧
      (∀ (lam : ℝ) (a : A), lam ∈ curvatureSet (noisyModel M ν z) a ↔ lam ∈ curvatureSet M a) ∧
      (∀ (α lam : ℝ) (a : A),
        M.BestResponse (curvedWage M α lam) a ↔
          (noisyModel M ν z).BestResponse
            (curvedWage (noisyModel M ν z) (α / expectedUtility (fun k => Real.exp (lam * z k)) ν)
              lam) a) ∧
      ∀ (α lam : ℝ) (a : A), lam ≠ 0 →
        (noisyModel M ν z).payment
            (curvedWage (noisyModel M ν z) (α / expectedUtility (fun k => Real.exp (lam * z k)) ν)
              lam) a =
          M.payment (curvedWage M α lam) a +
            α * (1 - (expectedUtility (fun k => Real.exp (lam * z k)) ν)⁻¹) / lam
```
Statement. Make the reward `Y_a + Z`, with noise `Z ≥ 0` independent of the action. Then
`Φ_{Y+Z} = M_Z Φ_Y + Φ_Z`. The `λ`-implementable sets are unchanged. Best responses at `α` in the
original model are best responses at `α/M_Z` in the noisy one. For `λ ≠ 0`, the expected payment
rises by the lump sum `α(1 − M_Z⁻¹)/λ`.

Write `N = noisyModel M ν z`, `m = E_ν[e^{λz}]` and `d = E_ν[φ_λ(z)]`. Then `m > 0`
(`expectedUtility_exp_pos`, a copy of `mgf_pos`'s proof).

## Proof

1. **Transfer identity.** The `N`-transfer at `a` is `∑_{(o,k)} (w_o ν_k) φ_λ(x_o + z_k)`:
   - unfold `expTransfer`, `Model.payment`, `expectedUtility`;
   - `N.law a = prodLaw (M.law a) ν` has weights `w_o ν_k` (DefinitionTests `prodLaw_weights` ✓);
   - `N.reward (o,k) = x_o + z_k`;
   - split the sum over `O × K` with `Fintype.sum_prod_type`.

   Translation (`curvedTransform_add` ✓ with `y = x_o`, `s = z_k`) gives
   `φ_λ(x_o + z_k) = φ_λ(z_k) + e^{λz_k} φ_λ(x_o)`. So
   `∑_o ∑_k w_o ν_k [φ(z_k) + e^{λz_k}φ(x_o)] = (∑_o w_o)·d + m·Φ_a`. Use
   `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_mul_sum` or `Finset.sum_comm`, and
   `(M.law a).total_of_fintype`; finish with `ring`. Neither `z ≥ 0` nor `IsSetting` is needed.
2. **Best responses** (third conjunct). Use the shared lemma
   `bestResponse_curvedWage_iff_of_expTransfer_eq` (PropPhi.md §E) with `M' = N`, `hm : 0 < m`,
   equal costs (`rfl`; `noisyModel` keeps `M.cost`), and `h` from 1. Concretely:
   - the `N`-agent utility of `b` under `(α/m, λ)` is `(α/m)(mΦ_b + d) − c_b = αΦ_b − c_b + αd/m`;
   - the constant `αd/m` cancels in every comparison (`Model.BestResponse`,
     `agentUtility_curvedWage`, `mul_div_cancel₀`, `linarith`).
3. **`λ`-implementable sets** (second conjunct).
   - (⇐) Given `α ≥ 0` with a best response in `M`, use `α/m ≥ 0` in `N`, by 2.
   - (⇒) Given `α' ≥ 0` with a best response in `N`, set `α = α'm ≥ 0`; then `α/m = α'`
     (`mul_div_cancel_right₀`), and 2 applies.
4. **Payment** (fourth conjunct, `λ ≠ 0`).
   - LHS `= (α/m)(mΦ_a + d) = αΦ_a + αd/m` (`payment_curvedWage` on `N`, and 1).
   - RHS `= αΦ_a + α(1 − m⁻¹)/λ` (`payment_curvedWage` on `M`).
   - It remains to show `d/m = (1 − m⁻¹)/λ`, i.e. `d = (m − 1)/λ`. That is
     `expectedUtility_curvedTransform hλ z ν` (PropPhi.md §C; the `expTransfer_eq_mgf` argument
     for a general simplex). Finish with `field_simp` and `ring`.

## Dependencies

- Stage C claims: `prop_phi_f`, via the API lemma `curvedTransform_add` ✓ rather than the verdict.
- Shared API (PropPhi.md):
  - §A: `curvedTransform_add`;
  - §C: `payment_curvedWage`, `agentUtility_curvedWage`, `expectedUtility_curvedTransform`,
    `expectedUtility_exp_pos`;
  - §E: `bestResponse_curvedWage_iff_of_expTransfer_eq`,
    `mem_curvatureSet_iff_of_expTransfer_eq`.
- DefinitionTests (move): `prodLaw_weights`, `payment_curvedWage`, `mem_curvatureSet_iff`.
- Stage B / atlas: `expectedUtility` (atlas), `StdSimplex.total_of_fintype`.
- Mathlib: `Fintype.sum_prod_type`, `Finset.sum_mul_sum`, `Finset.mul_sum`,
  `Finset.sum_add_distrib`, `Real.exp_pos`.
- Shared with PropBreaks(e), another writer: the §E rescaling lemmas (`shiftedModel`,
  `m = e^{λs}`, `d = φ_λ(s)`).

## Missing preliminaries

- `expectedUtility_curvedTransform` and `expectedUtility_exp_pos` (PropPhi.md §C).
- `bestResponse_curvedWage_iff_of_expTransfer_eq` and `mem_curvatureSet_iff_of_expTransfer_eq`
  (PropPhi.md §E).
- `expTransfer_noisyModel` is the transfer identity (part 1). Keep it local; only this file uses
  `noisyModel`.

## Difficulty

Medium-easy (about 60 lines). Risks: the product-type sum over `O × K` with `Finsupp` weights
(`prodLaw` stores weights via `Finsupp.equivFunOnFinite.symm`). `prodLaw_weights` from
DefinitionTests handles it (`simp [prodLaw]`).
