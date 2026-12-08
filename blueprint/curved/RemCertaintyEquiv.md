# Blueprint: main.tex Remark 8 (certainty equivalents)

Lean file: `CurvedContracts/Results/RemCertaintyEquiv.lean`, with the claims `rem_certainty_equiv`
and `rem_certainty_equiv_monotone`. Source: main.tex §3, Remark 8.

Both claims are **true**. Neither is flagged, and PORTING has no entry. A_round1 already proved the
identity `Φ = φ_λ(κ)` in DefinitionTests
(`expTransfer_eq_curvedTransform_certaintyEquiv`), and pinned `topReward`/`bottomReward` on
Example 36.

`κ_a(λ) = certaintyEquiv M lam a = if lam = 0 then R_a else log (mgf M lam a) / lam`, with
`mgf M lam a > 0` (`mgf_pos`), so the `log` is genuine.

---

## `rem_certainty_equiv`

```lean
def rem_certainty_equiv : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    (∀ lam, expTransfer M lam a = curvedTransform lam (certaintyEquiv M lam a)) ∧
    ∀ (lam : ℝ) (b : A),
      expTransfer M lam a ≤ expTransfer M lam b ↔ certaintyEquiv M lam a ≤ certaintyEquiv M lam b
```
**True.**
1. DefinitionTests `expTransfer_eq_curvedTransform_certaintyEquiv M lam a` ✓; move it to Prelims.
2. Rewrite both sides with 1, then `(strictMono_curvedTransform lam).le_iff_le`.

Difficulty: easy. `IsSetting` is unused.

## `rem_certainty_equiv_monotone`

```lean
def rem_certainty_equiv_monotone : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    Monotone (fun l => certaintyEquiv M l a) ∧
      Tendsto (fun l => certaintyEquiv M l a) atBot (𝓝 (bottomReward M a)) ∧
      Tendsto (fun l => certaintyEquiv M l a) atTop (𝓝 (topReward M a))
```
Statement. `κ_a` is non-decreasing in `λ`. It tends to the minimum of the support as `λ → −∞` and
to the maximum of the support as `λ → +∞`.

**Verdict: true.**

Let `L(λ) = log M(λ)`, where `M = mgf M · a`, so `L(0) = log 1 = 0`. For `λ ≠ 0`,
`κ(λ) = (L(λ) − L(0))/(λ − 0)` is the secant slope of `L` from `0`.

**Monotone.**
1. `L` is convex (`convexOn_log_mgf`; see below).
2. `λ, λ'` both `≠ 0`, `λ ≤ λ'`: `ConvexOn.secant_mono` with `a = 0` (any `x, y ≠ a`, `x ≤ y`,
   including `λ < 0 < λ'`) gives `κ(λ) ≤ κ(λ')`.
3. Comparisons with `κ(0) = R_a`: Jensen gives `e^{λR} ≤ M(λ)` (`exp_mul_expReward_le_mgf`, from
   `convexOn_exp.map_sum_le` with the weights `w_j`), so `λR ≤ L(λ)` (`Real.le_log_iff_exp_le`).
   - For `λ > 0`, dividing gives `R ≤ κ(λ)`.
   - For `λ < 0`, dividing flips the inequality and gives `κ(λ) ≤ R`.

   This settles every pair containing `0`.

**`convexOn_log_mgf`.** Two routes.
- (Recommended, the same pattern as PropLaplace.) Let `f = M`, `f' = ∑ w_j x_j e^{λx_j}`,
  `f'' = ∑ w_j x_j² e^{λx_j}`, with `HasDerivAt` by `HasDerivAt.fun_sum` (`hasDerivAt_mgfDeriv`).
  The quadratic `f'' + 2tf' + t²f = ∑ w_j (x_j + t)² e^{λx_j} ≥ 0` gives `f'² ≤ f f''`
  (`discrim_le_zero`). Then apply the generic `convexOn_log_of_sq_deriv_le` (PropPhi.md §C).
- (Alternative, no derivatives.) Hölder by weighted AM-GM. For `θ ∈ [0, 1]`, use
  `Real.geom_mean_le_arith_mean2_weighted` termwise on `(e^{ax_j}/M(a))^θ (e^{bx_j}/M(b))^{1−θ}`.
  This gives `M(θa + (1−θ)b) ≤ M(a)^θ M(b)^{1−θ}`; take `log`. It needs `rpow` algebra
  (`Real.exp_mul`, `Real.div_rpow`, `Real.rpow_natCast`), so it is longer.

**Limit at `+∞`.** Let `x̄ = topReward M a` and `p̄ = topProb M a ∈ (0, 1]`. For `λ > 0`:
- Upper: `M(λ) ≤ e^{λx̄}` (`mgf_le_exp_topReward`: every support reward is `≤ x̄`, and
  zero-weight terms vanish), so `κ(λ) ≤ x̄`.
- Lower: `p̄ e^{λx̄} ≤ M(λ)` (`topProb_mul_exp_le_mgf`), so
  `κ(λ) ≥ x̄ + log(p̄)/λ` (`Real.log_mul`, `Real.log_exp`, `Real.log_le_log`).
- `log p̄ / λ → 0` (`tendsto_const_nhds.div_atTop tendsto_id`). Squeeze:
  `tendsto_of_tendsto_of_tendsto_of_le_of_le'` with eventually `λ > 0`.

**Limit at `−∞`.** Symmetric, with `x̲ = bottomReward M a` and `p̲ = bottomProb M a`. For `λ < 0`:
`p̲ e^{λx̲} ≤ M(λ) ≤ e^{λx̲}` (all `x_j ≥ x̲` and `λ < 0`). Dividing `log` by `λ < 0` flips the
inequalities: `x̲ ≤ κ(λ) ≤ x̲ + log(p̲)/λ`, and `log p̲ / λ → 0` as `λ → −∞`
(`Tendsto.div_atBot`).

On `λ ≠ 0`, unfold `certaintyEquiv` with `if_neg` (eventually `λ ≠ 0` along `atTop`/`atBot`;
`Tendsto.congr'`).

Difficulty: medium. The pieces are each easy, but there are several of them: the support API,
`log`/`exp` inequalities and two squeezes. About 120 lines.

## Dependencies

- Stage C claims: none as verdicts.
- Shared API (PropPhi.md):
  - §C: `mgf_pos`, `mgf_zero`, `certaintyEquiv_zero`,
    `expTransfer_eq_curvedTransform_certaintyEquiv`, `strictMono_curvedTransform`,
    `hasDerivAt_mgfDeriv`, `convexOn_log_mgf`, `convexOn_log_of_sq_deriv_le`,
    `exp_mul_expReward_le_mgf`;
  - §D: `exists_topReward`, `topProb_pos`, `topProb_le_one`, `topProb_mul_exp_le_mgf`,
    `mgf_le_exp_topReward`, and the bottom versions.

  The support API (§D) is shared with PropExtreme.
- Stage B / atlas: none.
- Mathlib: `ConvexOn.secant_mono`, `convexOn_exp`, `ConvexOn.map_sum_le`, `discrim_le_zero`,
  `Real.log_le_log`, `Real.le_log_iff_exp_le`, `Real.log_mul`, `Real.log_exp`,
  `Filter.Tendsto.div_atTop`, `Filter.Tendsto.div_atBot`,
  `tendsto_of_tendsto_of_tendsto_of_le_of_le'`, `Set.Nonempty.csSup_mem`, `le_csSup`,
  `Set.Finite.bddAbove`.

## Missing preliminaries

From PropPhi.md §C and §D:
- `convexOn_log_mgf`, `hasDerivAt_mgfDeriv`, `exp_mul_expReward_le_mgf`;
- the support-extremes block (`exists_topReward`, `reward_le_topReward`, `topProb_pos`,
  `topProb_mul_exp_le_mgf`, `mgf_le_exp_topReward`, and the bottom versions).

## Difficulty summary

`rem_certainty_equiv` easy; `rem_certainty_equiv_monotone` medium.
