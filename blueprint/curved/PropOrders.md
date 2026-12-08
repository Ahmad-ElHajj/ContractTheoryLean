# Blueprint: main.tex Prop 9 (stochastic orders)

Lean file: `CurvedContracts/Results/PropOrders.lean`, with the claims `prop_orders_a`,
`prop_orders_b` and `prop_orders_c`. Source: main.tex §3, Proposition 9 (a)–(c).

| Claim | Expected verdict | Source |
|---|---|---|
| `prop_orders_a` | true | not flagged. The docstring notes that `Φ_i − Φ_k ≡ 0` counts as log-convex, via `log 0 = 0`. |
| `prop_orders_b` | true | not flagged. Stated under `IsWeakSetting`, because under A1 it would be vacuous (B_round1, orchestrator decision). |
| `prop_orders_c` | true, **deferred** | not flagged. Brief: deferred (Descartes' rule for exponential sums). B_round2, D_round2, E_round2: true under `IsWeakSetting`. A_round1: `Φ_i − Φ_k` is analytic everywhere, so `analyticOrderAt` is not junk. |

The sources agree.

Shared API: PropPhi.md §C provides `transferDeriv`, the layer cake
`payment_integral_eq_setIntegral_survival` ✓, `integrableOn_mul_survival`,
`hasDerivAt_transferDeriv` ✓, `convexOn_log_of_sq_deriv_le`, and `convexOn_curvedTransform` /
`concaveOn_curvedTransform`.

---

## `prop_orders_a` (first-order dominance)

```lean
def prop_orders_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i k : A,
    RewardDominates M i k →
      (∀ lam, expTransfer M lam k ≤ expTransfer M lam i) ∧
      Monotone (fun l => expTransfer M l i - expTransfer M l k) ∧
      ConvexOn ℝ Set.univ (fun l => expTransfer M l i - expTransfer M l k) ∧
      ConvexOn ℝ Set.univ (fun l => Real.log (expTransfer M l i - expTransfer M l k))
```
Statement. If `S_k ≤ S_i` pointwise, then `D = Φ_i − Φ_k` is `≥ 0`, non-decreasing, convex and
log-convex in `λ`.

**Verdict: true.**

Let `g(s) = S_i(s) − S_k(s) ≥ 0` and
`D_n(λ) = transferDeriv M n λ i − transferDeriv M n λ k`, so `D_0 = D`. Then
`HasDerivAt D_n (D_{n+1} λ) λ` (difference of `hasDerivAt_transferDeriv` ✓).

**Key lemma** (to add to `Prelims`):
```lean
theorem payment_integral_mono_of_rewardDominates (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (hd : RewardDominates M i k) {h : ℝ → ℝ} (hh : Continuous h) (h0 : ∀ s, 0 < s → 0 ≤ h s) :
    M.payment (fun j => ∫ s in (0:ℝ)..M.reward j, h s) k ≤
      M.payment (fun j => ∫ s in (0:ℝ)..M.reward j, h s) i
```
Proof: rewrite both sides with the layer cake. Then `MeasureTheory.setIntegral_mono_on`
(`measurableSet_Ioi`, both sides integrable by `integrableOn_mul_survival`), using pointwise
`h s · S_k(s) ≤ h s · S_i(s)` for `s > 0` (`mul_le_mul_of_nonneg_left (hd s) (h0 s hs)`).

1. `Φ_k ≤ Φ_i`: key lemma with `h = e^{λs}`, plus `transferDeriv_zero`.
2. `Monotone D`: `monotone_of_deriv_nonneg`. The derivative `D_1 ≥ 0` comes from the key lemma
   with `h = s e^{λs}`.
3. `ConvexOn D`: `MonotoneOn.convexOn_of_deriv convex_univ`. `D_1` is monotone because
   `D_2 ≥ 0` (key lemma with `h = s² e^{λs}`).
4. Log-convexity, by a dichotomy.
   - **Dichotomy.** Either `D ≡ 0` or `D > 0` everywhere. Suppose `D(λ₀) = 0`. By the layer cake,
     `D(λ₀) = ∫_{Ioi 0} e^{λ₀ s} g(s) ds`; use `MeasureTheory.integral_sub` with
     `integrableOn_mul_survival`. The integrand is `≥ 0` and integrable, so
     `MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae` makes it `0` a.e. on `Ioi 0`. Since
     `e^{λ₀ s} > 0`, `g = 0` a.e. on `Ioi 0`. Then for every `λ`, `e^{λs} g(s) = 0` a.e., so
     `D(λ) = 0` (`MeasureTheory.setIntegral_congr_ae` / `integral_eq_zero_of_ae`).
     - Alternative without a.e.: `D` is monotone (step 2), so `D(λ) ≤ D(λ₀) = 0` for `λ ≤ λ₀`.
       For `λ > λ₀`, bound `e^{λs} ≤ e^{(λ−λ₀)X} e^{λ₀ s}` on `(0, X]`, where `X` is the
       largest reward and `g = 0` beyond `X`. That gives `D(λ) ≤ e^{(λ−λ₀)X} D(λ₀) = 0`. This
       is longer.
   - **Case `D ≡ 0`.** `log ∘ D = fun _ => 0` (`Real.log_zero`), which is convex (`convexOn_const`).
   - **Case `D > 0`.** Apply `convexOn_log_of_sq_deriv_le` with `f = D_0`, `f' = D_1`,
     `f'' = D_2`. The Cauchy–Schwarz input `D_1² ≤ D_0 D_2` comes from the discriminant: for
     every `t`,
     `D_2 + 2t D_1 + t² D_0 = (payment of ∫(s+t)² e^{λs} at i) − (same at k) ≥ 0`
     (key lemma with `h = (s+t)² e^{λs}`, after the linearity rewriting of
     `transferDeriv_sq_le`'s proof ✓). Then `discrim_le_zero`.

Difficulty: medium-hard (about 120 lines). Risk: integrability side conditions in `integral_sub`
and `setIntegral_eq_zero_iff_of_nonneg_ae`. Get them from the integrability half of the layer cake,
made a public lemma `integrableOn_mul_survival`.

## `prop_orders_b` (mean-preserving spread)

```lean
def prop_orders_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    IsMeanPreservingSpread M i k →
      (∀ lam, 0 ≤ lam → expTransfer M lam k ≤ expTransfer M lam i) ∧
      (∀ lam, lam ≤ 0 → expTransfer M lam i ≤ expTransfer M lam k) ∧
      expTransfer M 0 i = expTransfer M 0 k
```
**True.**
1. `λ ≥ 0`: apply the hypothesis with `f = curvedTransform lam`, which is convex on `univ`
   (`convexOn_curvedTransform h`). The resulting inequality is literally
   `expTransfer M lam k ≤ expTransfer M lam i`.
2. `λ ≤ 0`: apply it with `f = fun y => -curvedTransform lam y`, convex by
   `(concaveOn_curvedTransform h).neg`. Then
   `M.payment (fun j => -φ(x_j)) = -expTransfer` (unfold `expectedUtility`, `mul_neg`,
   `Finset.sum_neg_distrib`, or Prelims `payment_smul (-1)`), and `neg_le_neg_iff`.
3. `λ = 0`: `expTransfer_zero` on both sides, then DefinitionTests
   `expReward_eq_of_isMeanPreservingSpread` ✓ (move it), or `le_antisymm` of 1 and 2 at
   `λ = 0`. The weak setting is unused.

Difficulty: easy.

## `prop_orders_c` (separation): **DEFERRED**

```lean
def prop_orders_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    RewardLawsDiffer M i k →
      (∀ Z : Finset ℝ,
        ∑ lam ∈ Z, analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) lam + 2 ≤
          (Fintype.card O : ℕ∞)) ∧
      ∀ Z : Finset ℝ,
        ∑ lam ∈ Z, analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) lam ≤
          signChanges (fun s => survival M i s - survival M k s)
```
Statement. If the reward laws of `i` and `k` differ, then `Φ_i − Φ_k` has at most `m − 2` zeros
counted with multiplicity. More precisely, it has at most as many zeros as `S_i − S_k` has sign
changes.

**Expected verdict: true** (auditors B, D, E, round 2). **Deferred** to the later Descartes phase
(brief).

Sketch for the later phase.
1. **Analyticity.** `D = Φ_i − Φ_k` is analytic on ℝ, so `analyticOrderAt` is genuine. Use the
   power series `hasSum_expTransfer` (gives `HasFPowerSeriesOnBall` at `0` with infinite radius),
   or `D(λ) = g(λ)/λ`, where `g(λ) = M_i(λ) − M_k(λ) = ∑_q d_q e^{λv_q}` is an exponential sum
   over the distinct reward values `v_1 < ⋯ < v_r` (`r ≤ m`), with
   `d_q = Pr_i[x = v_q] − Pr_k[x = v_q]`. `D` is not identically `0`: `RewardLawsDiffer` gives
   `s₀` with `S_i(s₀) ≠ S_k(s₀)`. Here `s₀ ≥ 0`, since both survival functions are `1` below
   `0`. The survival functions are right-continuous step functions, so `S_i − S_k ≠ 0` on
   `[s₀, s₀+ε) ⊆ Ici 0`. Then `D ≢ 0`: otherwise every `λ`-derivative of
   `D = ∫_{Ioi 0} e^{λs}(S_i − S_k)` vanishes at `0`, so all moments of the signed step function
   vanish. Equivalently, `g ≡ 0` makes every `d_q = 0` (distinct exponentials are linearly
   independent), so the two laws agree on every reward value.
2. **Descartes' rule for exponential sums** (Pólya–Szegő, Part V, Problem 77; Laguerre). A
   nonzero `∑_q d_q e^{λv_q}` has at most `#signchanges(d_1, …, d_r)` real zeros counted with
   multiplicity. Proof by induction on the number of sign changes. Multiply by `e^{−λc}`, where
   `c` lies between the reward values of a sign change, and differentiate: the coefficients
   become `d_q (v_q − c)`, with one fewer sign change. Rolle with multiplicity gives
   `#zeros(f) ≤ #zeros(f') + 1`. Base case: no sign change and nonzero, so no zero.
3. `∑ d_q = 0` and `d ≠ 0`, so there is at least one sign change; `#signchanges ≤ r − 1 ≤ m − 1`.
   `λ = 0` is a zero of `g`, and `D = g/λ` lowers its order at `0` by one
   (`analyticOrderAt (g/λ) 0 = analyticOrderAt g 0 − 1`). Hence `∑_Z ord(D) ≤ m − 2`.
4. **Refinement.** `D(λ) = ∫_0^∞ e^{λs} (S_i − S_k)(s) ds` (layer cake ✓). This is a Laplace
   transform of a step function whose values are the partial sums `−∑_{q ≤ p} d_q`. The same
   induction (variation diminishing of the kernel `e^{λs}`, Karlin 1968) bounds the zeros by the
   sign changes of `S_i − S_k`, which equals `signChanges (fun s => survival M i s − survival M k s)`
   as defined by alternating chains.

Missing infrastructure for the later phase:
- a "zeros counted with `analyticOrderAt` versus Rolle" lemma (multiplicity-aware Rolle on ℝ);
- the exponential-sum Descartes rule;
- the identification of `signChanges` of a step function with the sign changes of its value
  sequence.

None of these are in Mathlib. They are shared with `thm_finite` (ThmFinite). Difficulty:
**deferred** (hard).

## Dependencies

- Stage C claims: none as verdicts. API from PropPhi.md §C, which `prop_laplace*` also uses. The
  log-convexity machinery is shared with `prop_laplace_b`.
- DefinitionTests (move): `expReward_eq_of_isMeanPreservingSpread`, `expTransfer_zero`.
- Stage B Prelims: `payment_smul`, `payment_sub`.
- Mathlib: `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae`,
  `MeasureTheory.integral_sub`, `MeasureTheory.setIntegral_congr_ae`, `monotone_of_deriv_nonneg`,
  `MonotoneOn.convexOn_of_deriv`, `discrim_le_zero`, `convexOn_const`, `ConcaveOn.neg`.
- Deferred part: `analyticOrderAt` (Mathlib `Mathlib/Analysis/Analytic/Order.lean`, imported by
  `Definition.lean`).

## Missing preliminaries

- `payment_integral_mono_of_rewardDominates` (above).
- `integrableOn_mul_survival` (PropPhi.md §C).
- `convexOn_log_of_sq_deriv_le` (PropPhi.md §C).
- For the deferred part: an exponential-sum Descartes rule and multiplicity-aware Rolle (with
  ThmFinite).

## Difficulty summary

`a` medium-hard; `b` easy; `c` **deferred** (hard).
