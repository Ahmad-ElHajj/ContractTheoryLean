# Blueprint: `CurvedContracts/Results/CorEqualMeans.lean` (main.tex Cor 21, equal means)

Writer: bpB. Labels refer to `Sec4Reduction.md` §2. Scratch: `Analytic.lean` (✓ analyticity of `Φ`),
`check.py` (the `cor_equal_means_empty` witness).

| claim | verdict | difficulty |
|---|---|---|
| `cor_equal_means` | **FALSE** (existing Lean refutation) | easy |
| `cor_equal_means_nontrivial` | TRUE | medium–hard (strict convex order) |
| `cor_equal_means_empty` | TRUE (witness below) | medium |

The first five conjuncts of `cor_equal_means` and `cor_equal_means_nontrivial` are identical and
true. Prove them once as a shared lemma, `cor_equal_means_common`.

---

## `cor_equal_means`: FALSE

```lean
def cor_equal_means : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    expReward M i = expReward M k → M.cost k < M.cost i →
      0 ∉ curvatureSet M i ∧
      (∀ lam : ℝ, (∃ α : ℝ, 0 ≤ α ∧
          α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i) ↔
        expTransfer M lam k < expTransfer M lam i) ∧
      (fun lam => expTransfer M lam i - expTransfer M lam k -
          lam / 2 * (moment M 2 i - moment M 2 k)) =O[𝓝 0] (fun lam => lam ^ 2) ∧
      (variance M k < variance M i →
        ∀ᶠ lam in 𝓝[>] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (variance M i < variance M k →
        ∀ᶠ lam in 𝓝[<] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M i k → ∀ lam : ℝ, 0 < lam →
        expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M k i → ∀ lam : ℝ, lam < 0 →
        expTransfer M lam k < expTransfer M lam i)
```

**Expected verdict: FALSE** (the sixth conjunct). Sources agree:
- the `-- SUSPECT` comment and the module docstring;
- auditors B, D and E round 1 (F5/E1);
- B_round2 l.220: "Reclassified F".

**Refutation (exists, sorry-free):** `AuditB.not_cor_equal_means`
(`blueprint/curved/audit/lean/B_Refute1.lean`); also `D_Refute.lean`, `E_Scratch2.lean`.
- **Witness:** `twinModel : Model (Fin 2) Unit` with both laws `δ_()`, reward `0`, costs `![0, 1]`.
  Take `i = 1`, `k = 0`.
- **Hypotheses.**
  - `IsWeakSetting` (`twin_weak`): reward `0 ≥ 0`; A2 (welfare `0` versus `−1`, unique maximizer `0`); A3.
  - `R_1 = R_0 = 0`.
  - `c_0 = 0 < 1 = c_1`.
  - `IsMeanPreservingSpread M 1 0`: identical laws, so `E_0 f = E_1 f` for all `f`.
- **Failure:** the sixth conjunct at `λ = 1` claims `Φ_0(1) < Φ_1(1)`, but both are `φ_1(0) = 0`.

Port: change the import to `CurvedContracts.Results.CorEqualMeans` + `LinearContractTheory.Prelims`.

---

## `cor_equal_means_nontrivial` (companion: `RewardLawsDiffer` on the spread conjuncts)

```lean
def cor_equal_means_nontrivial : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M → ∀ i k : A,
    expReward M i = expReward M k → M.cost k < M.cost i →
      0 ∉ curvatureSet M i ∧
      (∀ lam : ℝ, (∃ α : ℝ, 0 ≤ α ∧
          α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i) ↔
        expTransfer M lam k < expTransfer M lam i) ∧
      (fun lam => expTransfer M lam i - expTransfer M lam k -
          lam / 2 * (moment M 2 i - moment M 2 k)) =O[𝓝 0] (fun lam => lam ^ 2) ∧
      (variance M k < variance M i →
        ∀ᶠ lam in 𝓝[>] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (variance M i < variance M k →
        ∀ᶠ lam in 𝓝[<] 0, expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M i k → RewardLawsDiffer M i k → ∀ lam : ℝ, 0 < lam →
        expTransfer M lam k < expTransfer M lam i) ∧
      (IsMeanPreservingSpread M k i → RewardLawsDiffer M k i → ∀ lam : ℝ, lam < 0 →
        expTransfer M lam k < expTransfer M lam i)
```

**Expected verdict: TRUE.**
- The companion table.
- D_round2 l.100: "true; the convex order between distinct finitely supported laws is strict for
  strictly convex `f`".
- B_round2 l.100.

Write `D(λ) := Φ_i(λ) − Φ_k(λ)` and `Δ₂ := μ_{i,2} − μ_{k,2}`. Since `R_i = R_k`,
`variance M i − variance M k = Δ₂`.

**Proof of the common conjuncts (1–5).**
1. **`0 ∉ Λ_i`.** At `λ = 0`, `Φ = R` (`expTransfer_zero`), so `Φ_i = Φ_k`. A BR at `α` would
   need `−c_i ≥ −c_k`, contradicting `c_k < c_i`. Use `R7` against `k`.
2. **Satisfiability ⟺ `Φ_k < Φ_i`.**
   - (→) `α(Φ_i − Φ_k) ≥ c_i − c_k > 0` with `α ≥ 0` forces `Φ_i − Φ_k > 0` (`pos_of_mul_pos…`).
   - (←) `α := (c_i − c_k)/(Φ_i − Φ_k)`.
3. **`O(λ²)`.**
   - `D(λ) − (λ/2)Δ₂ = ∑_j (p_{ij} − p_{kj}) [φ_λ(x_j) − x_j − (λ/2)x_j²] + (R_i − R_k)`. The last
     term is `0`.
   - Each bracket is `O(λ²)` (`P13`). Finite sums and constant multiples of `O(λ²)` are `O(λ²)`
     (`Asymptotics.IsBigO.sum`, `IsBigO.const_mul_left`).
   - **`P13` proof.** For `λy ≠ 0` the bracket is `(e^{λy} − 1 − λy − (λy)²/2)/λ`. By
     `Real.exp_bound` (`n = 3`, `|λy| ≤ 1`), its absolute value is `≤ |λy|³ · (4/18)/|λ| ≤ C|y|³λ²`.
     For `y = 0` or `λ = 0` the bracket is `0`. Use `IsBigO.of_bound` with
     `∀ᶠ λ in 𝓝 0, |λ| ≤ 1/(|y| + 1)`.
   - Alternative: analyticity (`P7` ✓) and `HasFPowerSeriesAt.isBigO_sub_partialSum_pow`. That
     needs the Taylor coefficients, so `Real.exp_bound` is simpler.
4. **`Var_k < Var_i` ⟹ eventually on `𝓝[>] 0`, `D > 0`.**
   - From 3: `|D(λ) − λΔ₂/2| ≤ Cλ²` eventually (`IsBigO.bound`).
   - For `0 < λ < Δ₂/(2C)` (or any `λ > 0` if `C ≤ 0`): `D ≥ λΔ₂/2 − Cλ² > 0`.
   - Use `eventually_nhdsWithin_of_eventually_nhds` intersected with `Ioo 0 δ ∈ 𝓝[>] 0`.
5. **`Var_i < Var_k` ⟹ eventually on `𝓝[<] 0`, `D > 0`.** Same, with `λ < 0` and `Δ₂ < 0`, so
   `λΔ₂ > 0`.

**Proof of conjunct 6** (`MPS i k`, laws differ, `λ > 0` ⟹ `Φ_k < Φ_i`).
- `IsMeanPreservingSpread M i k` (convex order) gives equal means
  (`DefinitionTests.expReward_eq_of_isMeanPreservingSpread`).
- It also gives `Ψ(s) := E_i (x − s)⁺ − E_k (x − s)⁺ ≥ 0` for every `s`, since `x ↦ (x − s)⁺` is
  convex on `ℝ`: `max (x − s) 0`, `(convexOn_id …).sub … |>.sup convexOn_const`.

**Strictness via the integral Taylor remainder** (`P14`): for `y ≥ 0`,
`φ_λ(y) − y = λ ∫_0^y (y − s) e^{λs} ds = λ ∫_0^B (y − s)⁺ e^{λs} ds` for any `B ≥ y`.
- Check: `∫_0^y (y−s)e^{λs} ds = (e^{λy} − 1 − λy)/λ²`. Prove it via
  `intervalIntegral.integral_eq_sub_of_hasDerivAt` with antiderivative
  `F(s) = ((y − s)e^{λs})/λ + e^{λs}/λ²`; `λ = 0` is trivial.
- Summing over `j` with `p_i − p_k`, with `B := max_j x_j`, and using equal means:
  `D(λ) = λ ∫_0^B e^{λs} Ψ(s) ds` (`intervalIntegral.integral_finset_sum`, `integral_const_mul`).
  The `(·)⁺` form is needed to make the upper limit uniform in `j`.
- `Ψ` is continuous (a finite sum of `s ↦ (x_j − s)⁺`) and `≥ 0`.
- **`Ψ(s₀) > 0` for some `s₀ ∈ (0, B)`** (lemma `O6a` below). Then
  `∫_0^B e^{λs}Ψ(s) ds > 0` (`intervalIntegral.intervalIntegral_pos_of_pos_on` fails because
  `Ψ` is not positive everywhere; use `integral_pos_iff_support_of_nonneg_ae` with the open set
  `{Ψ > 0} ∋ s₀`, or bound below by a small interval around `s₀` where `Ψ > Ψ(s₀)/2`).
- Hence `D(λ) > 0` for `λ > 0`.

**Conjunct 7** (`MPS k i`, laws differ, `λ < 0`). The same identity with the roles swapped:
`Φ_k − Φ_i = λ ∫_0^B e^{λs} Ψ_{k,i}(s) ds < 0`, since `λ < 0` and the integral is `> 0`.

**`O6a` (stop-loss determines the law).** If `Ψ ≡ 0` on `ℝ`, then `S_i ≡ S_k`, contradicting
`RewardLawsDiffer`. Fix `s` and pick `h > 0` smaller than every positive gap `x_j − s`
(finite set; `h := 1` if there is none). Then
`(x − s)⁺ − (x − s − h)⁺ = h·1[x > s]` on every reward value. Taking expectations,
`h(S_i(s) − S_k(s)) = Ψ(s) − Ψ(s + h) = 0`.

The witness `s₀` of `Ψ(s₀) > 0` can be taken in `(min x, max x)`. Outside that range `Ψ = 0`
(equal means, or both `0`), so `s₀ > 0` is automatic when needed, since rewards are `≥ 0`.

```lean
-- O6 (proposed; with O6a inside)
theorem expTransfer_lt_of_isMeanPreservingSpread (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (h : IsMeanPreservingSpread M i k) (hne : RewardLawsDiffer M i k) {lam : ℝ} (hl : 0 < lam) :
    expTransfer M lam k < expTransfer M lam i
theorem expTransfer_lt_of_isMeanPreservingSpread_neg (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (h : IsMeanPreservingSpread M k i) (hne : RewardLawsDiffer M k i) {lam : ℝ} (hl : lam < 0) :
    expTransfer M lam k < expTransfer M lam i
```

**Alternative, integral-free, route for conjunct 6** (if integrals are unwelcome).
- Represent `φ_λ` on the sorted value set `V` by its piecewise-linear interpolant
  `L = A + Bx + ∑_v c_v (x − v)⁺`. Strict convexity gives `c_v > 0` at interior knots.
- Then `E_i φ − E_k φ = ∑_v c_v Ψ(v)`. `Ψ(v) > 0` at some interior knot by `O6a`, because
  `Ψ` is piecewise linear with knots in `V` and vanishes at both ends.
- This needs a sorted enumeration of `V` (`Finset.orderEmbOfFin`). It is about as long.

**Dependencies:**
- `R7`, `P13`, `P14`, `O6`;
- DefinitionTests `expTransfer_zero`, `expReward_eq_of_isMeanPreservingSpread`;
- Mathlib `Real.exp_bound`, `intervalIntegral` API;
- optionally `prop_orders_b` (PropOrders: the non-strict spread inequality) and `prop_laplace`
  (PropLaplace: the survival representation).

**Difficulty:** medium–hard. Conjuncts 1–5 are easy–medium. Conjuncts 6–7 (strictness) are the
hard part.

---

## `cor_equal_means_empty` (equal variances: the set can be empty)

```lean
def cor_equal_means_empty : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsWeakSetting M ∧ ∃ i k : Fin n,
    expReward M i = expReward M k ∧ variance M i = variance M k ∧ M.cost k < M.cost i ∧
      analyticOrderAt (fun l => expTransfer M l i - expTransfer M l k) 0 = 2 ∧
      (∀ lam : ℝ, lam ≠ 0 → expTransfer M lam i < expTransfer M lam k) ∧
      ∀ lam : ℝ, ¬ ∃ α : ℝ, 0 ≤ α ∧
        α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam i - M.cost i
```

**Expected verdict: TRUE.** Sources:
- the module docstring;
- D_round1 l.243: the witness `x = (0,1,2,3)`, `F_i − F_k = 0.1·(1, −3, 3, −1)`,
  `Φ_i − Φ_k = −0.1(e^λ − 1)³/λ`;
- B_round2 l.167: tight for the bound.

**Witness** (checked numerically in `check.py`). `n = 2`, `m = 4`, rewards `x = ![0, 1, 2, 3]`:

| action | law | cost |
|---|---|---|
| `k = 0` | `![1/10, 2/5, 1/10, 2/5]` | `0` |
| `i = 1` | `![1/5, 1/10, 2/5, 3/10]` | `1` |

Build the laws with `simplexOfFun` (Prelims), as in `DefinitionTests.disconnectedModel`.

**Checks.**
1. **`IsWeakSetting`.** Rewards `≥ 0`; welfare `(9/5, 4/5)`, unique maximizer `0`; `c_0 = 0`.
2. **`R_0 = R_1 = 9/5`.**
3. **`μ₂`:** `4/10 + 4/10 + 36/10 = 44/10` and `1/10 + 16/10 + 27/10 = 44/10`. So the variances
   are equal (`variance = μ₂ − R²`).
4. **`c_0 = 0 < 1 = c_1`.**
5. **Closed form.** `D(λ) := Φ_1 − Φ_0 = 1/10[φ(0) − 3φ(1) + 3φ(2) − φ(3)]` with `φ(0) = 0`. For
   `λ ≠ 0`, with `u = e^λ`: `= (1/10)(−u³ + 3u² − 3u + 1)/λ = −(1/10)(u − 1)³/λ`. At `λ = 0`:
   `D = 0`. Hence, for **all** `λ`, `D(λ) = −(1/10) λ² · φ_λ(1)³`, because
   `φ_λ(1) = (u−1)/λ` gives `λ²φ³ = (u−1)³/λ`.
6. **`analyticOrderAt D 0 = 2`.** `AnalyticAt.analyticOrderAt_eq_natCast` (Mathlib,
   `Analysis/Analytic/Order.lean`) needs `g` analytic at `0` with `g 0 ≠ 0` and `D = λ² • g`
   near `0`.
   - Take `g(λ) := −(1/10) φ_λ(1)³`. It is analytic: `P7` ✓ (`analyticAt_curvedTransform`, via
     `dslope`), with `.pow` and `.const_mul`.
   - `g 0 = −1/10 ≠ 0`.
   - `D` is analytic: `F6` ✓.
7. **`D(λ) < 0` for `λ ≠ 0`.** `λ² > 0`, and `φ_λ(1) > 0` (`curvedTransform_pos`).
8. **No `α`.** `α ≥ 0` and `α D(λ) ≥ c_1 − c_0 = 1 > 0` are impossible, since `D(λ) ≤ 0` for all
   `λ` (`= 0` at `λ = 0`).

**Lean tips.** Reuse the `disconnectedModel` template from DefinitionTests (payment lemma with
`Fin.sum_univ_four`). `phi_log`-style rewriting is not needed: use `curvedTransform_of_ne` and
`Real.exp_nat_mul`-type identities `e^{kλ} = (e^λ)^k` (`← Real.exp_nat_mul` or `Real.exp_mul` +
`pow`), then `field_simp; ring`.

**Dependencies:**
- `P7` ✓, `F6` ✓ (compiled in `Analytic.lean`; needs `import Mathlib.Analysis.SpecialFunctions.ExpDeriv`);
- Prelims `simplexOfFun`, `expectedUtility_simplexOfFun`;
- DefinitionTests `curvedTransform_pos`, `curvedTransform_of_ne`.

**Difficulty:** medium.
