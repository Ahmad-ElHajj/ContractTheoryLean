# Blueprint: `CurvedContracts/Results/CorLocal.lean` (main.tex Cor 25, §6)

Writer: bpC.

---

## 1. `cor_local`

### Statement

Let the optimal linear contract `α` implement `i` (with `payoff = ALG`), with a unique binding constraint against `k` at `λ = 0`.

- **`R_k > 0`.** The ratio test (`μ_{i,2}/R_i` against `μ_{k,2}/R_k`) gives a strict local improvement by a slightly convex or a slightly concave curvature. `λ = 0` is locally optimal only in the knife-edge case.
- **`R_k = 0`.** `ρ_{ki} ≡ 0`, and `P_i(λ) = c_i − c_k` for **every** `λ ∈ Λ_i`.

```lean
def cor_local : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, (∃ α : ℝ, 0 ≤ α ∧ Implements M (linearWage M α) i ∧
        payoff M (linearWage M α) = ALG M) →
      UniqueBindingConstraint M 0 i k →
      (0 < expReward M k →
        (moment M 2 k / expReward M k < moment M 2 i / expReward M i →
          ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam) ∧
        (moment M 2 i / expReward M i < moment M 2 k / expReward M k →
          ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam) ∧
        ((∀ᶠ lam in 𝓝 0, CURat M lam ≤ CURat M 0) →
          moment M 2 i / expReward M i = moment M 2 k / expReward M k)) ∧
      (expReward M k = 0 →
        (∀ lam : ℝ, transferRatio M lam k i = 0) ∧
          ∀ lam ∈ curvatureSet M i, minCurvedPayment M lam i = M.cost i - M.cost k)
```

### Expected verdict: **false** (refute `¬ cor_local`)

Sources:
- the file's `-- SUSPECT` comment (the `R_k = 0` part only);
- the module docstring;
- auditor B round 1, F6;
- auditor D round 1, F7;
- auditor E round 1, F7;
- companions table: `cor_local_near_zero` is the true repair.

All sources agree. Only the last conjunct, `∀ λ ∈ Λ_i, P_i(λ) = c_i − c_k`, fails: away from `0` another constraint binds.

### Witness (exact; all rational except `L = log 3`)

`A = O = Fin 3`, rewards `x = ![0, 1, 2]`.

| action | role | law | cost | `R` |
|---|---|---|---|---|
| `0` | `k` | `δ₀` = `StdSimplex.single 0` | `0` | `0` |
| `1` | `k'` | `(4/5, 0, 1/5)` (`simplexOfFun`) | `3/10` | `2/5` |
| `2` | `i` | `δ₁` = `StdSimplex.single 1` | `1/2` | `1` |

Apply the claim with `i := 2`, `k := 0`.

**Hypothesis checks.**
1. `IsSetting`:
   - rewards `≥ 0`;
   - A1: `R = (0, 2/5, 1)` is injective, and costs `(0, 3/10, 1/2)` increase with `R`;
   - A2: welfare `(0, 1/10, 1/2)` has the unique maximizer `2`;
   - A3: `c_0 = 0`.
2. Optimal linear contract `α = 1/2` implements `2`. Use `implements_linearWage_iff_onUpperEnvelopeWelfare`.
   - Agent lines at `1/2`: `(0, −1/10, 0)`, so `0` and `2` tie.
   - Welfare tie-break `0 ≤ 1/2` picks `2`.
   - IR: `0 ≥ 0`.
   - `payoff = (1 − 1/2)·1 = 1/2`.
3. `ALG = 1/2`.
   - `≥`: `payoff_le_ALG`.
   - `≤`: `Theorem3.ALG_le_of_forall_implements` with `b = 1/2`. For `α ≥ 0` and an implemented `a`:
     - `a = 0`: `(1 − α)·0 = 0`;
     - `a = 1`: impossible. A best response needs `(2/5)α − 3/10 ≥ 0` (vs `0`), so `α ≥ 3/4`, and `(2/5)α − 3/10 ≥ α − 1/2` (vs `2`), so `α ≤ 1/3`;
     - `a = 2`: best response vs `0` gives `α ≥ 1/2`, so `(1 − α)·1 ≤ 1/2`.
4. `UniqueBindingConstraint M 0 2 0`:
   - `Φ_0(0) = 0 < Φ_2(0) = 1`;
   - `c_0 = 0 < c_2 = 1/2`;
   - `j = 1` at `α₀ = indiffShareCurved M 0 0 2 = 1/2`: `(1/2)(2/5) − 3/10 = −1/10 < (1/2)·1 − 1/2 = 0`.
5. `R_0 = 0`.

**The conjunct that fails.** Take `L = Real.log 3`. Then `φ_L(1) = 2/L` and `φ_L(2) = 8/L` (`curvedTransform_log_natCast` with `b = 3`), so

  `Φ(L) = (0, 8/(5L), 2/L)`.

- Agent utilities at `α`: `(0, (8/5)α/L − 3/10, 2α/L − 1/2)`.
- At `α = L/2` they are `(0, 1/2, 1/2)`, so `2` is a best response and `L ∈ Λ_2`.
- Any best response has `2α/L − 1/2 ≥ (8/5)α/L − 3/10`, i.e. `α ≥ L/2`.
- So `minCurvedShare = L/2` (P-EQ4), and `P_2(L) = (L/2)(2/L) = 1 ≠ 1/2 = c_2 − c_0`.

Numerics (`bp/bpC/check.py`): `P_i` at `λ = 0, log 2, log 3, log 3.9` is `0.5, 0.5, 1.0, 10.0`.

### Lean route

```text
theorem cor_local_verdict : ¬ cor_local := by
  intro h
  have := (h M hM 2 0 ⟨1/2, by norm_num, himp, hpayALG⟩ hUBC).2 hR0
  have hP := this.2 (Real.log 3) hmem      -- P_2(log 3) = 1/2
  rw [hP1] at hP; norm_num at hP           -- hP1 : P_2(log 3) = 1
```

Building blocks:
- the model via `simplexOfFun`, as `nonmonoGamble` in `DefinitionTests`;
- `payment_eq_of_law_eq_single`, `expectedUtility_simplexOfFun`, `Fin.sum_univ_three`;
- `implements_linearWage_iff_onUpperEnvelopeWelfare`;
- `Theorem3.ALG_le_of_forall_implements`;
- `implements_linearWage_iff` (Prelims), to extract the best-response inequalities;
- `curvedTransform_log_natCast`, and P-EQ4 for `P_2(log 3) = 1`, patterned on `minCurvedShare_convexModel_log4`.

`log 3 > 0`: `Real.log_pos`.

### Difficulty

Easy–medium (exact rational witness; the only `sSup` is `ALG`, bounded through Stage B's helper).

---

## 2. `cor_local_near_zero`

### Statement

As `cor_local`, except that the `R_k = 0` part is local: there is a `δ > 0` such that `λ ∈ Λ_i` and `P_i(λ) = c_i − c_k` for every `|λ| < δ`.

```lean
def cor_local_near_zero : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ i k : A, (∃ α : ℝ, 0 ≤ α ∧ Implements M (linearWage M α) i ∧
        payoff M (linearWage M α) = ALG M) →
      UniqueBindingConstraint M 0 i k →
      (0 < expReward M k →
        (moment M 2 k / expReward M k < moment M 2 i / expReward M i →
          ∀ᶠ lam in 𝓝[>] 0, ALG M < CURat M lam) ∧
        (moment M 2 i / expReward M i < moment M 2 k / expReward M k →
          ∀ᶠ lam in 𝓝[<] 0, ALG M < CURat M lam) ∧
        ((∀ᶠ lam in 𝓝 0, CURat M lam ≤ CURat M 0) →
          moment M 2 i / expReward M i = moment M 2 k / expReward M k)) ∧
      (expReward M k = 0 →
        (∀ lam : ℝ, transferRatio M lam k i = 0) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, |lam| < δ →
            lam ∈ curvatureSet M i ∧ minCurvedPayment M lam i = M.cost i - M.cost k)
```

### Expected verdict: **true**

Sources: the module docstring ("companion/variant table"), auditors B, D and E (round 2), with numerics in E (18828 checks).

### Proof

Fix `i, k` as in the hypotheses. Write `U_i(λ) = curvedUtility M λ i`.

**Step 0: `ALG ≤ U_i(0)`.**
- The optimal linear contract has share `α ≥ 0` with `Implements M (linearWage M α) i` and `payoff = ALG`.
- `linearWage M α = curvedWage M α 0` (`curvedWage_zero`), so `α` is in the best-response set at `λ = 0` and `α ≥ α_min`.
- Hence `ALG = R_i − α R_i ≤ R_i − α_min Φ_i(0) = U_i(0)`.

  (`payoff_eq`, `profit_curvedWage`, `minCurvedPayment_eq`, `expTransfer_zero`.)

**Step 1: on a neighbourhood of `0`, `U_i(λ) ≤ CURat M λ`.**
- By P-UBC1, `UBC M λ i k` holds near `0`, so `λ ∈ Λ_i`.
- Then P-EQ2 gives `U_i(λ) ≤ payoff(α_min(λ), λ) ≤ CURat M λ`.

**Part `R_k > 0`.**
- `prop_elasticity_zero` gives `HasDerivAt U_i d 0` with `d = (c_i − c_k)(μ_{i,2} R_k − μ_{k,2} R_i)/(2(R_i − R_k)²)`.
  - `c_i − c_k > 0` and `R_i > R_k > 0` (UBC at `0`, `expTransfer_zero`).
  - `μ_{k,2}/R_k < μ_{i,2}/R_i ⇔ μ_{i,2} R_k − μ_{k,2} R_i > 0`, after multiplying by `R_i R_k > 0`.
  - So in that case `d > 0`.
- **(A) `d > 0`.**
  - `HasDerivAt.tendsto_slope_zero_right` gives `t⁻¹(U_i(t) − U_i(0)) → d` along `𝓝[>] 0`.
  - So eventually the slope is `> 0`, hence `U_i(t) > U_i(0) ≥ ALG`.
  - Combine with Step 1, restricted by `nhdsWithin_le_nhds`: `∀ᶠ t in 𝓝[>] 0, ALG < CURat t`.
- **(B)** Symmetric. `d < 0`; use `tendsto_slope_zero_left` and `t < 0`.
- **(C)** Assume `∀ᶠ λ in 𝓝 0, CURat λ ≤ CURat 0 = ALG` (`CURat_zero`).
  - If the ratios differ, (A) or (B) gives `∀ᶠ λ in 𝓝[>] 0` (resp. `𝓝[<] 0`) `ALG < CURat λ`.
  - Intersect with the hypothesis, restricted to the same one-sided filter.
  - `𝓝[>] 0` is `NeBot`, so `Filter.Eventually.exists` gives a contradiction.
  - Conclude with `lt_trichotomy`.

**Part `R_k = 0`.**
- `Φ_k(λ) = 0` for all `λ` (`expTransfer_eq_zero_iff`), so `ρ_{ki}(λ) = 0` (`transferRatio_of_expReward_eq_zero` does the symmetric case; here it is `0 / Φ_i = 0`, by `zero_div`).
- Near `0`, P-UBC1 and P-UBC2 give `λ ∈ Λ_i` and `P_i(λ) = (c_i − c_k)Φ_i/(Φ_i − 0) = c_i − c_k`, with `Φ_i > 0`.
- Convert `∀ᶠ λ in 𝓝 0` to `∃ δ > 0, ∀ λ, |λ| < δ → …` by `Metric.eventually_nhds_iff` and `Real.dist_eq`, `sub_zero`.

### Lean route

- Prove (A) and (B) as one helper: a `HasDerivAt` at `0` with `d > 0` gives `∀ᶠ t in 𝓝[>] 0, f 0 < f t` (`HasDerivAt.tendsto_slope_zero_right`, `eventually_gt_of_tendsto_gt`, `smul_eq_mul`, `inv_mul_pos`-style arithmetic).
- Its mirror handles `𝓝[<] 0`.

### Dependencies

- `prop_elasticity_zero` (`PropElasticity`);
- P-UBC1 and P-UBC2 (`PropElasticity` preliminaries);
- P-EQ2 (`EqPayment`);
- `DefinitionTests`: `CURat_zero`, `curvedWage_zero`, `expTransfer_zero`, `expTransfer_eq_zero_iff`, `minCurvedPayment_eq`, `isLeast_minCurvedShare`.

### Difficulty

Medium; it rests on `prop_elasticity_zero`.

---

## Missing preliminaries

- **P-SLOPE** `eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d x} (hf : HasDerivAt f d x) (hd : 0 < d) : ∀ᶠ t in 𝓝[>] x, f x < f t`, and its mirror for `d < 0` on `𝓝[<] x`.
- Uses P-UBC1, P-UBC2 (`PropElasticity`) and P-EQ2, P-EQ4 (`EqPayment`).
