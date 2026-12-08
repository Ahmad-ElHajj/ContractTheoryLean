# Blueprint: `CurvedContracts/Results/TpExamples.lean` (main.tex §5.2, opening paragraph)

Writer: bpB. The matrix lemmas `M1`–`M4` are listed here and in `ThmTp3.md`. `M1` is compiled ✓
in `/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpB/CauchyBinet.lean`.

| claim | verdict | difficulty |
|---|---|---|
| `tp_exponential_family` | TRUE | hard (total positivity of `e^{θσ}`) |
| `tp3_deterministic` | TRUE | easy–medium |

---

## `tp_exponential_family`

**Statement.** Suppose `F_{ij} = b_j e^{θ_i s_j}/Z_i` with `b ≥ 0` and `θ`, `s` strictly
increasing. Then every ordered minor of every order of the law matrix is nonnegative.

```lean
def tp_exponential_family : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)) (b s : Fin m → ℝ) (θ : Fin n → ℝ),
    (∀ j, 0 ≤ b j) → StrictMono θ → StrictMono s →
    (∀ i j, (M.law i).weights j =
      b j * Real.exp (θ i * s j) / ∑ j' : Fin m, b j' * Real.exp (θ i * s j')) →
      ∀ p : ℕ, MinorsNonneg p (lawMatrix M)
```

**Expected verdict: TRUE.**
- The module docstring.
- D_round2 l.75 and E_round2 l.142: true; the strict hypotheses are weaker than the round-1
  hypotheses.
- B_round2 l.177: proof via "generalized Vandermonde `det[(e^{s_j})^{θ_i}] > 0`, scaled by
  `b_j ≥ 0` and `1/Z_i > 0`".

**Proof.**
1. **`Z_i > 0`.** `Z_i := ∑_j b_j e^{θ_i s_j} ≥ 0`. If `Z_i = 0`, every weight is `x/0 = 0`,
   contradicting `(M.law i).total_of_fintype` (sum `= 1`). Hence `Z_i > 0`. This uses `n ≥ 1`
   rows only when a row is mentioned; with `n = 0` there are no rows.
2. **Factorization of a minor.** Fix `p`, `r : Fin p ↪o Fin n`, `c : Fin p ↪o Fin m`. Then
   `(lawMatrix M).submatrix r c = D₁ * K * D₂`, where:
   - `D₁ = diagonal (fun a => 1/Z_{r a})`;
   - `K a d = e^{θ_{r a} s_{c d}}`;
   - `D₂ = diagonal (fun d => b_{c d})`.

   So `det = (∏ 1/Z)(∏ b) det K` (`Matrix.det_mul`, `Matrix.det_diagonal`). The first two factors
   are `≥ 0` (`Finset.prod_nonneg`).
3. **`det K > 0`**, by lemma `M2` with `θ' = θ ∘ r` and `σ = s ∘ c` (both strictly increasing).

**`M2` (total positivity of the exponential kernel).**

```lean
theorem det_exp_kernel_pos {p : ℕ} {θ σ : Fin p → ℝ} (hθ : StrictMono θ) (hσ : StrictMono σ) :
    0 < (Matrix.of fun a d : Fin p => Real.exp (θ a * σ d)).det
```

Proof by **zero counting + connectedness + Vandermonde**. This avoids an induction on Laplace
expansions.
- (a) **`det ≠ 0`.** If `det K = 0`, there is `γ ≠ 0` with `∑_a γ_a e^{θ_a σ_d} = 0` for every
  `d` (`Matrix.exists_vecMul_eq_zero_iff`). Then `g(t) = ∑_a γ_a e^{θ_a t}` has `p` distinct
  zeros `σ_0 < … < σ_{p−1}`. This contradicts lemma `M3` (a nonzero exponential sum with `p`
  distinct exponents has at most `p − 1` distinct real zeros).
- (b) **Connectedness.** `S := {(θ, σ) | StrictMono θ ∧ StrictMono σ} ⊆ (Fin p → ℝ) × (Fin p → ℝ)`
  is convex, hence preconnected (`Convex.isPreconnected`). A convex combination of strictly
  increasing tuples is strictly increasing.
  - `det K(θ, σ)` is continuous (`Continuous.matrix_det`, `continuous_exp`).
  - By (a) it is nonzero on `S`.
  - The image is a preconnected subset of `ℝ ∖ {0}`, so it lies in `(0, ∞)` or in `(−∞, 0)`
    (`IsPreconnected.image`, then `IsPreconnected.subset_or_subset` / an IVT argument).
- (c) **Base point.** `θ₀ a = a` (as reals) gives `K = Matrix.of fun a d => (e^{σ d})^(a : ℕ)`,
  the transpose of `Matrix.vandermonde (fun d => e^{σ d})`.
  - `Matrix.det_vandermonde`: `det = ∏_{d < d'} (e^{σ d'} − e^{σ d}) > 0`.
  - Use `Matrix.det_transpose` and `Real.exp_nat_mul`/`Real.exp_mul` for `e^{a σ} = (e^σ)^a`.
- So `det K > 0` on all of `S`.

**`M3` (distinct-zero bound; shared with the deferred `D1` in `ThmFinite.md`, but simpler: no
multiplicity).**

```lean
theorem expSum_card_zeros_lt {p : ℕ} {θ : Fin p → ℝ} (hθ : Function.Injective θ)
    {γ : Fin p → ℝ} (hγ : γ ≠ 0) {Z : Finset ℝ}
    (hZ : ∀ t ∈ Z, ∑ a, γ a * Real.exp (θ a * t) = 0) : Z.card < p
```

Proof by induction on `p`.
- Multiply by `e^{−θ_0 t}`. The zeros are unchanged, the `a = 0` term becomes the constant `γ_0`,
  and the derivative is an exponential sum over `a ≠ 0` with coefficients `γ_a(θ_a − θ_0)`.
- **Rolle** (`exists_hasDerivAt_eq_zero` on consecutive zeros of the sorted `Z`,
  `Finset.orderEmbOfFin`) gives `≥ |Z| − 1` distinct zeros of the derivative.
- If all the new coefficients vanish, then `γ_a = 0` for `a ≠ 0` and `g = γ_0 e^{θ_0 t}` has no
  zero, so `|Z| = 0 < p`.
- Otherwise the induction hypothesis on `p − 1` terms gives `|Z| − 1 < p − 1`.
- Reindex `Fin (p+1) ∖ {0}` as `Fin p` (`Fin.succ`), and use `Fin.cons` to state the induction.

**Dependencies:** `M2`, `M3` (new). The latter is shared in spirit with `prop_orders_c` /
`thm_finite` (deferred), which need the multiplicity version.

**Difficulty:** hard. `M3` needs the Rolle induction with sorting. `M2` needs connectedness and
Vandermonde.

**Risk.** The orchestrator may prefer to defer this claim together with `thm_finite`, because
`M3` is half of the Descartes machinery. `thm_tp3` does **not** need `M2` or `M3` (see `ThmTp3.md`).

---

## `tp3_deterministic`

```lean
def tp3_deterministic : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)) (y : Fin n → ℝ),
    StrictMono M.reward → IsDeterministic M y → StrictMono y → IsTP3 M
```

**Expected verdict: TRUE.**
- The module docstring.
- D_round2 l.76: "weaker than before".
- B_round2 l.178: "the rows are point masses at outcomes increasing in `i`; minors are 0 or 1".

**Proof.**
1. **Point masses.** For each `a`, define `σ a : Fin m` as an outcome with
   `(M.law a).weights (σ a) ≠ 0`. It exists because the total is `1` (`Finset.exists_ne_zero_of_sum_ne_zero`).
   - `IsDeterministic` gives `M.reward (σ a) = y a`.
   - For `j ≠ σ a` with nonzero weight, `M.reward j = y a = M.reward (σ a)`, so `j = σ a`
     (`StrictMono.injective`). Hence `weights j = 0` for `j ≠ σ a`.
   - And `weights (σ a) = 1` (total).
   - So `lawMatrix M a j = if j = σ a then 1 else 0`.
2. **`σ` strictly increasing.** `a < a'` gives `y a < y a'`, i.e.
   `reward (σ a) < reward (σ a')`, hence `σ a < σ a'` (`StrictMono.lt_iff_lt` for `reward`).
3. **Every ordered minor is `0` or `1`** (lemma `M4`, any order `p`; then specialize to `p = 2, 3`).

```lean
theorem det_submatrix_nonneg_of_single {p n m : ℕ} (σ : Fin n → Fin m) (hσ : StrictMono σ)
    (r : Fin p ↪o Fin n) (s : Fin p ↪o Fin m) :
    0 ≤ ((Matrix.of fun a j => if j = σ a then (1 : ℝ) else 0).submatrix r s).det
```

Proof:
- `Matrix.det_apply`: `det = ∑_π sign π ∏_d E (π d) d`, with `E a d = [s d = σ (r a)]`.
- A nonzero product forces `s d = σ (r (π d))` for all `d`. Both `s` and `σ ∘ r` are strictly
  increasing, so `π` is strictly increasing. A strictly increasing permutation of `Fin p` is
  `1`: `Fin.strictMono_unique`, or `OrderIso` uniqueness via `StrictMono.orderIsoOfSurjective`.
- So `det = ∏_d E d d ∈ {0, 1}` (`Finset.sum_eq_single`).

Alternative for `p = 2, 3` only: `Matrix.det_fin_two`/`det_fin_three` and case analysis on the
0/1 entries using strict monotonicity. This is more brute-force.

4. `IsTP3 M = MinorsNonneg 2 ∧ MinorsNonneg 3`: apply `M4` twice.

**Dependencies:** `M4` (new); `StrictMono.injective`. **Difficulty:** easy–medium.
