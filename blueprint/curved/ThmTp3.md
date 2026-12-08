# Blueprint: `CurvedContracts/Results/ThmTp3.lean` (main.tex Thm 18, monotone implementability under TP₃)

Writer: bpB. Labels `R*`, `P*`, `F*`, `X*` refer to `Sec4Reduction.md` §2. `M1` is compiled ✓ in
`/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpB/CauchyBinet.lean`.

| claim | verdict | difficulty |
|---|---|---|
| `thm_tp3` | TRUE | hard (Cauchy–Binet ✓ done in scratch; needs `prop_phi_h`) |

---

## `thm_tp3`

**Statement.** Let `F` be TP₃ with distinct rows, outcomes sorted by strictly increasing reward,
and `0 = c_1 < ⋯ < c_n`. Then:
1. for every `λ`, `Φ_1(λ) < ⋯ < Φ_n(λ)`;
2. for `k < i < l`, `r_{kil}(λ) = (Φ_l − Φ_i)/(Φ_i − Φ_k)` is monotone in `λ`;
3. `Λ_i = {λ | ∀ k < i < l, r_{kil}(λ) ≤ (c_l − c_i)/(c_i − c_k)}`;
4. each `Λ_i` is closed and equals `{λ | λ ≤ λ̄_i}` (in `EReal`);
5. the implementable set is antitone in `λ`.

```lean
def thm_tp3 : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsTP3Setting M →
    (∀ lam : ℝ, StrictMono (fun i => expTransfer M lam i)) ∧
    (∀ k i l : Fin n, k < i → i < l →
      Monotone (fun lam => (expTransfer M lam l - expTransfer M lam i) /
        (expTransfer M lam i - expTransfer M lam k))) ∧
    (∀ i : Fin n, curvatureSet M i =
      {lam | ∀ k l : Fin n, k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)}) ∧
    (∀ i : Fin n, IsClosed (curvatureSet M i) ∧
      curvatureSet M i = {lam : ℝ | (lam : EReal) ≤ curvatureThreshold M i}) ∧
    Antitone (fun lam => {i | lam ∈ curvatureSet M i})
```

**Expected verdict: TRUE.**
- The module docstring: not flagged.
- B_round1 l.16 and l.246: 1397 exact-rational TP₃ instances, no violation.
- D_round1 l.239: 300 random instances.
- E_round1 l.50 and l.238: "no counterexample"; `Monotone` (not strict) is right.

`IsTP3Setting M = IsSetting M ∧ StrictMono M.reward ∧ IsTP3 M ∧ Injective M.law ∧ StrictMono M.cost`.

### Step 1: `Φ` strictly increasing in the action index

For `i < i'`, `IsTP2` gives `LikelihoodRatioMonotone (law i').weights (law i).weights`
(`DefinitionTests.isTP2_iff`, proved).
1. **MLR ⇒ FOSD (index order)**, new lemma `O4`:
   ```lean
   theorem firstOrderDominates_of_likelihoodRatioMonotone [Fintype O] [LinearOrder O]
       {F G : StdSimplex ℝ O} (h : LikelihoodRatioMonotone F.weights G.weights) :
       FirstOrderDominates F.weights G.weights
   ```
   Proof: fix the tail `T = {j ≥ k}` and its complement `Tᶜ = {j < k}`.
   - For `j ∈ Tᶜ`, `j' ∈ T` (so `j < j'`): `F_j G_{j'} ≤ F_{j'} G_j`.
   - Sum over the product: `F(Tᶜ) G(T) ≤ F(T) G(Tᶜ)` (`Finset.sum_mul_sum`, `Finset.sum_le_sum`).
   - With `F(Tᶜ) = 1 − F(T)` and `G(Tᶜ) = 1 − G(T)` this is `G(T) ≤ F(T)`.
2. **Strict tail.** The laws differ (`Injective M.law`), so some tail is strict:
   - if all tails were equal, the weights would be equal (`w_k = T_k − T_{k+1}`, with the top
     tail a singleton);
   - the strict tail is not at `k = 0`, since both total tails are `1`.
3. **Strict expectation**, new lemma `O5`:
   ```lean
   theorem sum_mul_lt_of_firstOrderDominates [Fintype O] [LinearOrder O] {f g t : O → ℝ}
       (hfg : FirstOrderDominates f g) (h0 : ∀ o, 0 ≤ t o) (ht : StrictMono t)
       {k : O} (hk : ∑ j with k ≤ j, g j < ∑ j with k ≤ j, f j) (hbot : ¬ IsBot k) :
       ∑ o, g o * t o < ∑ o, f o * t o
   ```
   ε-trick on Stage B `Proposition3.sum_mul_le_of_firstOrderDominates` (nonnegative monotone `t`):
   - Let `k⁻` be the predecessor of `k` and `ε := t k − t k⁻ > 0`.
   - `t' := t − ε·1[k ≤ ·]` is still nonnegative and monotone. For `j ≥ k`, `t j − ε ≥ t k⁻ ≥ 0`.
   - `E_f t − E_g t = (E_f t' − E_g t') + ε (F_k − G_k) > 0`.

   For `O = Fin m`: `k⁻ = k − 1` (`k ≠ 0`); use `Fin.pred` or a general `Order.pred`.
4. Apply with `t_j = φ_λ(x_j)`: nonnegative (rewards `≥ 0`), and strictly increasing in `j`
   (`StrictMono M.reward` composed with `curvedTransform_strictMono`).

### Step 2: `r_{kil}` is monotone (Cauchy–Binet)

Fix `k < i < l` and `λ < λ'` (the case `λ = λ'` is trivial). Write `a_r = Φ_r(λ)`,
`b_r = Φ_r(λ')`. By step 1, `a_i − a_k > 0` and `b_i − b_k > 0`. Then
`r(λ) ≤ r(λ')` ⟺ `(a_l − a_i)(b_i − b_k) ≤ (b_l − b_i)(a_i − a_k)` (`div_le_div_iff₀`). That is
⟺ `Δ := (a_i − a_k)(b_l − b_k) − (a_l − a_k)(b_i − b_k) ≥ 0` (ring identity).

- **`Δ = det (A * B)`** (`Matrix.det_fin_three` + `ring`, after evaluating `A * B` with row sums `1`):
  - `A : Matrix (Fin 3) (Fin m) ℝ := fun r j => F (![k, i, l] r) j`, the three law rows;
  - `B : Matrix (Fin m) (Fin 3) ℝ := fun j => ![1, φ_λ(x_j), φ_{λ'}(x_j)]`;
  - `A * B` has rows `(1, a_r, b_r)`.
- **Cauchy–Binet positivity (`M1`, ✓ compiled).**
  ```lean
  theorem det_mul_nonneg_of_minors {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
      (A : Matrix (Fin p) ι ℝ) (B : Matrix ι (Fin p) ℝ)
      (hA : ∀ s : Fin p → ι, StrictMono s → 0 ≤ (A.submatrix id s).det)
      (hB : ∀ s : Fin p → ι, StrictMono s → 0 ≤ (B.submatrix s id).det) :
      0 ≤ (A * B).det
  ```
  **Mathlib has no Cauchy–Binet** (`grep -ri binet` finds only the golden-ratio and
  cross-product docstrings). `Matrix.IsTotallyNonneg` exists
  (`Mathlib/LinearAlgebra/Matrix/Determinant/TotallyNonneg.lean`), but only for square matrices,
  with no product lemma.

  I compiled an **explicit-sum, sorting-free route**:
  - (i) `det_mul_eq_sum`: `det(AB) = ∑_{f : n → ι} (∏_c B (f c) c) · det(A.submatrix id f)`.
    This is the first `calc` step of Mathlib's `det_mul` proof, made rectangular
    (`det_apply'`, `mul_apply`, `prod_univ_sum`, `Finset.sum_comm`).
  - (ii) **symmetrized Cauchy–Binet** `card_perm_mul_det_mul`:
    `|Sₙ| · det(AB) = ∑_{f : n → ι} det(A.submatrix id f) · det(B.submatrix f id)`.
    Average (i) over reindexings `f ↦ f ∘ π` (`Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl ι))`),
    then use `Matrix.det_permute'` (`det(A_{f∘π}) = sign π · det A_f`) and `det_apply'` for `B_f`.
  - (iii) `det_submatrix_mul_nonneg`: every term `det A_f · det B_f ≥ 0`.
    - If `f` is injective, sort it: `σ := Tuple.sort f`, so `f ∘ σ` is monotone
      (`Tuple.monotone_sort`) and hence strictly monotone. Then
      `det A_f · det B_f = (sign σ)² · det A_{f∘σ} · det B_{f∘σ}` (`det_permute'`, `det_permute`).
    - If `f` is not injective: `Matrix.det_zero_of_column_eq`.
  - (iv) divide by `|Sₙ| > 0`.

  About 90 lines in total, no `sorry`.
- **`A`'s minors.** For `s : Fin 3 → Fin m` strictly increasing, `A.submatrix id s` is the
  submatrix of `lawMatrix M` with rows `![k, i, l]` (strictly increasing) and columns `s`. TP₃
  (`(hTP3).2`) applies with `OrderEmbedding.ofStrictMono`.
- **`B`'s minors.** For `j₁ < j₂ < j₃`, write `u = φ_λ ∘ x` and `v = φ_{λ'} ∘ x`. `det_fin_three`
  gives `det = (u₂ − u₁)(v₃ − v₁) − (u₃ − u₁)(v₂ − v₁)`.
  - By `P1` (✓), `u_q − u₁ = e^{λx₁} φ_λ(d_q)`, with `d_q = x_{j_q} − x_{j₁} > 0`, `d₂ < d₃`.
    The same holds for `v` with `λ'`.
  - So `det = e^{(λ+λ')x₁} [φ_λ(d₂)φ_{λ'}(d₃) − φ_λ(d₃)φ_{λ'}(d₂)]`.
  - That is `≥ 0` ⟺ `φ_{λ'}(d₂)/φ_{λ'}(d₃) ≤ φ_λ(d₂)/φ_λ(d₃)` (all factors `> 0`,
    `curvedTransform_pos`).
  - This is exactly **`prop_phi_h`** (PropPhi): `λ ↦ φ_λ(y)/φ_λ(y')` is strictly decreasing for
    `0 < y < y'`.
  - This is main.tex's "`φ_{λ'} ∘ φ_λ^{-1}` convex". It holds for every `x₁ ≥ 0`, including
    `x₁ = 0`, so no continuity argument at `λ = 0` is needed.

### Step 3: the description of `Λ_i`

This is `R18` (`mem_curvatureSet_iff_pairwise`), with `hΦ` from step 1 and `hc : StrictMono M.cost`.

### Step 4: closed and a down-set; the `EReal` form

- **Closed.** Each `{λ | r_{kil}(λ) ≤ C}` is closed (`isClosed_le`):
  - `r_{kil}` is continuous: `F6` `continuous_expTransfer_lam`, and the denominator is never `0`
    (step 1), so `Continuous.div`.
  - Then a finite intersection (`isClosed_iInter`, or `Set.setOf_forall`).
- **Down-set.** Each `r_{kil}` is monotone (step 2), so `λ ≤ λ'` and `λ' ∈ Λ_i` give `λ ∈ Λ_i`.
- **`EReal` form.** Let `T := curvatureThreshold M i`. Case analysis:
  - **`Λ_i = ∅`:** `T = ⊥` (`curvatureThreshold_eq_bot_iff`), and `↑λ ≤ ⊥` is false.
  - **`Λ_i` nonempty, not bounded above:** being a down-set, it is `univ`. `T = ⊤`
    (`curvatureThreshold_eq_top_of_eq_univ`).
  - **Nonempty and bounded above:** `T = ↑(sSup Λ_i)` (`curvatureThreshold_coe`). Being closed,
    `sSup Λ_i ∈ Λ_i` (`IsClosed.csSup_mem`); being a down-set, `Λ_i = Iic (sSup Λ_i)`. Then
    `EReal.coe_le_coe_iff`.

  All three lemmas are proved in DefinitionTests.

### Step 5: antitone

Immediate from the down-set property.

**Dependencies:**
- `R18`, `P1` ✓, `F6` ✓ (`analyticAt_expTransfer` ⇒ continuity), `M1` ✓;
- new `O4`, `O5`;
- DefinitionTests `isTP2_iff`, `curvatureThreshold_eq_bot_iff`,
  `curvatureThreshold_eq_top_of_eq_univ`, `curvatureThreshold_coe`;
- Stage B `Proposition3.sum_mul_le_of_firstOrderDominates`;
- **`prop_phi_h`** (PropPhi).

`thm_tp3` is used by `cor_candidates` (CorCandidates, other writer).

**Difficulty:** hard, but de-risked: Cauchy–Binet (`M1`) is done. The rest is step 1 (MLR ⇒ FOSD,
strict) and the `B`-minor computation. The main external risk is `prop_phi_h`.
