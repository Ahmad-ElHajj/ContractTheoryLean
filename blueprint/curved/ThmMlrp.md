# Blueprint: `CurvedContracts/Results/ThmMlrp.lean` (main.tex Thm 26, §6)

Writer: bpC.

---

## `thm_mlrp`

### Statement

Under MLRP (index-ordered TP₂) with distinct rows, strictly increasing rewards and `IsSetting`:
- for `k < i`, the ratio `ρ_{ki}(λ) = Φ_k(λ)/Φ_i(λ)` is antitone in `λ` on all of `ℝ`;
- for every `i`, `P_i` is antitone and `U_i` is monotone on `Λ_i`.

```lean
def thm_mlrp : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsTP2Setting M →
    (∀ k i : Fin n, k < i → Antitone (fun lam => transferRatio M lam k i)) ∧
    ∀ i : Fin n,
      AntitoneOn (fun lam => minCurvedPayment M lam i) (curvatureSet M i) ∧
        MonotoneOn (fun lam => curvedUtility M lam i) (curvatureSet M i)
```

### Expected verdict: **true**

- Not flagged.
- B: 600 TP₂ instances, no violation. D: 300 instances, including disconnected `Λ_i`.
- E: under A1, the TP₂ ordering forces costs increasing in the index, which is what makes the monotonicity of `P_i` work.

### Proof

Notation: `F_a = (M.law a).weights`, `x_j = M.reward j`, `φ = curvedTransform`.

**Step 1: Binet–Cauchy for 2×2 minors (✓ `binet_cauchy_two_nonneg`).** Let `p, q, g, h : ι → ℝ` on a finite linear order, such that
- `p_j q_{j'} − p_{j'} q_j ≥ 0` for `j < j'`, and
- `g_j h_{j'} − g_{j'} h_j ≥ 0` for `j < j'`.

Then `(Σ p g)(Σ q h) − (Σ p h)(Σ q g) ≥ 0`.

Proof: `2 × LHS = Σ_{j,j'} (p_j q_{j'} − p_{j'} q_j)(g_j h_{j'} − g_{j'} h_j)` (swap the summation variables in half the sum). Each term is `≥ 0`:
- `j < j'`: both factors are `≥ 0`;
- `j > j'`: both factors are `≤ 0`;
- `j = j'`: the term is `0`.

For strictness: if moreover some `j₀ < j₀'` has both factors `> 0`, then LHS `> 0` (`Finset.sum_pos'`, P-BC-strict).

**Step 2: the kernel `(j, λ) ↦ φ_λ(x_j)` is TP₂.** For `0 ≤ a < b` and `λ < λ'`:

  `φ_λ(a) φ_{λ'}(b) − φ_{λ'}(a) φ_λ(b) ≥ 0`,

strictly if `a > 0`.
- For `a > 0`, this is `prop_phi_h` (`PropPhi`: `l ↦ φ_l(a)/φ_l(b)` is `StrictAnti`), cross-multiplied with `φ > 0` (`curvedTransform_pos`).
- For `a = 0`, both terms vanish (`curvedTransform_zero_right`).

This is P-KER.

**Step 3: `Φ` is strictly increasing in the action index, for every `λ` (P-TP2-MONO).** Let `k < i`.
- Take `p = F_k`, `q = F_i`, `g ≡ 1`, `h = φ_λ(x)`. Step 1's LHS is `Φ_i(λ) − Φ_k(λ)` (rows sum to 1).
  - `p, q` satisfy the hypothesis by TP₂: `isTP2_iff` gives `LikelihoodRatioMonotone F_i F_k`, i.e. `F_k j · F_i j' ≥ F_k j' · F_i j`.
  - `g, h` satisfy it because `φ_λ(x)` is strictly increasing (`curvedTransform_strictMono` ∘ `StrictMono M.reward`).
- **Strictness.** Suppose all minors `m(j,j') = F_kj F_ij' − F_kj' F_ij` with `j < j'` vanish. Then they vanish for all pairs (antisymmetry). Summing over `j'` gives `F_kj = F_ij` (row sums 1), so the rows are equal, contradicting `Function.Injective M.law` (`StdSimplex.ext`, `Finsupp.ext`). So some minor is `> 0`, and `h_{j'} − h_j > 0` there. P-BC-strict gives `Φ_k(λ) < Φ_i(λ)`.

  Consequences: `Φ_i(λ) > Φ_k(λ) ≥ 0` (`expTransfer_nonneg`), so `Φ_i(λ) > 0` for `i > 0`, and `ρ_{ki}` is not junk.
- At `λ = 0`: `R_k < R_i` (`expTransfer_zero`), so **`c_k < c_i`** by A1 (`cost_lt_iff`).

**Step 4: `ρ_{ki}` is antitone (first conjunct).** Let `k < i` and `λ ≤ λ'`; the case `λ = λ'` is trivial.
- Take `p = F_k`, `q = F_i`, `g = φ_λ(x)`, `h = φ_{λ'}(x)`. Step 2 gives the kernel hypothesis (rewards are `≥ 0` and strictly increasing).
- Step 1 gives `Φ_k(λ) Φ_i(λ') ≥ Φ_k(λ') Φ_i(λ)`.
- Dividing by `Φ_i(λ) Φ_i(λ') > 0` (Step 3) gives `ρ_{ki}(λ') ≤ ρ_{ki}(λ)`.

**Step 5: `P_i` is antitone on `Λ_i`.** Let `λ ≤ λ'` in `Λ_i`. By `eq_payment` (`EqPayment`), `P_i(μ) = max (⨆_{k : Φ_k(μ) < Φ_i(μ)} g_μ(k)) 0` with `g_μ(k) = (c_i − c_k)/(1 − ρ_{ki}(μ))`. Show `P_i(λ') ≤ P_i(λ)` with `max_iSup_le_iff` (P-MAX):
- `0 ≤ P_i(λ)`.
- For `k` with `Φ_k(λ') < Φ_i(λ')`:
  - `k < i`, since `k ≥ i` would give `Φ_k ≥ Φ_i` by Step 3;
  - so `Φ_k(λ) < Φ_i(λ)` (Step 3);
  - `0 < 1 − ρ(λ) ≤ 1 − ρ(λ')` (Step 4) and `c_i − c_k > 0` (Step 3), so `g_{λ'}(k) ≤ g_λ(k) ≤ P_i(λ)` (`div_le_div_of_nonneg_left`, then `le_max_of_le_left (le_ciSup …)`).

  The index sets are different subtypes; working through `max_iSup_le_iff` avoids rewriting them.

**Step 6.** `U_i = R_i − P_i` is monotone on `Λ_i`.

### Lean route

- Statement shape: `refine ⟨fun k i hki λ λ' hλ => ?_, fun i => ⟨fun λ hλ λ' hλ' hle => ?_, …⟩⟩`.
- Step 1: ✓ compiled (`binet_cauchy_two_nonneg`, `Finset.sum_mul_sum`, `Finset.sum_comm`, `Finset.sum_nonneg`). Add the strict version.
- To write `Φ` as a sum, unfold `expTransfer`, `Model.payment`, `expectedUtility` (`∑ j, (M.law a).weights j * u j`).
- Row sums: `(M.law a).total_of_fintype` (used in `DefinitionTests.mgf_pos`).

### Dependencies

- `eq_payment` (`EqPayment`).
- `prop_phi_h` (`PropPhi`). Only the `StrictAnti` conjunct is needed, and only its non-strict form here; `CorTwo` uses the strict form.
- `DefinitionTests`: `isTP2_iff`, `curvedTransform_strictMono`, `curvedTransform_pos`, `curvedTransform_zero_right`, `expTransfer_nonneg`, `expTransfer_zero`.
- Prelims: `cost_lt_iff`, `IsSetting.noDominatedActions`.

### Difficulty

Medium. Step 1 is done (✓). The strict version and Step 3's "distinct rows ⇒ some positive minor" take most of the work.

---

## Missing preliminaries

- ✓ **P-BC** `binet_cauchy_two_nonneg {ι} [Fintype ι] [LinearOrder ι] (p q g h : ι → ℝ) (hpq : ∀ j j', j < j' → 0 ≤ p j * q j' - p j' * q j) (hgh : ∀ j j', j < j' → 0 ≤ g j * h j' - g j' * h j) : 0 ≤ (∑ j, p j * g j) * (∑ j, q j * h j) - (∑ j, p j * h j) * (∑ j, q j * g j)`.
- **P-BC-strict** As P-BC, plus `∃ j₀ j₀', j₀ < j₀' ∧ 0 < p j₀ * q j₀' - p j₀' * q j₀ ∧ 0 < g j₀ * h j₀' - g j₀' * h j₀`, concluding `0 <`.
- **P-KER** `curvedTransform_kernel {a b λ λ' : ℝ} (ha : 0 ≤ a) (hab : a < b) (hl : λ ≤ λ') : curvedTransform λ' a * curvedTransform λ b ≤ curvedTransform λ a * curvedTransform λ' b`, strict if `0 < a` and `λ < λ'`. From `prop_phi_h`, or directly from `PropPhi`'s proposed `strictAnti_curvedTransform_ratio`.
- **P-TP2-MONO** `expTransfer_strictMono_of_isTP2 {n m} {M : Model (Fin n) (Fin m)} (hr : ∀ j, 0 ≤ M.reward j) (hx : StrictMono M.reward) (h2 : IsTP2 M) (hinj : Function.Injective M.law) (λ : ℝ) : StrictMono (fun i => expTransfer M λ i)`. It is also the first conjunct of `thm_tp3` under TP₂ only. Used by `CorTwo` and `CorCandidates`.
- **P-TP2-TOP** `weights_last_lt_of_isTP2 (h2 : IsTP2 M) (hinj : Function.Injective M.law) {k i} (hki : k < i) (hpos : 0 < (M.law i).weights (Fin.last m)) : (M.law k).weights (Fin.last m) < (M.law i).weights (Fin.last m)`, together with `θ := F_km/F_im` and `∀ j, θ * F_ij ≤ F_kj`.
  - Proof: TP₂ with `j' = last` gives `F_kj F_im ≥ F_km F_ij`. Summing over `j` gives `F_im ≥ F_km`. If equality held, then `F_kj ≥ F_ij` for all `j` with equal sums, so the rows would be equal.
  - `hpos` is needed: if `F_im = 0` the inequality is not strict.
  - Used by `CorTwo` and `CorCandidates`.
