# Blueprint: `CurvedContracts/Results/ThmDet.lean` (main.tex Thm 17, deterministic outcomes)

Writer: bpB. Labels `R*`, `P*`, `F*` refer to `Sec4Reduction.md` §2.

| claim | verdict | difficulty |
|---|---|---|
| `thm_det` | TRUE | medium–hard |
| `thm_det_equal_spacing` | TRUE | easy |
| `thm_det_a` | TRUE (from `thm_det`) | easy |
| `thm_det_b` | TRUE (from `thm_det`) | easy |
| `thm_det_c` | TRUE | medium–hard (needs `prop_phi_h`) |
| `thm_det_d` | TRUE (from `thm_det`, `thm_det_c`) | medium |

**Common setting.** `IsDetSetting M y` means all of:
- `IsSetting M`;
- `IsDeterministic M y`: weights nonzero only at outcomes with reward `y a`;
- `StrictMono y`;
- `StrictMono M.cost`.

Actions are `Fin (n+1)`. Basic consequences (shared prelims `F7`):
- `Φ_a(λ) = φ_λ(y_a)` and `R_a = y_a`.
- `y_a ≥ 0`: some weight is positive, and rewards are `≥ 0`.
- Hence `0 ≤ y_0 < y_1 < … < y_n` and `y_i > 0` for `i > 0`.
- `c_0 = 0`. A3 gives some `z` with `c_z = 0`. If `z > 0`, then `c_0 < c_z = 0 ≤ c_0`, a
  contradiction. So `c_0 = 0 < c_1 < … < c_n`.
- `Φ` is strictly increasing in the index for every `λ` (`curvedTransform_strictMono`). So `R18`
  and `R19` apply.

**Two identities used throughout.** For `k < i < l`, write `d₁ = y_l − y_i > 0` and
`d₂ = y_i − y_k > 0`. Then:
- `φ_λ(y_l) − φ_λ(y_i) = e^{λ y_i} φ_λ(d₁)` (`P1` with `s = y_i`);
- `φ_λ(y_i) − φ_λ(y_k) = e^{λ y_i} φ_{−λ}(d₂)` (`P1` with `y = −d₂`, `s = y_i`, then `P2`).

Both `P1` and `P2` are compiled ✓. Hence the ratio
`r_{kil}(λ) = (Φ_l − Φ_i)/(Φ_i − Φ_k) = φ_λ(d₁)/φ_{−λ}(d₂) =: ρ(λ)`, which is the left-hand
side of eq. (2).

**Lemma `ρ` (shared by `thm_det`, `thm_det_equal_spacing`).**
- (a) `ρ` is continuous (`P7`/`continuous_curvedTransform_lam`) and positive (`curvedTransform_pos`).
- (b) `ρ` is strictly increasing. The numerator is strictly increasing in `λ` (`P4`). The
  denominator `λ ↦ φ_{−λ}(d₂)` is strictly decreasing (`P4` composed with `neg`) and positive.
- (c) `ρ → 0` at `−∞` and `ρ → +∞` at `+∞`. The numerator tends to `0`/`+∞` and the denominator
  to `+∞`/`0⁺` (`P11`).
- (d) Hence for every `C > 0` there is a unique `λ` with `ρ(λ) = C`.
  - Existence: `log ∘ ρ` is continuous with limits `atBot`/`atTop`, so it is surjective
    (`Continuous.surjective`), and `log ρ(λ) = log C`. Alternatively, the IVT on a bracketing
    interval.
  - Uniqueness: (b).
- (e) `ρ(λ) ≤ C ↔ λ ≤ λ_C` (strict monotonicity).

---

## `thm_det`

```lean
def thm_det : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      curvatureSet M 0 = Set.univ ∧ curvatureSet M (Fin.last n) = Set.univ ∧
      ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
        (∀ k l : Fin (n + 1), k < i → i < l → ∃! lam : ℝ,
          curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
            (M.cost l - M.cost i) / (M.cost i - M.cost k)) ∧
        ∃ lbar : ℝ, curvatureSet M i = Set.Iic lbar ∧
          IsLeast {lam | ∃ k l : Fin (n + 1), k < i ∧ i < l ∧
            curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
              (M.cost l - M.cost i) / (M.cost i - M.cost k)} lbar
```

**Expected verdict: TRUE.** Sources: the module docstring; D_round1 l.238 (300 random instances,
0 violations); E_round1 l.247.

**Proof.**
1. **`Λ_0 = ℝ`.** At `α = 0` action `0` has cost `0 ≤ c_k`. Same as `prop_carry_f` part 1.
2. **`Λ_n = ℝ`.** For every `λ`, `Φ_n` is the strict maximum, so `prop_carry_f` part 2 (the tie
   clause is vacuous), or the same `atTop` argument.
3. **Uniqueness of `λ_{kil}`.** Lemma `ρ` (d) with `C = (c_l − c_i)/(c_i − c_k) > 0`.
4. **`Λ_i = Iic lbar`.** By `R18`, `λ ∈ Λ_i ⇔ ∀ k < i < l, r_{kil}(λ) ≤ C_{kil} ⇔ ∀ k < i < l, λ ≤ λ_{kil}`
   (lemma `ρ` (e)).
   - Let `lbar := min` over the finite nonempty set of pairs (`k = 0`, `l = last`). Use
     `Finset.inf'` on `univ.filter (fun p : Fin _ × Fin _ => p.1 < i ∧ i < p.2)` of `λ_{kil}`,
     with `λ_{kil}` chosen by `Classical.choose` from step 3.
   - Then `Λ_i = Iic lbar`.
5. **`IsLeast`.** The solution set equals `{λ_{kil} | k < i < l}`, by uniqueness. `lbar` is in it
   (`Finset.exists_mem_eq_inf'`) and is below every element (`Finset.inf'_le`).

**Dependencies:**
- `R18`;
- `P1` ✓, `P2` ✓, `P4`, `P7` ✓, `P11`, `F7`;
- `prop_carry_f` (PropCarry), for the endpoints;
- `prop_phi_d` (PropPhi) for `P4`/`P11` if not proved in Prelims.

**Difficulty:** medium–hard (lemma `ρ` (c)–(d) limits, finite minimum bookkeeping).

---

## `thm_det_equal_spacing`

```lean
def thm_det_equal_spacing : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ k i l : Fin (n + 1), k < i → i < l → ∀ d : ℝ,
      y l - y i = d → y i - y k = d → ∀ lam : ℝ,
        (curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
            (M.cost l - M.cost i) / (M.cost i - M.cost k) ↔
          lam = 1 / d * Real.log ((M.cost l - M.cost i) / (M.cost i - M.cost k)))
```

**Expected verdict: TRUE.** Source: the module docstring.

**Proof.** `d > 0`.
1. **Key identity:** `φ_λ(d)/φ_{−λ}(d) = e^{λ d}` for all `λ`.
   - `λ = 0`: `d/d = 1`.
   - `λ ≠ 0`: `(e^{λd} − 1)/λ · (−λ)/(e^{−λd} − 1) = e^{λd}`, since `e^{−λd} − 1 = −(e^{λd} − 1)e^{−λd}`.
     `field_simp` with `Real.exp_neg` and `e^{λd} ≠ 1` (`Real.exp_eq_one_iff`, `λd ≠ 0`).
2. Then `e^{λd} = C ↔ λd = log C` (`C > 0`: `Real.exp_eq_iff_eq_log` or `Real.log_exp` +
   `Real.exp_log`), `↔ λ = (1/d) log C`.

**Dependencies:** `curvedTransform_of_ne` (DefinitionTests). **Difficulty:** easy.

---

## `thm_det_a`

```lean
def thm_det_a : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      (∃ L : ℝ, ∀ lam ≤ L, ∀ i, lam ∈ curvatureSet M i) ∧
      Antitone (fun lam => {i | lam ∈ curvatureSet M i}) ∧
      ∃ L : ℝ, ∀ lam ≥ L, {i | lam ∈ curvatureSet M i} = {0, Fin.last n}
```

**Expected verdict: TRUE.** Sources: the module docstring; B_round2 l.198 (weak monotonicity is
correct).

**Proof.** From `thm_det`, each `Λ_i` is `univ` (for `i = 0`, last) or `Iic lbar_i` (interior).
1. `L := min` of the interior `lbar_i`, or `0` if there are none (`Finset.inf'` or a `⨅` over a
   finite set). Then `λ ≤ L` lies in every `Λ_i`.
2. Each `Λ_i` is a down-set, so for `λ ≤ λ'`: `λ' ∈ Λ_i → λ ∈ Λ_i` (`Set.mem_Iic`, `le_trans`).
   `Antitone` on `Set (Fin _)` is `⊆`.
3. `L := 1 + max` of the interior `lbar_i` (or `0`). For `λ ≥ L`, interior `i ∉ Λ_i`; `0` and
   last are always in. Set extensionality with `Fin` case analysis (`i = 0`, `i = last`, else
   interior).
   - Degenerate case `n = 0`: `0 = last`, and `{0, 0} = {0} = univ`.

**Dependencies:** `thm_det`. **Difficulty:** easy.

---

## `thm_det_b`

```lean
def thm_det_b : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
      (0 ∈ curvatureSet M i ↔ 0 ≤ curvatureThreshold M i)
```

**Expected verdict: TRUE.** Source: the module docstring.

**Proof.**
- `Λ_i = Iic lbar` (`thm_det`) is nonempty and bounded above, so
  `curvatureThreshold M i = ↑(sSup (Iic lbar)) = ↑lbar` (`DefinitionTests.curvatureThreshold_coe`,
  `csSup_Iic`).
- Then `0 ∈ Iic lbar ↔ 0 ≤ lbar ↔ (0 : EReal) ≤ ↑lbar` (`EReal.coe_le_coe_iff`,
  `EReal.coe_zero`).

**Dependencies:** `thm_det`; DefinitionTests `curvatureThreshold_coe`. **Difficulty:** easy.

---

## `thm_det_c` (minimal payment `P_i(λ)`)

```lean
def thm_det_c : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ i : Fin (n + 1), 0 < i →
      (∀ lam ∈ curvatureSet M i, minCurvedPayment M lam i = detPayment M y i lam) ∧
      Antitone (detPayment M y i) ∧
      ((∀ lam : ℝ, ∃ k : Fin (n + 1), k < i ∧ 0 < y k ∧
          detPayment M y i lam =
            (M.cost i - M.cost k) / (1 - curvedTransform lam (y k) / curvedTransform lam (y i))) →
        StrictAnti (detPayment M y i)) ∧
      (0 < y 0 → Tendsto (detPayment M y i) atBot atTop) ∧
      Tendsto (detPayment M y i) atTop (𝓝 (M.cost i))
```

**Expected verdict: TRUE.**
- The module docstring.
- B_round1 l.193: "Faithful".
- A_round1 l.80: `detPayment` pinned at `3/8` on Example 35 (`DefinitionTests.detPayment_convexModel_log4`).
- D_round1 l.185: denominators positive.

Notation: `T_k(λ) := (c_i − c_k)/(1 − ρ_k(λ))`, with `ρ_k(λ) := φ_λ(y_k)/φ_λ(y_i) ∈ [0, 1)` for
`k < i`. `φ_λ(y_i) > 0`, and `0 ≤ φ_λ(y_k) < φ_λ(y_i)`. Then
`detPayment M y i λ = ⨆ k : {k // k < i}, T_k(λ)`, a finite, nonempty `ciSup` (`k = 0`).

**Proof.**
1. **`P_i = detPayment` on `Λ_i`.**
   - `minCurvedPayment = minCurvedShare · Φ_i` (`DefinitionTests.minCurvedPayment_eq`).
   - `minCurvedShare = ⨆_k (c_i − c_k)/(Φ_i − Φ_k)` (`R19`).
   - Multiply through by `Φ_i = φ_λ(y_i) > 0` (`Real.mul_iSup_of_nonneg` / `ciSup_mul`). Then
     `(c_i − c_k)Φ_i/(Φ_i − Φ_k) = T_k(λ)` by `field_simp`.
2. **Antitone.** Each `T_k` is antitone:
   - `y_k = 0`: `ρ_k ≡ 0` and `T_k ≡ c_i − c_k`.
   - `y_k > 0`: `ρ_k` is strictly decreasing in `λ` (**`prop_phi_h`**, PropPhi: `0 < y_k < y_i`).
     So `1 − ρ_k > 0` is strictly increasing, and `T_k` is strictly decreasing (`c_i − c_k > 0`).

   Then `ciSup_mono` over the finite index.
3. **Strictness.** For `λ₁ < λ₂`, pick `k` from the hypothesis at `λ₂` (`y_k > 0`, attains the
   max). Then `P(λ₂) = T_k(λ₂) < T_k(λ₁) ≤ P(λ₁)` (`le_ciSup`).
4. **`atBot`, when `y_0 > 0`.**
   - `ρ_0 → 1` (`prop_phi_h` limit at `atBot`), so `1 − ρ_0 → 0⁺` and
     `T_0 → +∞` (`Tendsto.div_atTop`-type: `c_i − c_0 = c_i > 0` divided by a positive quantity
     tending to `0`, `Filter.Tendsto.inv_tendsto_nhdsGT_zero`).
   - `P ≥ T_0`, so `tendsto_atTop_mono`.
5. **`atTop` → `c_i`.** Squeeze.
   - Lower: `P ≥ T_0 ≥ c_i − c_0 = c_i`, since `0 < 1 − ρ_0 ≤ 1`.
   - Upper: `P(λ) ≤ c_i/(1 − ρ_{i−1}(λ))`. For every `k < i`, `c_i − c_k ≤ c_i` and
     `ρ_k ≤ ρ_{i−1}` (`y_k ≤ y_{i−1}`, `φ_λ` monotone), so `T_k ≤ c_i/(1 − ρ_{i−1})`.
   - `ρ_{i−1} → 0` (`prop_phi_h` at `atTop` if `y_{i−1} > 0`; `≡ 0` if `y_{i−1} = 0`), so the upper
     bound tends to `c_i`.
   - `tendsto_of_tendsto_of_tendsto_of_le_of_le`.

**Dependencies:**
- `R19`, `F7`;
- DefinitionTests `minCurvedPayment_eq`;
- **`prop_phi_h`** (PropPhi: strict decrease of `λ ↦ φ_λ(y)/φ_λ(y')` and limits `1`, `0`).

**Difficulty:** medium–hard (`ciSup` manipulations, limits).

---

## `thm_det_d` (best curvature, `CUR`)

```lean
def thm_det_d : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      (∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
        (curvatureThreshold M i).toReal ∈ curvatureSet M i ∧
        ∀ lam ∈ curvatureSet M i,
          curvedUtility M lam i ≤ curvedUtility M (curvatureThreshold M i).toReal i) ∧
      CUR M = max (y 0) (max
        (⨆ i : {i : Fin (n + 1) // 0 < i ∧ i < Fin.last n},
          (y i - minCurvedPayment M (curvatureThreshold M i).toReal i))
        (y (Fin.last n) - M.cost (Fin.last n))) ∧
      Tendsto (fun lam => curvedUtility M lam (Fin.last n)) atTop
        (𝓝 (y (Fin.last n) - M.cost (Fin.last n)))
```

**Expected verdict: TRUE.**
- The module docstring.
- B_round1 l.187: the "best curvature = threshold" reading is faithful.
- A_round1 S3: the `.toReal` junk cannot fire because `λ̄_i` is finite.

**Proof.** For interior `i`, `curvatureThreshold M i = ↑lbar_i` (as in `thm_det_b`), so
`.toReal = lbar_i` (`EReal.toReal_coe`).
1. **First conjunct.**
   - `lbar_i ∈ Iic lbar_i`.
   - For `λ ∈ Λ_i = Iic lbar_i`: `curvedUtility M λ i = y_i − P_i(λ)` (`R_i = y_i`), with
     `P_i = detPayment` (`thm_det_c` (1)).
   - `detPayment` is antitone (`thm_det_c` (2)), so `P_i(λ) ≥ P_i(lbar_i)`.
2. **Third conjunct.**
   - `n ≥ 1`: `Λ_last = ℝ` and `last > 0`, so `U_last(λ) = y_n − detPayment(λ) → y_n − c_n`
     (`thm_det_c` (1), (5)).
   - `n = 0`: `last = 0`. Then `P_0(λ) = 0` (`α = 0` is the least BR share, so
     `minCurvedShare = 0`), `U = y_0 = y_0 − c_0` constant.
3. **`CUR` upper bound.** `csSup_le`: fix `α ≥ 0`, `λ`, and let `b` be implemented
   (`exists_implements`, A3 + LL). Then `payoff = y_b − αφ_λ(y_b)`, and `b` is a BR, so
   `λ ∈ Λ_b` and `α ≥ minCurvedShare`.
   - `b = 0`: `≤ y_0`.
   - `b` interior: `≤ y_b − P_b(λ) ≤ y_b − P_b(lbar_b)` (step 1), `≤` the `⨆`
     (`le_ciSup`, finite).
   - `b = last` (`n ≥ 1`): `α(φ(y_n) − φ(y_0)) ≥ c_n − c_0 = c_n` (BR against `0`), so
     `αφ(y_n) ≥ c_n` (`φ(y_0) ≥ 0`). Payoff `≤ y_n − c_n`.
4. **`CUR` lower bound** (`le_csSup`, DefinitionTests `isLUB_CUR`).
   - **`y_0`:** at `α = 0`, the BR set is `{0}` (costs strictly increasing). Payoff `y_0`.
   - **Interior `y_i − P_i(lbar_i)`:** at `λ = lbar_i`, `α = minCurvedShare`, `i` is a BR
     (`isLeast_minCurvedShare`). Then `R17 profit_le_payoff_curvedWage` gives payoff `≥` this.
   - **`y_n − c_n`:** for each `λ`, `CUR ≥ U_last(λ)` (same argument with `last ∈ Λ_last`). Then
     `ge_of_tendsto` with step 2.
   - **Empty interior:** the `⨆` over an empty subtype is `0` (`Real.iSup_of_isEmpty`), and
     `0 ≤ y_0`, so the outer `max` is unaffected.

**Dependencies:**
- `thm_det`, `thm_det_b` (threshold value), `thm_det_c`;
- `R17`, `F7`;
- DefinitionTests `isLUB_CUR`, `isLeast_minCurvedShare`, `minCurvedPayment_eq`;
- Prelims `exists_implements`, `payoff_eq`.

**Difficulty:** medium (sup bookkeeping; the `⨆` over a possibly empty subtype).
