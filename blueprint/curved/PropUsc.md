# Blueprint: `CurvedContracts/Results/PropUsc.lean` (main.tex Prop 29, §6)

Writer: bpC.

---

## 1. `prop_usc`

### Statement

`U*` (`bestCurvedValue`) is upper semicontinuous on `ℝ`. Moreover, for every `L ≥ 0` some curved contract with `|λ| ≤ L` is optimal among the curved contracts with `|λ| ≤ L`.

```lean
def prop_usc : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    UpperSemicontinuous (bestCurvedValue M) ∧
      ∀ L : ℝ, 0 ≤ L → ∃ α lam : ℝ, 0 ≤ α ∧ |lam| ≤ L ∧
        ∀ β μ : ℝ, 0 ≤ β → |μ| ≤ L → payoff M (curvedWage M β μ) ≤ payoff M (curvedWage M α lam)
```

### Expected verdict: **true**

Not flagged. B verified it analytically ("an upper-semicontinuity proof by compactness of `α`"). No source disagrees.

### Proof

Write `U*(λ) = bestCurvedValue M λ = sSup {U_a(λ) | λ ∈ Λ_a}`. Three facts are used throughout:
- the set is finite and nonempty (P-EQ3), so the `sSup` is a maximum (`Set.Nonempty.csSup_mem` with `Set.Finite`);
- `U*(λ) = CURat M λ ≥ 0` (`eq_payment_value`, P-EQ3);
- `Φ_a` is continuous (✓ `continuous_expTransfer`).

**Upper semicontinuity at `λ₀`.** Let `y > U*(λ₀)` and suppose, for contradiction, that `∃ᶠ λ in 𝓝 λ₀, y ≤ U*(λ)`.

1. The max is attained and `A` is finite (`Filter.eventually_all` on the negation), so there is a fixed `a` with `∃ᶠ λ in 𝓝 λ₀, λ ∈ Λ_a ∧ y ≤ U_a(λ)`.
2. **Case `R_a = 0`.** Then `Φ_a ≡ 0` (`expTransfer_eq_zero_iff`) and `U_a(λ) = R_a − α_min Φ_a = 0`. So `y ≤ 0 ≤ U*(λ₀) < y`, a contradiction.
3. **Case `R_a > 0`.** Then `Φ_a(λ₀) > 0`, and near `λ₀`, `Φ_a(λ) > Φ_a(λ₀)/2` (continuity). At such `λ` with `y ≤ U_a(λ)`, and since `y > U*(λ₀) ≥ 0`:

   `α_min(λ) Φ_a(λ) = R_a − U_a(λ) ≤ R_a`, so `α_min(λ) ≤ B := 2 R_a/Φ_a(λ₀)`.

   Let `S = {(α, λ) ∈ Icc 0 B × ℝ | ∀ b, α Φ_b(λ) − c_b ≤ α Φ_a(λ) − c_a, and y ≤ R_a − α Φ_a(λ)}`.
   - `S` is closed (finitely many continuous inequalities).
   - Its projection `π(S)` to `λ` is closed (`isClosedMap_snd_of_compactSpace`, `Icc 0 B` compact).
   - Every `λ` from step 1 near `λ₀` lies in `π(S)` (witness `α = α_min(λ)`, `isLeast_minCurvedShare`).
   - So `∃ᶠ λ in 𝓝 λ₀, λ ∈ π(S)`, and `λ₀ ∈ π(S)` (`IsClosed.mem_of_frequently_of_tendsto` with `tendsto_id`).
4. So some `α ∈ [0, B]` makes `a` a best response at `λ₀` with `R_a − α Φ_a(λ₀) ≥ y`. Then `λ₀ ∈ Λ_a`, `α ≥ α_min(λ₀)`, and `U*(λ₀) ≥ U_a(λ₀) ≥ R_a − α Φ_a(λ₀) ≥ y`. Contradiction.

**Existence on `[−L, L]`.**
1. `UpperSemicontinuous.upperSemicontinuousOn` and `UpperSemicontinuousOn.exists_isMaxOn` (nonempty since `L ≥ 0`; `isCompact_Icc`) give `λ* ∈ Icc (−L) L` maximizing `U*` there.
2. Pick `a*` with `λ* ∈ Λ_{a*}` and `U_{a*}(λ*) = U*(λ*)` (max attained).
3. Set `α* = minCurvedShare M λ* a* ≥ 0`. By P-EQ2, `payoff(α*, λ*) ≥ U_{a*}(λ*)`.
4. For `β ≥ 0` and `|μ| ≤ L`: `payoff(β, μ) ≤ CURat μ = U*(μ) ≤ U*(λ*) ≤ payoff(α*, λ*)`.

   Use `abs_le` to pass between `|μ| ≤ L` and `μ ∈ Icc (−L) L`.

### Lean route

- `UpperSemicontinuous f` unfolds to `∀ x, ∀ y > f x, ∀ᶠ x' in 𝓝 x, f x' < y`. Argue by `by_contra` with `Filter.not_eventually` and `not_lt`.
- Use the subtype `Set.Icc (0:ℝ) B`, which has a `CompactSpace` instance, as the first factor for `isClosedMap_snd_of_compactSpace`.
- Continuity of `(α, λ) ↦ α Φ_b(λ)`: `continuous_fst.mul ((continuous_expTransfer M b).comp continuous_snd)` (✓ `continuous_expTransfer`).
- Alternative to the closed-map argument: Bolzano–Weierstrass on a sequence (`tendsto_subseq_of_bounded`). The closed-map form avoids sequences.

### Dependencies

- `eq_payment_value`; P-EQ2, P-EQ3 (`EqPayment`).
- P-AN / `continuous_expTransfer` (✓, `PropElasticity` preliminaries).
- `DefinitionTests`: `isLeast_minCurvedShare`, `minCurvedPayment_eq`, `expTransfer_eq_zero_iff`, `isLUB_CURat`.
- Mathlib: `isClosedMap_snd_of_compactSpace`, `IsClosed.mem_of_frequently_of_tendsto`, `UpperSemicontinuousOn.exists_isMaxOn`, `Set.Nonempty.csSup_mem`.

### Difficulty

Medium–hard (topology; the compactness step needs care).

---

## 2. `prop_usc_not_attained`

### Statement

In some setting, no curved contract has payoff `CUR`.

```lean
def prop_usc_not_attained : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧
    ¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M
```

### Expected verdict: **true**

Not flagged. main.tex cites Cor 28 and Examples 35–36; all auditors agree.

### Witness (deterministic two-action instance; no limits needed)

Use `Theorem3.pointMassModel ![1, 2] ![0, 1/2] hc : Model (Fin 2) (Fin 2)`: action `i` yields outcome `i` surely, rewards `(1, 2)`, costs `(0, 1/2)`.

**`IsSetting`.**
- `R = (1, 2)` (`expReward_pointMassModel`).
- A1: injective, and `c` increases with `R`.
- A2: welfare `(1, 3/2)` has the unique maximizer `1`.
- A3: `c_0 = 0`.
- Rewards `≥ 0`.

**Every curved payoff is `< 3/2`.** Let `α ≥ 0`, `λ`. By `exists_implements`, some `a` is implemented. Write `f₁ = φ_λ(1) > 0` and `f₂ = φ_λ(2) > f₁` (`curvedTransform_pos`, `curvedTransform_strictMono`).
- `a = 0`: `payoff = 1 − α f₁ ≤ 1`.
- `a = 1`: best response against `0` gives `α(f₂ − f₁) ≥ 1/2`, so `α > 0` and `α f₂ ≥ 1/2 + α f₁ > 1/2`. Hence `payoff = 2 − α f₂ < 3/2`.

**`CUR ≥ 3/2`.** For each natural `N ≥ 2`, take `λ = log N`. Then `f₁ = (N − 1)/log N` and `f₂ = (N² − 1)/log N` (`curvedTransform_log_natCast`).
- Let `α_N = (log N/2)/(N² − N)`. The agent ties `0` and `1`.
- Principal profits: `1 − 1/(2N)` for action `0` and `3/2 − 1/(2N)` for action `1`. So `1` is implemented (`implements_curvedWage_iff_onUpperEnvelopeWelfare`) and `payoff = 3/2 − 1/(2N) ≤ CUR` (`payoff_le_CUR`).
- Let `N → ∞`: `le_of_tendsto'`, or `le_of_forall_pos_lt_add` with `N > 1/ε`.

**Conclusion.** If `payoff(α, λ) = CUR`, then `CUR < 3/2 ≤ CUR`, a contradiction.

(The witness is `n = m = 2`, so `⟨2, 2, M, hM, …⟩`.)

**Alternative witnesses**, if their files are done first:
- Example 36 (`concaveModel`): `ex_concave_values` gives `CUR = 4/3`, and its proof shows every curved payoff `< 4/3`.
- Any `cor_two_strict` instance.

### Difficulty

Easy–medium.

---

## Missing preliminaries

None beyond P-EQ2 and P-EQ3 (`EqPayment`) and ✓ `continuous_expTransfer`.
