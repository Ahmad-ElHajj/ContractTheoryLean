# Blueprint: `CurvedContracts/Results/CorCandidates.lean` (main.tex Cor 27, §6)

Writer: bpC.

---

## `cor_candidates`

### Statement

Under the hypotheses of Thm 18 (`IsTP3Setting`: TP₃, distinct rows, strictly increasing rewards and costs, `IsSetting`), with `n + 1` actions and `m + 1` outcomes:

1. If `λ̄_i = r` is finite, then `r ∈ Λ_i` and `U_i(λ) ≤ U_i(r)` on `Λ_i`.
2. There are limits `L i = lim_{λ→∞} U_i(λ)` for the actions with `λ̄_i = +∞`, and
   `CUR = max (⨆_{i : λ̄_i finite} U_i(λ̄_i)) (⨆_{i : λ̄_i = ⊤} L i)`.
3. If `F_{n,m} > 0` (top action, top outcome), then `P_n(λ) → V := ⨆_{k<n} (c_n − c_k)/(1 − F_km/F_nm)`, and `V` is the infimum of the payments of top-only contracts `β·1[top]` that make `n` a best response.

```lean
def cor_candidates : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin (n + 1)) (Fin (m + 1))), IsTP3Setting M →
    (∀ (i : Fin (n + 1)) (r : ℝ), curvatureThreshold M i = r →
      r ∈ curvatureSet M i ∧ ∀ lam ∈ curvatureSet M i, curvedUtility M lam i ≤ curvedUtility M r i) ∧
    (∃ L : Fin (n + 1) → ℝ,
      (∀ i, curvatureThreshold M i = ⊤ →
        Tendsto (fun lam => curvedUtility M lam i) atTop (𝓝 (L i))) ∧
      CUR M = max
        (⨆ i : {i : Fin (n + 1) // ∃ r : ℝ, curvatureThreshold M i = r},
          curvedUtility M (curvatureThreshold M i).toReal i)
        (⨆ i : {i : Fin (n + 1) // curvatureThreshold M i = ⊤}, L i)) ∧
    (0 < (M.law (Fin.last n)).weights (Fin.last m) →
      Tendsto (fun lam => minCurvedPayment M lam (Fin.last n)) atTop
        (𝓝 (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)))) ∧
      (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m))) =
        sInf {M.payment (Pi.single (Fin.last m) β) (Fin.last n) | (β : ℝ)
          (_ : 0 ≤ β ∧ M.BestResponse (Pi.single (Fin.last m) β) (Fin.last n))})
```

### Expected verdict: **true**

Not flagged. B checked it numerically (`cand.py`); E derived it by hand. A (S3) notes that the `.toReal` junk of `EReal` is guarded: `.toReal` is only applied to finite thresholds.

### Proof

Fix `M`; write `last = Fin.last n` and `top = Fin.last m`.

**Inputs.**
- `thm_tp3` (`ThmTp3`): for each `i`, `Λ_i = {λ | ↑λ ≤ λ̄_i}` and it is closed.
- `thm_mlrp` (`ThmMlrp`), applicable because `IsTP3Setting → IsTP2Setting`: `U_i` is `MonotoneOn Λ_i`.

**(1)** If `λ̄_i = ↑r`, then `Λ_i = Iic r`, so `r ∈ Λ_i`. For `λ ∈ Λ_i` we have `λ ≤ r`, and `MonotoneOn` gives `U_i(λ) ≤ U_i(r)`.

**(2)**
- *Limits.* If `λ̄_i = ⊤`, then `Λ_i = univ`, so `U_i` is `Monotone`. It is bounded above by `R_i`, because `P_i ≥ 0` (`Real.sInf_nonneg`: payments `α Φ ≥ 0`). Take `L i := ⨆ λ, U_i(λ)` for all `i` (the value is irrelevant when `λ̄_i ≠ ⊤`); then `tendsto_atTop_ciSup`.
- *`CUR ≤ RHS`* (by `(isLUB_CUR M).2`). Let `α ≥ 0` and `λ`, and let `a` be implemented by `curvedWage M α λ`.
  - P-EQ1 (`EqPayment`) gives `λ ∈ Λ_a` and `payoff ≤ U_a(λ)`.
  - Case on `λ̄_a` (`EReal.rec`):
    - `⊥` contradicts `λ ∈ Λ_a` (`curvatureThreshold_eq_bot_iff`);
    - `↑r`: `U_a(λ) ≤ U_a(r) ≤` first `⨆`. Use `le_ciSup (Finite.bddAbove_range _) ⟨a, r, h⟩`, and rewrite `(↑r).toReal = r` (`EReal.toReal_coe`);
    - `⊤`: `U_a(λ) ≤ L a` (`Monotone.ge_of_tendsto`) `≤` second `⨆`.
  - Then `le_max_left` / `le_max_right`.
- *`RHS ≤ CUR`* (by `max_le`). Each `⨆` is over a finite subtype; `Real.iSup_le` needs only `∀ i, f i ≤ CUR` and `0 ≤ CUR`.
  - `0 ≤ CUR`: P-EQ3, `zero_le_CURat`, with `CURat_le_CUR`.
  - Finite threshold: `U_i(r) ≤ CURat r ≤ CUR` (P-EQ2, `r ∈ Λ_i` by (1)).
  - Infinite threshold: `L i ≤ CUR` by `le_of_tendsto'`, since every `U_i(λ) ≤ CUR` (P-EQ2, `Λ_i = univ`).
- Both subtypes may be empty (`⨆ ∅ = 0`); `Real.iSup_le` handles that. In fact `λ̄_0 = λ̄_last = ⊤` (`prop_carry_f`), but this is not needed.

**(3)** Let `F := (M.law ·).weights`, `F_nm := F last top > 0`.
- **Ordering facts** (P-TP2-MONO, P-TP2-TOP from `ThmMlrp`):
  - for `k < last`, `Φ_k(λ) < Φ_last(λ)` for all `λ`;
  - `θ_k := F_km/F_nm < 1`;
  - `c_k < c_last` (`StrictMono M.cost`).

  Hence `Λ_last = univ` (`prop_carry_f`, or directly: the top `Φ` is the strict maximum, so a large `α` works).
- **Formula for `P_last`.** By `eq_payment`, `P_last(λ) = max (⨆_{k : Φ_k(λ) < Φ_last(λ)} g_λ(k)) 0`, with `g_λ(k) = (c_last − c_k)/(1 − ρ_{k,last}(λ))`. The predicate `Φ_k(λ) < Φ_last(λ)` is `↔ k < last`, so rewrite the index type with `Equiv.subtypeEquivRight` and `Equiv.iSup_congr`.
- **`0 < m` when `n ≥ 1`.** With one outcome every law is `δ_0`, which contradicts `Injective M.law` for two actions. So `x_top > x_0 ≥ 0`.
- **Top-outcome limit** (P-TOP below): `ρ_{k,last}(λ) → θ_k` as `λ → ∞`.
  - `Φ_a(λ)/φ_λ(x_top) = Σ_j F_aj φ_λ(x_j)/φ_λ(x_top)`.
  - For `j < top`, `0 ≤ φ_λ(x_j)/φ_λ(x_top) ≤ e^{−λ(x_top − x_j)} → 0` (P-RATIO, an elementary bound for `λ > 0`).
  - So `Φ_a/φ(x_top) → F_a,top`, and `ρ = (Φ_k/φ)/(Φ_last/φ) → θ_k`.
- **Limit of `P_last`.**
  - Each `g_λ(k) → (c_last − c_k)/(1 − θ_k) > 0`, by `Tendsto.div` with denominator limit `≠ 0`.
  - A finite `⨆`: rewrite `⨆ = Finset.univ.sup' _ g` (`Finset.sup'_univ_eq_ciSup`, if the type is nonempty) and use `Filter.Tendsto.finset_sup'_nhds`. If `n = 0`, the type is empty: both sides are `0` and `P_0 ≡ 0`.
  - `max · 0` passes to the limit (`Tendsto.max`), and `max V 0 = V` because `V ≥ 0`.
- **`V = sInf S`**, with `S = {payment (Pi.single top β) last | β ≥ 0 ∧ BR}`.
  - `payment (Pi.single top β) a = F_a,top · β` (`payment_single`, Prelims).
  - Best response of `last` against `k`: `β(F_nm − F_km) ≥ c_last − c_k`. For `k < last` this is a lower bound on `β`; there is no `k > last`.
  - `V ∈ S`: take `β = V/F_nm` and check each constraint via `g(k) ≤ V`.
  - `V` is a lower bound: each element is `≥ g(k)` for every `k < last`; then `Real.iSup_le` (the element is `≥ 0`).
  - Conclude with `IsLeast.csInf_eq`.

### Lean route

Split into three `have`s. The heavy inputs are `thm_tp3_verdict` and `thm_mlrp_verdict`, used as lemmas. P-TOP and P-RATIO are new. `EReal` handling: `induction (curvatureThreshold M i) using EReal.rec`, as in `DefinitionTests.curvatureThreshold_eq_top_of_eq_univ`.

### Dependencies

- `thm_tp3` (`ThmTp3`): closed down-set `Λ_i`. This is the heavy prerequisite (TP₃ + Cauchy–Binet for 3×3 + generalized Vandermonde).
- `thm_mlrp` (`ThmMlrp`), plus P-TP2-MONO and P-TP2-TOP.
- `eq_payment`; P-EQ1, P-EQ2, P-EQ3 (`EqPayment`).
- `prop_carry_f` (`PropCarry`), optional: `Λ_last = univ` can also be shown directly with a large `α`.
- `DefinitionTests`: `curvatureThreshold_eq_bot_iff`, `isLUB_CUR`, `CURat_le_CUR`.
- Prelims: `payment_single`.

### Difficulty

Hard, mostly through the dependency on `thm_tp3`. Given `thm_tp3` and `thm_mlrp`, the rest is medium: `EReal` cases, finite sups, a limit of a finite `sup'`.

---

## Missing preliminaries

- **P-RATIO** `curvedTransform_le_exp_mul {λ a b : ℝ} (hλ : 0 < λ) (ha : 0 ≤ a) (hab : a ≤ b) : curvedTransform λ a ≤ Real.exp (-(λ * (b - a))) * curvedTransform λ b`.
  - Proof: `(e^{λa} − 1) e^{λb} ≤ e^{λa}(e^{λb} − 1) ⇔ e^{λa} ≤ e^{λb}`.
  - Used by `CorCandidates`, `CorTwo`, and `thm_gaps_a`.
- **P-TOP** `tendsto_transferRatio_top {M : Model A (Fin (m+1))} (hr : ∀ j, 0 ≤ M.reward j) (hx : StrictMono M.reward) (hm : 0 < m) {k i : A} (hi : 0 < (M.law i).weights (Fin.last m)) : Tendsto (fun λ => transferRatio M λ k i) atTop (𝓝 ((M.law k).weights (Fin.last m) / (M.law i).weights (Fin.last m)))`.
  - Built on `tendsto_expTransfer_div_top : Tendsto (fun λ => expTransfer M λ a / curvedTransform λ (M.reward (Fin.last m))) atTop (𝓝 ((M.law a).weights (Fin.last m)))`.
  - Needs `x_top > 0`, i.e. `0 < m` (strictly increasing, nonnegative rewards).
- Uses P-MAX, P-EQ1–3 (`EqPayment`) and P-TP2-MONO, P-TP2-TOP (`ThmMlrp`).
