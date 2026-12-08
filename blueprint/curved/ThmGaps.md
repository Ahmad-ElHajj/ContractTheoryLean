# Blueprint: `CurvedContracts/Results/ThmGaps.lean` (main.tex Thm 31, §7)

Writer: bpC. Stage B is reused wherever possible.

---

## 1. `thm_gaps` (main chain)

### Statement

On every setting with `n = card A` actions: `LIN ≤ CUR ≤ OPT ≤ W ≤ n·LIN`.

```lean
def thm_gaps : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ALG M ≤ CUR M ∧ CUR M ≤ OPT M ∧ OPT M ≤ maxWelfare M ∧
      maxWelfare M ≤ Fintype.card A * ALG M
```

### Expected verdict: **true**

Not flagged; E confirmed "as intended".

### Proof

- **`ALG ≤ CUR ∧ CUR ≤ OPT`.** `DefinitionTests.IsSetting.ALG_le_CUR_le_OPT M hM`.
- **`OPT ≤ maxWelfare`.** `OPT_le_of_welfare_le hM.hasZeroCostAction (fun a => le_ciSup (Finite.bddAbove_range _) a)` (Prelims).
- **`maxWelfare ≤ card A · ALG`.**
  - `Nonempty A` comes from A3.
  - `ciSup_le fun a => (theorem2_welfare M hM a).trans h`, where `h : N M * ALG M ≤ card A * ALG M`.
  - `h` is `mul_le_mul_of_nonneg_right (Nat.cast_le.2 (N_le_card M)) (ALG_nonneg hM.1)`.

### Dependencies

- Stage B: `theorem2_welfare` (`Results/Theorem2`), `N_le_card`, `OPT_le_of_welfare_le`, `ALG_nonneg` (Prelims).
- `DefinitionTests`: `IsSetting.ALG_le_CUR_le_OPT`.

### Difficulty

Easy.

---

## 2. `thm_gaps_a` (curved versus linear is tight)

### Statement

For every `n > 0` and `δ > 0` there is an `n`-action setting with `ALG > 0` and `(n − δ)·ALG ≤ CUR`.

```lean
def thm_gaps_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ →
    ∃ (m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧ 0 < ALG M ∧ (n - δ) * ALG M ≤ CUR M
```

### Expected verdict: **true**

Not flagged. E: "the existential parts are true by explicit … instances". PORTING #29: "Thm 3's own ladder is where `CUR ≈ n·LIN`".

### Witness

Stage B's ladder model `M := Theorem3.ladderModel n 0 hq le_rfl`, with ratio `q := min (1/2) (δ/(2n))` (the choice of `theorem3`), `q ∈ (0, 1)`:
- `n` point-mass actions, outcomes `Fin n`;
- `y_i = q⁻¹^i`, `c_i = ladderCost q 0 i`, welfare `1 + i(1 − q)`.

**Stage B facts.**
- `IsSetting`: `(isMLRPSetting_ladderModel n hq hn).1.1`.
- `ALG = 1`: `ALG_ladderModel_eq_one n 0 hq le_rfl ⟨0, hn⟩ (by simp)`. So `0 < ALG`.
- `welfare_ladderModel`, `expReward_ladderModel`, `cost_ladderModel`, `payment_pointMassModel`.

**`CUR ≥ n − δ`.** Let `N := ⟨n − 1, _⟩` be the top action, `r := δ/2`, and `C := c_N ≥ 0`.

1. If `n ≥ 2`, the gap `g := y_N − y_{N−1}` is positive. Choose `η := r/(2(C + r)) ∈ (0, 1)` and `λ := 1/(g η) > 0`.

   By P-RATIO (`CorCandidates`) and `Real.add_one_le_exp`, for every `k < N`:

   `φ_λ(y_k) ≤ e^{−λ(y_N − y_k)} φ_λ(y_N) ≤ e^{−λ g} φ_λ(y_N) < η φ_λ(y_N)`

   (`e^{λg} ≥ 1 + λg > 1/η`).

   For `n = 1` there is no `k < N`; any `λ` works (take `λ = 1`).
2. Set `α := (C + r)/φ_λ(y_N) ≥ 0` (`φ_λ(y_N) > 0` because `y_N ≥ 1`). The agent's utilities are:
   - at `N`: `α φ_λ(y_N) − C = r`;
   - at `k < N`: `α φ_λ(y_k) − c_k ≤ α φ_λ(y_k) < (C + r) η < r`.

   So `StrictlyImplements` holds (`N` is the top index; there is no `k > N`). Hence `Model.selected_of_strict`, IR (`r ≥ 0`), and `Implements M (curvedWage M α λ) N`.
3. `payoff = y_N − (C + r) = welfare_N − r = 1 + (n − 1)(1 − q) − δ/2 ≥ n − δ`, because `(n − 1) q ≤ n q ≤ δ/2`.

   With `ALG = 1`: `(n − δ)·ALG = n − δ ≤ payoff ≤ CUR` (`payoff_le_CUR`).

**Alternative.** `thm_det_d` (`ThmDet`, last conjunct: `U_n(λ) → y_n − c_n`) together with `IsDetSetting` of the ladder model also gives it. The direct route above avoids that dependency.

### Lean route

- Work with `Fin n` and `N : Fin n := ⟨n - 1, by omega⟩`.
- Payments: `payment_pointMassModel` (`payment t i = t i`), so `expTransfer M λ i = curvedTransform λ (q⁻¹ ^ i)`.
- Bound for `k < N`: `y_k ≤ y_{N−1}` (`pow_le_pow_right₀`). Then P-RATIO and `Real.exp_le_exp`.
- Arithmetic: `nlinarith` as in `theorem3`'s proof.

### Dependencies

- Stage B: `Theorem3.ladderModel`, `ALG_ladderModel_eq_one`, `isMLRPSetting_ladderModel`, `welfare_ladderModel`, `ladderCost_nonneg`.
- atlas: `selected_of_strict`.
- `DefinitionTests`: `payoff_le_CUR`, `curvedTransform_pos`, `curvedTransform_strictMono`.
- P-RATIO (`CorCandidates`).

### Difficulty

Medium.

---

## 3. `thm_gaps_b` (curved versus optimal)

### Statement

1. `OPT ≤ n·CUR` on every setting.
2. `CUR ≤ MON` when the rewards are monotone in the outcome order.
3. For every `n > 0` and `ε > 0`, some `n`-action setting has `0 < CUR` and `(n − 1 − ε)·CUR ≤ OPT`.

```lean
def thm_gaps_b : Prop :=
  (∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    OPT M ≤ Fintype.card A * CUR M) ∧
  (∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O), IsSetting M →
    Monotone M.reward → CUR M ≤ MON M) ∧
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧ 0 < CUR M ∧
      (n - 1 - ε) * CUR M ≤ OPT M
```

### Expected verdict: **true**

Not flagged. B: `0 < CUR` is true for DRT Thm 6's instance. PORTING #35: "prove gaps (b) from the port". The port `port_theorem6` (`PortTheorem6`) states the same as part 3, with MLRP added.

### Proof

1. `OPT ≤ N·ALG ≤ card·ALG ≤ card·CUR`:
   - `(theorem2 M hM).1`;
   - `N_le_card` with `ALG_nonneg`;
   - `ALG_le_CUR` with `Nat.cast_nonneg`.
2. `DefinitionTests.CUR_le_MON M hM.1 hmono`.
3. Use Stage B `theorem6 n hn ε hε`, which gives `M : Model (Fin n) (Fin 4)` with `IsMLRPSetting M`, `0 < MON M` and `(n − 1 − ε) MON ≤ OPT`. Take `m = 4`.
   - `IsSetting`: `hM.1.1`.
   - `CUR ≤ MON`: `CUR_le_MON` (rewards monotone from `hM.1.2.1`).
   - `0 < CUR`:
     - `OPT ≥ MON > 0` (`MON_le_OPT`);
     - `OPT ≤ N·ALG` (`theorem2`), so `ALG > 0` (if `ALG ≤ 0` then `N·ALG ≤ 0`);
     - `CUR ≥ ALG > 0`.
   - `(n − 1 − ε) CUR ≤ OPT`:
     - if `n − 1 − ε ≥ 0`: `≤ (n − 1 − ε) MON ≤ OPT` (`mul_le_mul_of_nonneg_left`);
     - otherwise the left side is `< 0 ≤ OPT` (`OPT_nonneg`).

### Dependencies

- Stage B: `theorem2`, `theorem6` (`Results/Theorem6`), `N_le_card`, `ALG_nonneg`, `MON_le_OPT`, `OPT_nonneg`.
- `DefinitionTests`: `ALG_le_CUR`, `CUR_le_MON`.

### Difficulty

Easy.

---

## 4. `thm_gaps_c` (no universal curvature)

### Statement

For every fixed `λ ≠ 0` and every `K > 0`, there is a two-action setting with `CURat M λ < ALG/K`.

```lean
def thm_gaps_c : Prop :=
  ∀ lam : ℝ, lam ≠ 0 → ∀ K : ℝ, 0 < K →
    ∃ (m : ℕ) (M : Model (Fin 2) (Fin m)), IsSetting M ∧ CURat M lam < ALG M / K
```

### Expected verdict: **true**

Not flagged. The proof is main.tex's (two cases). The instances below are made explicit and need no limits.

### Proof

`λ` is given, so the instance must depend on `λ`. Outcomes are `Fin 3`; both cases use `simplexOfFun`.

**Common step.** If action `1` (the costly one) has `Φ_1(λ) ≤ Φ_0(λ)` and `c_1 > c_0 = 0`, then `1` is never a best response at `λ`. So every curved payoff at `λ` is `R_0 − α Φ_0 ≤ R_0`, and `CURat ≤ R_0` (`csSup_le` on `isLUB_CURat`).

**Case `λ > 0`.**
- Rewards `(0, 1, H)`.
- Action `0`: cost `0`, law `(1 − p, 0, p)`, with `p := 2 φ_λ(1)/φ_λ(H)`.
- Action `1`: cost `1/4`, law `δ₁`.
- So `Φ_0 = p φ_λ(H) = 2 φ_λ(1) > φ_λ(1) = Φ_1`, and `R_0 = pH`, `R_1 = 1`.

Choose `H` so that `u := pH ≤ η := min (1/8) (1/(2K))`:
- `φ_λ(H) = (e^{λH} − 1)/λ ≥ λ H²/2` (`Real.quadratic_le_exp_of_nonneg`), so `u ≤ 4 φ_λ(1)/(λ H)`;
- take `H := max 2 (4 φ_λ(1)/(λ η))`;
- then `p = u/H ≤ 1/8`, so the law is valid.

Checks:
- `IsSetting`: `R_0 = u < 1 = R_1`, `c_0 < c_1`; welfare `(u, 3/4)` has the unique maximizer `1`; A3 holds.
- `CURat ≤ u ≤ 1/(2K)`.
- `ALG ≥ payoff(linear α*)` with `α* = 1/(4(1 − u))`:
  - the agent ties;
  - profits `(1 − α*)u < 1 − α*` because `α* < 1`, so `1` is implemented;
  - IR: `α* u ≥ 0`;
  - `payoff = 1 − α* ≥ 5/7` (since `u ≤ 1/8`).
- So `ALG/K ≥ 5/(7K) > 1/(2K) ≥ CURat`.

**Case `λ < 0`.** Let `p := 1 − e^{λ} ∈ (0, 1)`, `K' := K + 2`, `H := 2K'/p`.
- Rewards `(0, 1, H)`.
- Action `0`: cost `0`, law `δ₁`.
- Action `1`: cost `K'`, law `(1 − p, 0, p)`.

Then:
- `Φ_0 = φ_λ(1) = p/|λ|`.
- `Φ_1 = p φ_λ(H) = p (1 − e^{λH})/|λ| < p/|λ|`. Use `curvedTransform_of_ne` and `Real.exp_pos`, or `prop_phi_e` (`PropPhi`).
- So `CURat ≤ R_0 = 1`.

Checks:
- `IsSetting`: `R = (1, 2K')`, `c = (0, K')`, welfare `(1, K')` with `K' > 1`.
- Linear `α* = K'/(2K' − 1) < 1`: the agent ties, and the principal prefers `1` (`(1 − α*)2K' > 1 − α*`). So `ALG ≥ 2K'(K' − 1)/(2K' − 1) > K`, since `2(K + 2)(K + 1) > K(2K + 3)`.
- So `ALG/K > 1 ≥ CURat`.

### Lean route

- `rcases hλ.lt_or_gt with hneg | hpos`.
- Construct the models with `simplexOfFun`. The parameters are reals depending on `λ`, `K`; prove nonnegativity and sum `= 1` with `field_simp`/`linarith`.
- Implementation checks through `implements_linearWage_iff_onUpperEnvelopeWelfare` and `implements_curvedWage_iff_onUpperEnvelopeWelfare` (`DefinitionTests`).
- The `ALG` lower bound: `payoff_le_ALG`.

### Dependencies

- `DefinitionTests`: `isLUB_CURat`, `payment_curvedWage`, `curvedTransform_pos`, `curvedTransform_of_ne`, the `OnUpperEnvelopeWelfare` lemmas.
- Prelims: `simplexOfFun`, `expectedUtility_simplexOfFun`, `payoff_le_ALG`, `payoff_eq`.
- Mathlib: `Real.quadratic_le_exp_of_nonneg`, `Real.exp_lt_one`.

### Difficulty

Medium (two parametric instances; elementary bounds only).

---

## Missing preliminaries

- **P-PHI-LB** `curvedTransform_ge_sq {λ y : ℝ} (hλ : 0 < λ) (hy : 0 ≤ y) : λ * y ^ 2 / 2 ≤ curvedTransform λ y`, from `Real.quadratic_le_exp_of_nonneg`.
- Uses P-RATIO (`CorCandidates`).
