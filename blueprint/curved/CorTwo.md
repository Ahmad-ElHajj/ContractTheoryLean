# Blueprint: `CurvedContracts/Results/CorTwo.lean` (main.tex Cor 28, §6)

Writer: bpC.

## Common setting and facts

Throughout:
- `M : Model (Fin 2) (Fin (m + 1))` with `IsSetting`, `StrictMono M.reward` and `IsTP2 M`;
- `c_0 = 0 < c_1`, `F_{1,top} > 0` (`top = Fin.last m`);
- `θ := F_{0,top}/F_{1,top}`, `MP := c_1/(1 − θ)`, `ρ(λ) := ρ_{01}(λ) = Φ_0(λ)/Φ_1(λ)`.

**F0 (distinct rows, order).**
- A1 gives `R_0 ≠ R_1`.
- `R_1 < R_0` would force `c_1 < c_0 = 0`, so `R_0 < R_1`.
- Hence `M.law 0 ≠ M.law 1`, and `m ≥ 1` (one outcome gives equal laws).

**F1 (P-TP2-MONO, `ThmMlrp`).** `Φ_0(λ) < Φ_1(λ)` for every `λ`. So `Φ_1(λ) > 0`, `0 ≤ ρ(λ) < 1`.

**F2.** `UniqueBindingConstraint M λ 1 0` holds for every `λ`:
- `Φ_0 < Φ_1`;
- `c_0 < c_1`;
- the `∀ j ≠ 1, j ≠ 0` clause is vacuous on `Fin 2` (`fin_cases`).

So `λ ∈ Λ_1`, `minCurvedShare = c_1/(Φ_1 − Φ_0)` (`UniqueBindingConstraint.minCurvedShare_eq`), and `P_1(λ) = c_1 Φ_1/(Φ_1 − Φ_0) = c_1/(1 − ρ(λ))` (P-UBC2). This is conjunct (i).

**F3 (P-TP2-TOP, `ThmMlrp`).** `θ < 1`, and `θ F_{1j} ≤ F_{0j}` for all `j`.

**F4 (P-MINPAY).** Every limited-liability `v` that makes `1` a best response has `payment v 1 ≥ MP`.
- Best response against `0`: `Σ_j (F_1j − F_0j) v_j ≥ c_1`.
- By F3 and `v ≥ 0`, `Σ (F_1j − F_0j) v_j ≤ (1 − θ) Σ F_1j v_j`.

Participation is not needed.

**F5 (curved action 0).** `α = 0` gives the zero contract. Its unique best response is `0` (`c_1 > 0`), so `payoff (curvedWage M 0 λ) = R_0` for every `λ`. Use `curvedWage_zero_share` and `implements_curvedWage_iff_onUpperEnvelopeWelfare`.

**F6 (`OPT ≤ max R_0 (R_1 − MP)`).** For a limited-liability `t`, `t` implements some `a` (`exists_implements`):
- `a = 0`: `profit ≤ R_0`, since the payment is `≥ 0` (`payment_nonneg`);
- `a = 1`: `profit ≤ R_1 − MP` (F4).

Then `isLUB_OPT`.

**F7 (limit).** `ρ(λ) → θ` as `λ → ∞` (P-TOP, `CorCandidates`), so `U_1(λ) = R_1 − c_1/(1 − ρ) → R_1 − MP`. Use `Tendsto.div` with limit denominator `1 − θ ≠ 0`.

**F8 (monotone).** `ρ` is antitone: first conjunct of `thm_mlrp`, or Step 4 of its blueprint, which needs only TP₂. So `U_1` is monotone.

**F9 (`CUR = OPT = max R_0 (R_1 − MP)`).**
- `CUR ≤ OPT`: `CUR_le_OPT`.
- `OPT ≤ max(…)`: F6.
- `max(…) ≤ CUR`:
  - `R_0 = payoff(0, 0) ≤ CUR` (F5, `payoff_le_CUR`);
  - `R_1 − MP ≤ CUR` by `ge_of_tendsto` with F7, since `U_1(λ) ≤ CUR` for all `λ` (P-EQ2).

**F10 (strict).** If the likelihood ratio is not constant on positive rewards, then `ρ` is `StrictAnti`.
- Get `j, j'` with `x_j, x_j' > 0` and `F_0j F_1j' ≠ F_0j' F_1j`. They are distinct, and WLOG `j < j'` (swap otherwise).
- TP₂ makes this minor `F_0j F_1j' − F_0j' F_1j` `≥ 0` (`isTP2_iff`), hence `> 0`.
- P-KER (strict, `0 < x_j < x_j'`) makes the kernel factor `> 0` for `λ < λ'`.
- P-BC-strict gives `Φ_0(λ)Φ_1(λ') > Φ_0(λ')Φ_1(λ)`, i.e. `ρ(λ') < ρ(λ)`.
- So `U_1` is `StrictMono`.

---

## 1. `cor_two`

```lean
def cor_two : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      (∀ lam : ℝ, curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1)) ∧
      Monotone (fun lam => curvedUtility M lam 1) ∧
      Tendsto (fun lam => curvedUtility M lam 1) atTop
        (𝓝 (expReward M 1 - M.cost 1 /
          (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) ∧
      (∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
        M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      CUR M = OPT M ∧
      (¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        StrictMono (fun lam => curvedUtility M lam 1) ∧
        ((∃ t, IsOptimalContract M t ∧ Implements M t 1) →
          (¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M) ∧
            Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))))
```

### Expected verdict: **false** (refute `¬ cor_two`)

Sources:
- the file's `-- SUSPECT` comment (the non-attainment conjunct only);
- the module docstring;
- auditor B round 1, F7;
- auditor D round 1, F8;
- auditor E round 1, F8;
- the docstring of `cor_two_value` (the tie example used below).

All sources agree. Only the conjunct `(¬ ∃ α λ, 0 ≤ α ∧ payoff M (curvedWage M α λ) = CUR M)` under "some optimal contract implements action 2" fails, when implementing action 1 ties.

### Witness (rational; no exponentials needed)

`m = 2`, so outcomes are `Fin 3`. Rewards `x = ![0, 1, 2]`.

| action | law | cost | `R` |
|---|---|---|---|
| `0` | `(1/2, 1/4, 1/4)` | `0` | `3/4` |
| `1` | `(1/4, 1/4, 1/2)` | `1/4` | `5/4` |

Build both laws with `simplexOfFun`. This is the tie example in `cor_two_value`'s docstring. Its numbers are `θ = 1/2` and `MP = 1/2`; `R_1 − MP = 3/4 = R_0`.

**Hypothesis checks.**
- `IsSetting`:
  - rewards `≥ 0`;
  - A1: `R = (3/4, 5/4)` injective, `c` increasing with `R`;
  - A2: welfare `(3/4, 1)` has the unique maximizer `1`;
  - A3: `c_0 = 0`.
- `StrictMono x`: `Fin.strictMono_iff_lt_succ`.
- `IsTP2`, through `isTP2_iff`: `LikelihoodRatioMonotone F_1 F_0`, i.e. `F_1j F_0j' ≤ F_1j' F_0j` for `j < j'`.
  - `(0,1)`: `1/16 ≤ 1/8`;
  - `(0,2)`: `1/16 ≤ 1/4`;
  - `(1,2)`: `1/16 ≤ 1/8`.
- `M.cost 0 = 0`, `0 < M.cost 1 = 1/4`, `0 < F_{1,2} = 1/2`.
- Non-constant ratio: `j = 1`, `j' = 2` (both rewards `> 0`), `F_01 F_12 = 1/8 ≠ 1/16 = F_02 F_11`.

**The conjunct that fails.** The claim yields
`(∃ t, IsOptimalContract M t ∧ Implements M t 1) → ¬ ∃ α λ, 0 ≤ α ∧ payoff M (curvedWage M α λ) = CUR M`.

- `t = ![0, 0, 1]` implements `1`:
  - agent utilities `(1/4 − 0, 1/2 − 1/4) = (1/4, 1/4)`, a tie;
  - principal profits `(3/4 − 1/4, 5/4 − 1/2) = (1/2, 3/4)`, so `Selected` picks `1`;
  - IR: `1/4 ≥ 0`;
  - `payoff t = 3/4`.
- `OPT = 3/4`.
  - `≥`: `payoff_le_OPT`.
  - `≤` (via `isLUB_OPT`): let `t` be limited-liability, implementing `a`.
    - `a = 0`: `profit = 3/4 − pay_0 ≤ 3/4`.
    - `a = 1`: best response against `0` gives `pay_1 − pay_0 = (−t_0 + t_2)/4 ≥ 1/4`, so `t_2 ≥ 1 + t_0 ≥ 1`. Then `pay_1 ≥ t_2/2 ≥ 1/2` and `profit ≤ 3/4`.

  So `IsOptimalContract M t`.
- `CUR = 3/4`.
  - `≤ OPT`: `CUR_le_OPT`.
  - `≥ payoff (curvedWage M 0 0) = R_0 = 3/4` (F5).
- Hence `α = 0`, `λ = 0` attains `CUR`, which contradicts the conjunct.

### Lean route

```text
theorem cor_two_verdict : ¬ cor_two := by
  intro h
  obtain ⟨-, -, -, -, -, hvi⟩ := h (m := 2) M hM hx h2 rfl (by norm_num) (by norm_num)
  exact ((hvi hLR).2 ⟨![0,0,1], ⟨hLL, hpayOPT⟩, himp⟩).1 ⟨0, 0, le_rfl, hpay0.trans hCUR.symm⟩
```

- Payments: `expectedUtility_simplexOfFun`, `Fin.sum_univ_three`.
- `Implements`: unfold `Implements`, `Model.Selected` and `Model.BestResponse`, then `fin_cases`.
- Scalar arithmetic: `norm_num`/`linarith`.

### Difficulty

Easy–medium (all rational; `OPT` through `isLUB_OPT` with a two-case bound).

---

## 2. `cor_two_value`

```lean
def cor_two_value : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      (∀ lam : ℝ, curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1)) ∧
      Monotone (fun lam => curvedUtility M lam 1) ∧
      Tendsto (fun lam => curvedUtility M lam 1) atTop
        (𝓝 (expReward M 1 - M.cost 1 /
          (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) ∧
      (∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
        M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      CUR M = OPT M ∧
      (¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        StrictMono (fun lam => curvedUtility M lam 1) ∧
        ((∃ t, IsOptimalContract M t ∧ Implements M t 1) →
          Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))))
```

### Expected verdict: **true**

Sources: module docstring (companion table); B, D, E round 2. E (S13) notes that the last guard is not even needed.

### Proof

Conjuncts in order:
- (i) F2.
- (ii) F8.
- (iii) F7.
- (iv) `t = Pi.single top (c_1/(F_{1,top} − F_{0,top}))`.
  - Limited-liability: yes.
  - Best response: the agent ties `0` and `1`.
  - Participation: `β F_{0,top} ≥ 0`.
  - Minimality: F4.
  - `payment t 1 = β F_{1,top} = MP` (`payment_single`; `field_simp`).
- (v) F9.
- (vi) Strict monotonicity: F10.
  - The guarded limit holds unconditionally: `max R_0 (U_1(λ)) ≤ CURat M λ ≤ CUR`.
    - Lower bound: F5 and P-EQ2 (or F2 with `profit_le_payoff`).
    - Upper bound: `CURat_le_CUR`.
  - The left side tends to `max R_0 (R_1 − MP) = CUR` (F7, F9, `Tendsto.max`).
  - Squeeze: `tendsto_of_tendsto_of_tendsto_of_le_of_le`.

### Dependencies

- P-TP2-MONO, P-TP2-TOP, P-KER, P-BC, P-BC-strict, and `thm_mlrp` (first conjunct) (`ThmMlrp`);
- P-TOP, P-RATIO (`CorCandidates`);
- P-UBC2 (`PropElasticity`);
- P-EQ2 (`EqPayment`);
- `prop_phi_h` (`PropPhi`), strict form, for F10;
- `DefinitionTests`: `UniqueBindingConstraint.minCurvedShare_eq`, `CUR_le_OPT`, `payoff_le_CUR`, `CURat_le_CUR`, `isTP2_iff`, `implements_curvedWage_iff_onUpperEnvelopeWelfare`;
- Prelims: `exists_implements`, `payment_nonneg`, `payment_single`, `payoff_le_OPT`, `isLUB_OPT`.

### Difficulty

Medium (many small pieces; no new analysis beyond P-TOP).

---

## 3. `cor_two_strict`

```lean
def cor_two_strict : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      ¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        expReward M 0 < OPT M →
          (¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M) ∧
            Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))
```

### Expected verdict: **true**

Sources: module docstring; B, D, E round 2 (E: 31066 pairs, 0 violations).

### Proof

- By F9, `OPT = max R_0 (R_1 − MP)`. Since `R_0 < OPT`, `CUR = OPT = R_1 − MP > R_0`.
- **Non-attainment.** Let `α ≥ 0`, `λ`, and let `a` be the implemented action.
  - `a = 0`: `payoff ≤ R_0 < CUR`.
  - `a = 1`: `payoff ≤ U_1(λ)` (P-EQ1) `< U_1(λ + 1)` (F10) `≤ R_1 − MP = CUR` (F7/F8: a monotone function lies below its limit, `Monotone.ge_of_tendsto`).

  So `payoff < CUR`.
- `CURat → CUR`: as in `cor_two_value` (vi).

### Dependencies

As `cor_two_value`, plus P-EQ1. Can be proved after `cor_two_value`, reusing its internal lemmas F7–F10.

### Difficulty

Medium (given `cor_two_value`'s lemmas: easy).

---

## Missing preliminaries

- **P-MINPAY** `payment_ge_of_bestResponse_isTP2 {M : Model (Fin 2) (Fin (m+1))} (h2 : IsTP2 M) (hpos : 0 < (M.law 1).weights (Fin.last m)) (hθ : θ < 1) {v} (hv : Model.LimitedLiability v) (hbr : M.BestResponse v 1) : (M.cost 1 - M.cost 0) / (1 - θ) ≤ M.payment v 1`, where `θ = F_{0,top}/F_{1,top}`.
- Uses P-TP2-MONO, P-TP2-TOP, P-KER, P-BC(-strict) (`ThmMlrp`), P-TOP, P-RATIO (`CorCandidates`), P-UBC2 (`PropElasticity`), P-EQ1, P-EQ2 (`EqPayment`).
