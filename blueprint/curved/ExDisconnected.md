# Blueprint: `CurvedContracts/Results/ExDisconnected.lean` (main.tex Example 20)

Writer: bpB. Labels refer to `Sec4Reduction.md` §2.

| claim | verdict | difficulty |
|---|---|---|
| `ex_disconnected` | TRUE | easy–medium (exact computation) |

---

## `ex_disconnected`

**Statement.** Every model `M` with Example 20's data satisfies all of the following:
- `M` is a weak setting;
- both actions have mean `13/10`;
- the survival differences are `0.1·(2, −3, 1)` on `[0,1)`, `[1,2)`, `[2,3)`;
- `Φ_2 − Φ_1 = 0.1 φ_λ(1)(e^λ − 1)(e^λ − 2)`;
- `Λ_2 = (−∞, 0) ∪ (log 2, ∞)`, which is not closed.

Here `c_2 > 0` is arbitrary.

```lean
def ex_disconnected : Prop :=
  ∀ M : Model (Fin 2) (Fin 4), IsDisconnectedExample M →
    IsWeakSetting M ∧ expReward M 0 = 13/10 ∧ expReward M 1 = 13/10 ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1, survival M 1 s - survival M 0 s = 2/10) ∧
    (∀ s ∈ Set.Ico (1 : ℝ) 2, survival M 1 s - survival M 0 s = -3/10) ∧
    (∀ s ∈ Set.Ico (2 : ℝ) 3, survival M 1 s - survival M 0 s = 1/10) ∧
    (∀ lam : ℝ, expTransfer M lam 1 - expTransfer M lam 0 =
      1/10 * curvedTransform lam 1 * (Real.exp lam - 1) * (Real.exp lam - 2)) ∧
    curvatureSet M 1 = Set.Iio 0 ∪ Set.Ioi (Real.log 2) ∧ ¬ IsClosed (curvatureSet M 1)
```

where

```lean
def IsDisconnectedExample (M : Model (Fin 2) (Fin 4)) : Prop :=
  M.reward = ![0, 1, 2, 3] ∧ (∀ o, (M.law 0).weights o = ![2/5, 0, 1/2, 1/10] o) ∧
    (∀ o, (M.law 1).weights o = ![1/5, 1/2, 1/10, 1/5] o) ∧ M.cost 0 = 0 ∧ 0 < M.cost 1
```

**Expected verdict: TRUE.**
- The module docstring.
- D_round1 l.235: "every exact value, threshold … checked".
- DefinitionTests pins `0 ∉ Λ_2`, `log 3 ∈ Λ_2`, `log(3/2) ∉ Λ_2`, `log(1/2) ∈ Λ_2` on the
  instance `disconnectedModel` with `c_2 = 1`.

**Proof.** Generic `M` (any `c_1 > 0`).
1. **Payment lemma.** Adapt `DefinitionTests.payment_disconnectedModel` to the hypotheses:
   - `M.payment t 0 = 2/5 t₀ + 1/2 t₂ + 1/10 t₃`;
   - `M.payment t 1 = 1/5 t₀ + 1/2 t₁ + 1/10 t₂ + 1/5 t₃`.

   Use `Model.payment`, `expectedUtility`, `Fin.sum_univ_four` and the weight hypotheses.
2. **Means:** `R_0 = 1/2·2 + 1/10·3 = 13/10`, `R_1 = 1/2 + 1/5 + 3/5 = 13/10`.
3. **`IsWeakSetting`.** Copy the proof of `isWeakSetting_disconnectedModel` (`.1`).
   - Rewards `≥ 0`.
   - A2: welfares are `13/10` and `13/10 − c_1 < 13/10`, so action `0` is the unique maximizer.
   - A3: `c_0 = 0`.
4. **Survival.** `survival M a s = ∑ j with s < x_j, w_{aj}`. For `s ∈ [0,1)` the filter is
   `{1,2,3}`; for `[1,2)` it is `{2,3}`; for `[2,3)` it is `{3}`.
   - Evaluate with `Finset.sum_filter`, `Fin.sum_univ_four`, and `if_pos`/`if_neg` from the
     bounds (e.g. `¬ s < 0` from `0 ≤ s`, `s < 1` …).
   - Values: `S_0 = (0.6, 0.6, 0.1)`, `S_1 = (0.8, 0.3, 0.2)`. Differences
     `0.2, −0.3, 0.1` ✓ (`norm_num`).
5. **Transfer difference.**
   `Φ_1 − Φ_0 = 1/2 φ(1) − 2/5 φ(2) + 1/10 φ(3)`, since `φ_λ(0) = 0`
   (`DefinitionTests.expTransfer_disconnectedModel`'s computation).
   - `λ = 0`: `1/2 − 4/5 + 3/10 = 0`, and the right-hand side has the factor `e^0 − 1 = 0`.
   - `λ ≠ 0`, with `u = e^λ`: `φ(k) = (u^k − 1)/λ`. Use
     `Real.exp_nat_mul`/`curvedTransform_of_ne` + `Real.exp_add`, or the identity
     `e^{kλ} = (e^λ)^k`. Then
     `0.5(u−1) − 0.4(u²−1) + 0.1(u³−1) = 0.1(u−1)(u−1)(u−2)`. Divide by `λ`; `φ(1) = (u − 1)/λ`.
     `field_simp; ring`.
6. **`Λ_2 = Iio 0 ∪ Ioi (log 2)`.**
   - By `R7`, action `1` is a BR at `α` iff `α(Φ_1 − Φ_0) ≥ c_1` (the other constraint is
     trivial). Since `c_1 > 0` and `α ≥ 0`, some `α` exists iff `D := Φ_1 − Φ_0 > 0`
     (`α := c_1/D`).
   - `D = 0.1 φ_λ(1)(u−1)(u−2)`, with `φ_λ(1) > 0` (`curvedTransform_pos`). So `D > 0` iff
     `(u−1)(u−2) > 0` iff `u < 1 ∨ u > 2` iff `λ < 0 ∨ λ > log 2`.
   - Use `Real.exp_lt_one`, `Real.lt_log_iff_exp_lt` / `Real.log_lt_iff_lt_exp`, and
     `mul_pos_iff`.
7. **Not closed.** `0 ∈ closure (Iio 0 ∪ Ioi (log 2))` (`closure_Iio`, `mem_closure_of_…`),
   but `0 ∉` the set (`0 < log 2`). `IsClosed.closure_eq` gives the contradiction.

**Dependencies:**
- `R7`;
- DefinitionTests `curvedTransform_pos`, `curvedTransform_of_ne`, `curvedTransform_zero_right`, and
  the `disconnectedModel` computations (as templates);
- Mathlib `Real.log_pos`, `closure_Iio'`.

**Difficulty:** easy–medium (mechanical computation).
