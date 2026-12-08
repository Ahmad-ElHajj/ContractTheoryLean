# Blueprint: `CurvedContracts/Results/ExNonmono.lean` (main.tex Example 37, §8)

Writer: bpC.

---

## `ex_nonmono`

### Statement

Rewards `x = (0, 2, 4)`. Actions:

| action | law | cost | `R` |
|---|---|---|---|
| `O = 0` | `δ₀` | `0` | `0` |
| `A = 1` | `δ₁` | `1/5` | `2` |
| `G = 2` | `(3/5, 0, 2/5)` | `1/2` | `8/5` |

The setting is weak (A2, A3, but no A1).

At `λ = 1/2`: `Φ = (0, 2(e − 1), (4/5)(e² − 1)) ≈ (0, 3.44, 5.11)`. Under the principal's tie-break, the implemented action is:
- `O` for `α < α₁ = 1/(10(e − 1)) ≈ 0.058`;
- `A` for `α ∈ [α₁, α₂]`, with `α₂ = 3/(4(e − 1)(2e − 3)) ≈ 0.179`;
- `G` for `α > α₂`.

At `λ = 0`, `G` is never implemented.

```lean
def ex_nonmono : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsNonmonoExample M →
    IsWeakSetting M ∧
    expTransfer M (1/2) 0 = 0 ∧ expTransfer M (1/2) 1 = 2 * (Real.exp 1 - 1) ∧
    expTransfer M (1/2) 2 = 4/5 * (Real.exp 2 - 1) ∧
    |expTransfer M (1/2) 1 - 344/100| < 5/1000 ∧ |expTransfer M (1/2) 2 - 511/100| < 5/1000 ∧
    expReward M 0 = 0 ∧ expReward M 1 = 2 ∧ expReward M 2 = 8/5 ∧
    (∀ α : ℝ, 0 ≤ α →
      (Implements M (curvedWage M α (1/2)) 0 ↔ α < 1 / (10 * (Real.exp 1 - 1))) ∧
      (Implements M (curvedWage M α (1/2)) 1 ↔ 1 / (10 * (Real.exp 1 - 1)) ≤ α ∧
        α ≤ 3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3))) ∧
      (Implements M (curvedWage M α (1/2)) 2 ↔ 3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3)) < α)) ∧
    |1 / (10 * (Real.exp 1 - 1)) - 58/1000| < 5/10000 ∧
    |3 / (4 * (Real.exp 1 - 1) * (2 * Real.exp 1 - 3)) - 179/1000| < 5/10000 ∧
    ∀ α : ℝ, 0 ≤ α → ¬ Implements M (curvedWage M α 0) 2
```

### Expected verdict: **true**

Not flagged. B: exact check (`Φ(1/2) = (0, 3.43656, 5.11124)`, `α₁ = 0.058198`, `α₂ = 0.179139`); the tie-breaks at `α₁` and `α₂` match main.tex's closed interval for `A`. A: `IsWeakSetting ∧ ¬ IsSetting` (`isWeakSetting_nonmonoModel`). `bp/bpC/check.py` reproduces the numbers.

### Proof

Reduce to `nonmonoModel` (✓ `eq_nonmonoModel`, `bp/bpC/Instances.lean`). Write `e = Real.exp 1`.

1. **`IsWeakSetting`.** `isWeakSetting_nonmonoModel.1`.
2. **Transfers at `1/2`.**
   - `Φ_O = φ(0) = 0` (`curvedTransform_zero_right`).
   - `Φ_A = 2(e − 1)` (`expTransfer_nonmonoModel_half`).
   - `Φ_G = 3/5 · 0 + 2/5 · φ_{1/2}(4) = (2/5)·(e² − 1)/(1/2) = (4/5)(Real.exp 2 − 1)`. Use `expectedUtility_simplexOfFun`, `Fin.sum_univ_three`, `curvedTransform_of_ne`, and `1/2 * 4 = 2`.
3. **Numerics.** From `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`, together with `Real.exp 2 = e^2` (`Real.exp_one_pow` or `← Real.exp_add`):
   - `|2(e − 1) − 3.44| < 0.005` (value `3.43656`);
   - `|(4/5)(e² − 1) − 5.11| < 0.005` (value `5.11124`);
   - `|α₁ − 0.058| < 0.0005` (value `0.0581977`);
   - `|α₂ − 0.179| < 0.0005` (value `0.1791386`).

   Bounds `e ∈ (2.718, 2.7183)` suffice for all four.
4. **Rewards.** `expReward_nonmonoModel`.
5. **The three `Implements` equivalences at `λ = 1/2`.** Use `implements_curvedWage_iff_onUpperEnvelopeWelfare`. With `p := e − 1 > 0` and `s := 2e − 3 > 0`:
   - `Φ_A = 2p`, `Φ_G = (4/5) p (e + 1)`, and `Φ_G − Φ_A = (2/5) p s`.

   Agent lines `ℓ = (0, 2pα − 1/5, (4/5)p(e + 1)α − 1/2)`. Pairwise crossings:
   - `ℓ_A ≥ ℓ_O ⇔ α ≥ α₁ = 1/(10p)`;
   - `ℓ_G ≥ ℓ_A ⇔ α ≥ α₂ = 3/(4ps)`;
   - `ℓ_G ≥ ℓ_O ⇔ α ≥ α₃ = 5/(8p(e + 1))`.

   **Ordering.** `α₁ ≤ α₃ ≤ α₂`. Both inequalities reduce to `e ≤ 21/4`:
   - `α₁ ≤ α₃ ⇔ 8(e + 1) ≤ 50`;
   - `α₃ ≤ α₂ ⇔ 20s ≤ 24(e + 1) ⇔ 16e ≤ 84`.

   **Welfare tie-breaks** (`R − c = (0, 9/5, 11/10)`):
   - at `α₁` (`O`/`A` tie) the welfare favours `A` (`0 < 9/5`);
   - at `α₂` (`A`/`G` tie) it favours `A` (`11/10 < 9/5`).

   IR: the envelope is `≥ ℓ_O = 0`. Now the three equivalences:
   - **`Implements O ↔ α < α₁`.**
     - (←) `ℓ_O = 0 > ℓ_A`, and `0 > ℓ_G` because `α < α₁ ≤ α₃`. So `O` is the unique maximizer and the tie clause is vacuous.
     - (→) If `α ≥ α₁`, then either `ℓ_A > 0` (no longer a best response) or there is a tie at `α₁` with welfare `9/5 > 0`, which violates the tie clause.
   - **`Implements A ↔ α₁ ≤ α ≤ α₂`.**
     - (→) Best response against `O` and against `G`.
     - (←) `ℓ_A ≥ ℓ_O` and `ℓ_A ≥ ℓ_G`. Ties are only with `O` (at `α₁`) or `G` (at `α₂`), both of lower welfare. IR: `ℓ_A ≥ 0`.
   - **`Implements G ↔ α₂ < α`.**
     - (←) `ℓ_G > ℓ_A`, and `ℓ_G > ℓ_O` because `α > α₂ ≥ α₃`.
     - (→) `α ≤ α₂` gives either `ℓ_A > ℓ_G` or a tie with `A` of higher welfare.
6. **`λ = 0`.** `Φ = R = (0, 2, 8/5)` (`expTransfer_zero`). `G` is a best response only if `(8/5)α − 1/2 ≥ 2α − 1/5`, i.e. `α ≤ −3/4`, which is impossible for `α ≥ 0`.

### Lean route

- Rewrite with `implements_curvedWage_iff_onUpperEnvelopeWelfare`, unfold `OnUpperEnvelopeWelfare`, and quantify over `b : Fin 3` by `Fin.forall_fin_succ` or `fin_cases`.
- Substitute `Φ`, `R`, `c`; set `p := Real.exp 1 - 1` with `hp : 0 < p` and `he : Real.exp 1 < 21/4`.
- Each direction is a few `field_simp`/`nlinarith` goals. The crossing points are reciprocals; `div_le_iff₀` and `le_div_iff₀` with positive denominators turn them into polynomial inequalities.

### Dependencies

- `DefinitionTests` Example 37 block: `nonmonoModel`, `isWeakSetting_nonmonoModel`, `expReward_nonmonoModel`, `expTransfer_nonmonoModel_half`, `cost_nonmonoModel`, `reward_nonmonoModel`;
- `implements_curvedWage_iff_onUpperEnvelopeWelfare`, `expTransfer_zero`, `curvedTransform_of_ne`, `curvedTransform_zero_right`;
- Prelims: `expectedUtility_simplexOfFun`.

### Difficulty

Medium: casework over 3 actions × 3 equivalences, with exponential constants.

## Missing preliminaries

- ✓ **P-INST** `eq_nonmonoModel` (`bp/bpC/Instances.lean`).
- **P-E-BOUNDS** (shared with `ExConcave`): `2.718 < Real.exp 1 ∧ Real.exp 1 < 2.7183`, from the d9 lemmas.
