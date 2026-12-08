# Blueprint: `PortLinearShareWlog` (port of DRT §3, "`α ≤ 1` is w.l.o.g.")

Lean file: `CurvedContracts/Results/PortLinearShareWlog.lean`. Source: DRT §3; PORTING #7 (G1).
Stage B original: `linearShare_le_one_wlog` in `LinearContractTheory/Results/LinearShareWlog.lean`.

Both claims are expected **false**, with one shared witness, **CC** (main.tex Example 36), which
DefinitionTests already builds as `concaveModel`. A single key lemma refutes both claims. It says
that on CC every capped contract earns strictly less than `254/191`.

## Shared witness CC

`concaveModel : Model (Fin 2) (Fin 3)` in `CurvedContracts/DefinitionTests.lean`:

- outcomes `x = (0, 2, 4)`;
- action `0` = `G`: law `(3/4, 0, 1/4)`, cost `0`, so `R_G = 1`;
- action `1` = `A`: law `δ_{x=2}`, cost `1/2`, so `R_A = 2`.

Proved facts there:
- `isSetting_concaveModel`;
- `expReward_concaveModel`: `R = (1, 2)`;
- `expTransfer_concaveModel lam`: `Φ_G(λ) = φ_λ(4)/4` and `Φ_A(λ) = φ_λ(2)`;
- `payment_concaveModel`.

Welfare is `W = (1, 3/2)`.

**At `λ₀ = −3 ln 2`**, write `L = ln 2`. Then:
- `e^{λ₀ x} = 8^{−x}`;
- `φ(2) = (1 − 1/64)/(3L) = 21/(64L)`;
- `φ(4) = (1 − 1/4096)/(3L) = 1365/(4096L)`;
- `Φ_G = 1365/(16384L)` and `Φ_A = 5376/(16384L)`, so `Φ_A − Φ_G = 4011/(16384L)`.

The share `α* = (1/2)/(Φ_A − Φ_G) = 8192L/4011 = 24576L/12033 ≈ 1.4157` gives:
- a tie for the agent, both utilities equal to `α*Φ_G = 1365/8022`;
- the principal (welfare tie-break) picks `A`;
- payoff `2 − α*Φ_A = 2 − 2688/4011 = 254/191 ≈ 1.3298`.

All checked in exact arithmetic (`bp/bpD/check.py`; auditor C round 1 `witnesses.py`).

**Key identity** (proposed prelim, all `λ`, including `λ = 0`):
`φ_λ(4) = φ_λ(2)·(e^{2λ} + 1)`. Hence `Φ_G = Φ_A·(1 + u)/4` with `u := e^{2λ}`.

### Key lemma `cc_payoff_lt` (route for both refutations)

> For every `λ` and every `α ∈ [0, 1]`: `payoff concaveModel (curvedWage concaveModel α λ) < 254/191`.

Proof:
1. **Implemented action.** By A3 and limited liability (`exists_implements`, `limitedLiability_curvedWage`) some `b` is implemented, and `payoff = R_b − αΦ_b` (`payoff_eq`, `profit_curvedWage`).
2. **`b = G`.** The payoff is `1 − αΦ_G ≤ 1 < 254/191`, using `Φ_G ≥ 0` (`expTransfer_nonneg`).
3. **`b = A`.** The best-response inequality against `G` gives `αΦ_A − 1/2 ≥ αΦ_G`. That is `αΦ_A(3 − u)/4 ≥ 1/2`. Then:
   - **Case `λ ≤ −3L`.** Then `u ≤ 1/64`, and `Φ_A = φ(2) = (1 − u)/(−λ) ≤ 1/(3L) < 1/2`, using `3L > 2` (Mathlib `Real.log_two_gt_d9`). Also `0 ≤ (3 − u)/4 ≤ 3/4` and `0 ≤ α ≤ 1`, so `αΦ_A(3 − u)/4 < 1/2`. Contradiction.
   - **Case `λ > −3L`.** Then `u > 1/64`, using `Real.exp_lt_exp` and `exp(−6L) = 1/64`.
     - From `αΦ_A(3 − u)/4 ≥ 1/2 > 0` we get `3 − u > 0`.
     - Then `αΦ_A ≥ 2/(3 − u) > 2/(3 − 1/64) = 128/191`.
     - Hence the payoff `2 − αΦ_A < 254/191`.

   For `λ = 0` use `φ_0(y) = y` directly, or the identity above, which holds at `λ = 0` (`u = 1`). The case split by sign of `λ` is needed only to write `φ_λ(2) = (u − 1)/λ`.

## `port_linearShare_le_one_wlog_a`

### Statement

For every `IsSetting` model and every `λ`:
- `CURat M λ` (the sup over all `α ≥ 0`) equals the sup over `α ∈ [0, 1]`;
- some `α ∈ [0, 1]` attains it.

```lean
def port_linearShare_le_one_wlog_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    CURat M lam = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, payoff M (curvedWage M α lam) = CURat M lam
```

### Expected verdict: **false**

Sources:
- `-- EXPECTED FALSE` comment: witness CC at `λ = −3 ln 2`.
- PORTING #7(a): likely false. The claim holds for every `λ ≥ 0`, which is main.tex `prop_breaks_b_wlog`.
- Auditor C, round 1: **F**, CC exact.

All sources agree.

### Refutation

Take `M = concaveModel` (`isSetting_concaveModel`), `λ = −3 ln 2`, and use the **second
conjunct**. It gives `α ∈ [0, 1]` with `payoff (cw α λ) = CURat M λ`.

- `CURat M λ ≥ payoff (cw α* λ) = 254/191`, by `(isLUB_CURat M λ).1 ⟨α*, hα*, rfl⟩`. `isLUB_CURat` is in DefinitionTests.
  - To show that `A` is implemented at `α*`:
    - the best response is a tie: both utilities are `1365/8022`;
    - `Selected`: the profit at `A` is `254/191`, which is at least the profit at `G`, `1 − α*Φ_G = 1 − 1365/8022`;
    - IR: the utility is `≥ 0`.
  - All are rational once `α* = 8192L/4011` and `Φ = (…)/L` are substituted. Use `field_simp`, `norm_num`, and `Real.log_pos`.
- `payoff (cw α λ) < 254/191` by `cc_payoff_lt`. Only the case `λ ≤ −3L` is needed here, and `λ = −3L` is a fixed number.

So `254/191 ≤ CURat = payoff (cw α λ) < 254/191`, a contradiction.

Every hypothesis is checked:
- `IsSetting concaveModel`: proved in DefinitionTests (A1: `R = (1, 2)`, `c = (0, 1/2)`; A2: `W = (1, 3/2)`; A3; rewards `≥ 0`).
- `λ` is arbitrary.

**Simpler variant (optional).** For the fixed `λ₀`, step 3 of `cc_payoff_lt` is just "`A` is not a best response at `α ≤ 1 < α*`". The reason: `α(Φ_A − Φ_G) ≤ Φ_A − Φ_G = 4011/(16384L) < 1/2`, which needs `L > 4011/8192 ≈ 0.4896`. So only `G` is implemented, and the payoff is `1 − αΦ_G ≤ 1`.

## `port_linearShare_le_one_wlog_b`

### Statement

For every `IsSetting` model:
- `CUR M` (the sup over all `α ≥ 0` and all `λ`) equals the sup over `α ∈ [0, 1]` and all `λ`;
- some `(α, λ)` with `α ∈ [0, 1]` attains it.

```lean
def port_linearShare_le_one_wlog_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    CUR M = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (lam : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ lam : ℝ, payoff M (curvedWage M α lam) = CUR M
```

### Expected verdict: **false**

Sources:
- `-- EXPECTED FALSE` comment: CC. `CUR = 4/3`, approached as `λ → −∞`; the capped sup is `≈ 1.3188`.
- PORTING #7(b): likely false.
- Auditor C, round 1: **F**, CC (numeric: capped `1.31876 < 4/3`).

All sources agree. My own grid check also gives a capped sup of `≈ 1.3186`.

### Refutation

Take `M = concaveModel` and use the second conjunct: it gives `α ∈ [0, 1]` and `λ` with
`payoff (cw α λ) = CUR M`.

- `CUR M ≥ 254/191`, by `payoff_le_CUR M (lam := −3 ln 2) hα*` (DefinitionTests) and the computation above.
- `payoff (cw α λ) < 254/191`, by `cc_payoff_lt`, which needs **all** `λ`.

There is no need to compute `CUR = 4/3`: that value is `ex_concave_values` in `ExConcave.lean`, another writer's file, and it is not used.

**First-conjunct alternative.** It is not recommended: it would need the capped sup `≈ 1.3188` exactly.

### Dependencies (both claims)

- Stage C claims: none required.
  - ¬(a) is also a corollary of main.tex `prop_breaks_b_exceed` (`PropBreaks.lean`), if that is proved first.
  - `ex_concave_curved` (`ExConcave.lean`) contains the identity `ρ_{GA}(λ) = (1 + e^{2λ})/4`. It is optional.
- Stage B and Definition:
  - `exists_implements`, `payoff_eq`, `IsSetting.hasZeroCostAction` (Definition / Prelims);
  - `expReward_le_of_cost_eq_zero`.
- DefinitionTests:
  - `concaveModel` and its lemmas, `isLUB_CURat`, `payoff_le_CUR`;
  - `expTransfer_nonneg`, `limitedLiability_curvedWage`, `curvedTransform_of_ne`.
  - This file may import DefinitionTests: there is no cycle.
- Mathlib:
  - `Real.log_two_gt_d9`, in `Mathlib/Analysis/Complex/ExponentialBounds.lean`; the import may need adding;
  - `Real.exp_lt_exp`, `Real.exp_log`, `Real.exp_nat_mul`, `Real.add_one_le_exp`.

### Missing preliminaries

- `curvedTransform_two_mul (lam y : ℝ) : curvedTransform lam (2 * y) = curvedTransform lam y * (Real.exp (lam * y) + 1)` (not compiled; for `λ ≠ 0`, `e^{2λy} − 1 = (e^{λy} − 1)(e^{λy} + 1)` via `Real.exp_add`; for `λ = 0`, `ring`).
- `curvedTransform_neg_le (hlam : lam < 0) (hy : 0 ≤ y) : curvedTransform lam y ≤ 1 / (-lam)` (from `(e^{λy} − 1)/λ = (1 − e^{λy})/(−λ) ≤ 1/(−λ)`; not compiled).
- `CurvedContracts.payment_curvedWage`, `profit_curvedWage`, `limitedLiability_curvedWage` ✓ (DefinitionTests).

### Difficulty

- (a): medium. Fixed numbers; the work is the `concaveModel` computations at `λ = −3 ln 2`.
- (b): medium. The all-`λ` case analysis of `cc_payoff_lt` needs care with the sign of `λ` and with `exp` monotonicity.

Risk: low. The inequalities have margin: `128/191` versus the true bound at `λ = −1.374`.
