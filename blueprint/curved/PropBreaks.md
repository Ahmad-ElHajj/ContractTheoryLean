# Blueprint: `CurvedContracts/Results/PropBreaks.lean` (main.tex Prop 14, "What breaks")

Writer: bpB. Labels `R*`, `P*`, `F*` refer to `Sec4Reduction.md` §2.
Scratch: `/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpB/` (`check.py`: numeric checks of
the witnesses below).

| claim | verdict | difficulty |
|---|---|---|
| `prop_breaks_a` | **FALSE** (existing Lean refutation) | easy |
| `prop_breaks_a_pos` | TRUE | easy, given `F3` (medium without) |
| `prop_breaks_b` | TRUE | easy |
| `prop_breaks_b_wlog` | TRUE | easy–medium |
| `prop_breaks_b_exceed` | TRUE (witness: Example 36 at `λ = log (1/8)`) | medium |
| `prop_breaks_c_monotone` | TRUE | easy |
| `prop_breaks_c` | TRUE (witness: Example 37 at `λ = log 2`) | medium |
| `contrast_breaks_c` | TRUE | easy |
| `prop_breaks_d` | TRUE | easy |
| `prop_breaks_e` | TRUE | easy–medium |

---

## `prop_breaks_a`: FALSE

```lean
def prop_breaks_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (α : ℝ), 0 < α → StrictAnti (fun lam => expReward M a - α * expTransfer M lam a)
```

**Expected verdict: FALSE.** Sources agree:
- the `-- SUSPECT` comment;
- the module docstring;
- auditors B, D and E round 1 (F4);
- D_round1 l.76.

**Refutation (exists, sorry-free):** `AuditB.not_prop_breaks_a`
(`blueprint/curved/audit/lean/B_Refute1.lean`); also `D_Refute.lean`, `E_Scratch2.lean`.
- **Witness:** `unitModel : Model Unit Unit` with law `δ_()`, cost `0`, reward `0`; `a = ()`, `α = 1`.
- **Hypotheses:** `IsSetting` holds as in `PropCarry.md`; `0 < 1`.
- **Failure:** `Φ_()(λ) = φ_λ(0) = 0` and `R = 0`, so the function is `≡ 0`. `StrictAnti` at
  `0 < 1` gives `0 < 0`.

Port by switching the import to `CurvedContracts.Results.PropBreaks` + `LinearContractTheory.Prelims`.

---

## `prop_breaks_a_pos` (companion, `0 < R_a`)

```lean
def prop_breaks_a_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (α : ℝ), 0 < expReward M a → 0 < α →
      StrictAnti (fun lam => expReward M a - α * expTransfer M lam a)
```

**Expected verdict: TRUE.** Sources: the companion table; D_round2 l.99 and B_round2 l.99 ("`Φ_a` is
strictly increasing when `R_a > 0`").

**Proof.** It suffices that `λ ↦ Φ_a(λ)` is strictly increasing (`F3`). Then multiply by
`α > 0` and negate.

**`F3`.**
- `Φ_a(λ) = ∑_j p_j φ_λ(x_j)`.
- For `x_j = 0` the term is constant (`curvedTransform_zero_right`).
- For `x_j > 0` it is strictly increasing in `λ` (`P4`).
- `R_a > 0` gives some `j` with `p_j > 0` and `x_j > 0`.
- So `Φ_a(λ₂) − Φ_a(λ₁) = ∑_j p_j (φ_{λ₂}(x_j) − φ_{λ₁}(x_j))` is a sum of nonnegative terms
  with one strictly positive term (`Finset.sum_lt_sum`).

**`P4`** (strict monotonicity of `λ ↦ φ_λ(y)` for `y > 0`). Write `φ_λ(y) = y · s(λy)`, where `s`
is the slope of `exp` from `0`.
- For `λ₁ < λ₂`, both nonzero: `StrictConvexOn.secant_strict_mono` for `strictConvexOn_exp` at
  `a = 0`, points `λ₁ y < λ₂ y`.
- If one of them is `0`: `φ_0(y) = y`, and `y < (e^{λy} − 1)/λ` for `λ > 0` (resp. `>` for
  `λ < 0`) by `Real.add_one_lt_exp` (`t ≠ 0`).
- This is also `prop_phi_d`'s `StrictMono` conjunct (PropPhi).

**Dependencies:** `F3` (= part of `prop_laplace_a`, PropLaplace), `P4` (= part of `prop_phi_d`,
PropPhi).

**Difficulty:** easy given `F3`; medium if `P4` is proved here.

---

## `prop_breaks_b` (bounds)

```lean
def prop_breaks_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (a : A) (lam : ℝ), 0 < expReward M a →
      (∀ α : ℝ, 0 ≤ α →
        (0 ≤ expReward M a - α * expTransfer M lam a ↔
          α ≤ expReward M a / expTransfer M lam a)) ∧
      (0 ≤ lam → expReward M a / expTransfer M lam a ≤ 1) ∧
      (lam < 0 → 1 < expReward M a / expTransfer M lam a)
```

**Expected verdict: TRUE.** Sources: the module docstring; B_round1 l.207 (the `0 < R_a` guard is needed and correct).

**Proof.** `Φ := Φ_a(λ) > 0` (`F2`, `expTransfer_pos`).
1. `0 ≤ R − αΦ ↔ αΦ ≤ R ↔ α ≤ R/Φ` (`le_div_iff₀`).
2. `λ ≥ 0`: `R ≤ Φ` (`F5`), so `R/Φ ≤ 1` (`div_le_one`). `F5` holds pointwise: `y ≤ φ_λ(y)` for
   `λ ≥ 0` (`P6`, via `Real.add_one_le_exp`), then `expectedUtility_mono`.
3. `λ < 0`: `Φ < R` (`F5` strict).
   - `φ_λ(y) < y` for `y ≠ 0`, and `φ_λ(0) = 0`.
   - Some `j` has `p_j > 0` and `x_j > 0`.
   - Hence `1 < R/Φ` (`one_lt_div`).

**Dependencies:** `F2`, `F5`, `P6`. **Difficulty:** easy.

---

## `prop_breaks_b_wlog` (`λ ≥ 0`: `α ∈ [0,1]` is without loss)

```lean
def prop_breaks_b_wlog : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ, 0 ≤ lam →
    CURat M lam = sSup {payoff M (curvedWage M α lam) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)}
```

**Expected verdict: TRUE.** Sources: the module docstring; B_round1 l.197 ("Faithful, and true");
PORTING #7 ("(a) holds for every λ ≥ 0").

**Proof.** Let `S` be the set over `α ≥ 0` and `S₀` the set over `[0, 1]`.
- `S₀ ⊆ S`, both are nonempty (`α = 0`), and both are bounded above (`payoff_le`).
1. **`α ≥ 1` gives `payoff ≤ 0`.**
   - Use `payoff_nonpos_of_forall`.
   - At an implemented `b`, the profit is `R_b − αΦ_b` (`R6`).
   - `R_b − αΦ_b ≤ R_b − Φ_b ≤ 0`, because `Φ_b ≥ R_b ≥ 0` (`F5` with `λ ≥ 0`) and `α ≥ 1`.
2. **`payoff(0) ≥ 0`.**
   - Use `payoff_nonneg_of_forall`.
   - The profit at `α = 0` is `R_b ≥ 0`.
3. **`sSup S ≤ sSup S₀`** (`csSup_le`). For `α ≤ 1` the payoff is in `S₀` (`le_csSup`). For `α > 1`:
   `payoff ≤ 0 ≤ payoff(0) ≤ sSup S₀`.
4. **`sSup S₀ ≤ sSup S`** by `csSup_le_csSup`.

**Dependencies:** `R6`, `F5`; Prelims `payoff_nonneg_of_forall`, `payoff_nonpos_of_forall`, `payoff_le`;
DefinitionTests `isLUB_CURat`.

**Difficulty:** easy–medium.

---

## `prop_breaks_b_exceed` (`λ < 0`: an optimal `α > 1` that beats every `α ∈ [0,1]`)

```lean
def prop_breaks_b_exceed : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧
    ∃ lam : ℝ, lam < 0 ∧ ∃ α : ℝ, 1 < α ∧ payoff M (curvedWage M α lam) = CURat M lam ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, payoff M (curvedWage M β lam) < CURat M lam
```

**Expected verdict: TRUE.**
- B_round1 l.197: Ex 36 at `λ = −3`, `α ≈ 2.0066`.
- PORTING witness CC at `λ = −3 ln 2`, `α = 24576 ln 2/12033 ≈ 1.416`, `CURλ = 254/191`.

**Witness.** `concaveModel` (DefinitionTests, = main.tex Example 36), with `n = 2`, `m = 3`.
- Rewards `x = (0, 2, 4)`.
- Action `G = 0`: law `(3/4, 0, 1/4)`, cost `0`.
- Action `A = 1`: law `δ_1`, cost `1/2`.
- `R = (1, 2)`, welfare `(1, 3/2)`.

Take `λ = Real.log (1/8) = −3 log 2` (so `e^{λ x} = 8^{−x}`) and
`α = α_A := (1/2)/(Φ_A − Φ_G) = −8192 λ / 12033 = 24576 log 2/12033 ≈ 1.4157`.

**Checks** (numerically confirmed in `check.py`: grid maximum 1.329842 at α ≈ 1.41568; maximum
over `[0, 1]` = 1):
1. **`IsSetting`:** `DefinitionTests.isSetting_concaveModel` ✓.
2. **`λ < 0`:** `Real.log_neg` (`1/8 < 1`).
3. **Transfers.**
   - `curvedTransform_log_natCast` with `b = 1/8` gives `φ(2) = (1/64 − 1)/λ` and
     `φ(4) = (1/4096 − 1)/λ`.
   - Hence `Φ_A = −(63/64)/λ = 21/(64 log 2)` and `Φ_G = φ(4)/4 = 1365/(16384 log 2)`.
   - `Φ_A − Φ_G = 12033/(16384 · 3 log 2) > 0`.
   - Use `DefinitionTests.expTransfer_concaveModel`.
4. **`1 < α`** ⇔ `log 2 > 12033/24576 ≈ 0.4896`: `Real.log_two_gt_d9`.
5. **Payoff at `α` is `254/191`.**
   - At `α`, `G` and `A` tie for the agent: `αΦ_A − 1/2 = αΦ_G`.
   - The principal gets `U_A = 2 − αΦ_A = 2 − 2/(3 − 1/64) = 254/191` from `A`, and
     `U_G = 1 − αΦ_G = U_A − 1/2` from `G`.
   - So `A` is implemented (IR: `αΦ_G ≥ 0`), and `payoff = 254/191` (`payoff_eq`).
6. **`CURat = 254/191`** (`isLUB_CURat` + `IsLUB.csSup_eq` or `le_antisymm`). Every `β ≥ 0`
   implements some `b` (`exists_implements`), and `payoff(β) = profit_b(β)`.
   - If `b = G`: `1 − βΦ_G ≤ 1 < 254/191`.
   - If `b = A`: `A` is a BR at `β`, so `β(Φ_A − Φ_G) ≥ 1/2`, i.e. `β ≥ α`. Hence
     `2 − βΦ_A ≤ 2 − αΦ_A = 254/191`.

   Together with step 5, the sup is attained at `α`.
7. **`∀ β ∈ [0,1]`:** `β ≤ 1 < α`, so `A` is not a BR (strict inequality) and the implemented
   action is `G`. Then `payoff = 1 − βΦ_G ≤ 1 < 254/191`.

**Lean tips.**
- Set `L := Real.log 2`, with `Real.log (1/8) = −3 L` (`Real.log_inv`, `Real.log_pow`).
- Keep `Φ`'s as `c/L` and clear denominators with `field_simp`.
- The two-action case analysis is `fin_cases b`.

**Dependencies:** DefinitionTests `concaveModel`, `isSetting_concaveModel`,
`expTransfer_concaveModel`, `curvedTransform_log_natCast`, `isLUB_CURat`; Prelims `payoff_eq`,
`exists_implements`; `R6`, `R7`, `R12` (optional).

**Difficulty:** medium (exact arithmetic).

---

## `prop_breaks_c_monotone` (weak setting)

```lean
def prop_breaks_c_monotone : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsWeakSetting M →
    (∀ (α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (linearWage M α) a → Implements M (linearWage M α') a' →
        expReward M a ≤ expReward M a') ∧
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (curvedWage M α lam) a → Implements M (curvedWage M α' lam) a' →
        expTransfer M lam a ≤ expTransfer M lam a'
```

**Expected verdict: TRUE.** Sources: the module docstring; D_round1 l.135 ("true and not vacuous").

**Proof.** `Implements` gives `BestResponse` (`.1.1`).
1. Stage B `expReward_le_of_bestResponse_linearWage hαα' ha.1.1 ha'.1.1`.
2. `R9`, i.e. the same lemma on `G_λ`.

No setting hypothesis is used.

**Difficulty:** easy.

---

## `prop_breaks_c` (expected reward and welfare can fall as `α` rises; weak setting)

```lean
def prop_breaks_c : Prop :=
  ∃ (n m : ℕ) (M : Model (Fin n) (Fin m)), IsWeakSetting M ∧
    ∃ (lam α α' : ℝ) (a a' : Fin n), 0 < lam ∧ 0 ≤ α ∧ α < α' ∧
      Implements M (curvedWage M α lam) a ∧ Implements M (curvedWage M α' lam) a' ∧
      expReward M a' < expReward M a ∧ welfare M a' < welfare M a
```

**Expected verdict: TRUE.** Sources: the module docstring; main.tex Example 37; `ex_nonmono` (ExNonmono,
other writer) at `λ = 1/2`.

**Witness** (chosen for exact arithmetic, instead of `ex_nonmono`'s `λ = 1/2`).
`DefinitionTests.nonmonoModel` (= Example 37), with `n = m = 3`.
- Rewards `x = (0, 2, 4)`.
- `O = 0`: `δ_0`, cost `0`.
- `A = 1`: `δ_1`, cost `1/5`.
- `G = 2`: `(3/5, 0, 2/5)`, cost `1/2`.
- `R = (0, 2, 8/5)`, `W = (0, 9/5, 11/10)`.

Take `λ = L := Real.log 2`, `α = L/12`, `α' = L/5`, `a = A = 1`, `a' = G = 2`.

**Checks** (numerically in `check.py`):
1. **`IsWeakSetting`:** `DefinitionTests.isWeakSetting_nonmonoModel.1` ✓.
2. **Order:** `0 < L`, `0 ≤ L/12 < L/5`.
3. **Transfers.** With `e^{Lx} = 2^x` (`curvedTransform_log_natCast`, `b = 2`):
   `Φ_O = 0`, `Φ_A = 3/L`, `Φ_G = (2/5)(15/L) = 6/L`.
4. **Utilities at `α = L/12`:** `(0, 1/4 − 1/5, 1/2 − 1/2) = (0, 1/20, 0)`. `A` is the unique BR,
   hence `Selected`, and IR holds (`1/20 ≥ 0`). So `Implements` `A`.
5. **Utilities at `α' = L/5`:** `(0, 3/5 − 1/5, 6/5 − 1/2) = (0, 2/5, 7/10)`. `G` is the unique BR,
   and IR holds. So `Implements` `G`.
6. **`R_G = 8/5 < 2 = R_A`** and **`W_G = 11/10 < 9/5 = W_A`**.

A unique BR gives `Implements`: `Selected` needs `∀ j, BR j → profit j ≤ profit a`, and `j = a`
is forced. Use `R12`, or unfold `Implements`/`Model.Selected` and `fin_cases`.

**Dependencies:** DefinitionTests `nonmonoModel`, `isWeakSetting_nonmonoModel`,
`expReward_nonmonoModel`, `curvedTransform_log_natCast`; `R6`.

**Difficulty:** medium (computation).

---

## `contrast_breaks_c` (A1–A3: expected reward is monotone in `α`)

```lean
def contrast_breaks_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      Implements M (curvedWage M α lam) a → Implements M (curvedWage M α' lam) a' →
        expReward M a ≤ expReward M a'
```

**Expected verdict: TRUE.** Sources: B_round1 l.255 ("from `prop_carry_c` and A1"); PORTING #12
("the R-version of the first conjunct").

**Proof.**
- `prop_carry_c`'s second conjunct, applied to the BR parts `.1.1`, gives `c_a ≤ c_{a'}`.
- Then `hM.noDominatedActions.cost_le_iff.1` (Prelims `NoDominatedActions.cost_le_iff`) gives
  `R_a ≤ R_{a'}`.

**Dependencies:** `prop_carry_c` (PropCarry), or its two-line argument inline. **Difficulty:** easy.

---

## `prop_breaks_d` (ex-post affordability can fail with `α ≤ 1`)

```lean
def prop_breaks_d : Prop :=
  ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ lam y : ℝ, 0 ≤ y ∧ y < α * curvedTransform lam y
```

**Expected verdict: TRUE.** Source: the module docstring.

**Witness:** `α = 1`, `λ = 1`, `y = 1`. Then `φ_1(1) = e − 1 > 1`, since `e > 2`
(`Real.exp_one_gt_d9`). Alternatively `λ = log 2`: `φ = 1/log 2 > 1` (`Real.log_two_lt_d9`).

**Difficulty:** easy.

---

## `prop_breaks_e` (shift invariance)

```lean
def prop_breaks_e : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ s : ℝ,
    (∀ a : A, 0 ∈ curvatureSet (shiftedModel M s) a ↔ 0 ∈ curvatureSet M a) ∧
    (∀ (α : ℝ) (a : A),
      (shiftedModel M s).payment (linearWage (shiftedModel M s) α) a =
        M.payment (linearWage M α) a + α * s) ∧
    (∀ (lam : ℝ) (a : A), lam ∈ curvatureSet (shiftedModel M s) a ↔ lam ∈ curvatureSet M a) ∧
    ∀ (α lam : ℝ) (a : A),
      M.BestResponse (curvedWage M α lam) a ↔
        (shiftedModel M s).BestResponse
          (curvedWage (shiftedModel M s) (α * Real.exp (-(lam * s))) lam) a
```

**Expected verdict: TRUE.** Sources: the module docstring; B_round1 l.254 ("verified by hand").

**Proof.** `shiftedModel M s` has `M`'s law and cost. Its payment is `M.payment` (by `rfl`), and
its rewards are `x + s`. The sign of `s` is arbitrary, and nothing needs `x + s ≥ 0`.
1. **Payment of curved contracts.** By `P1` (`curvedTransform_add`, valid for all reals),
   `φ_λ(x_j + s) = φ_λ(s) + e^{λs} φ_λ(x_j)`. Hence for every `β`:
   `(shifted).payment (curvedWage shifted β λ) a = β φ_λ(s) + (β e^{λs}) Φ_a(λ)`.
   Use `payment_const_add`/`payment_add_smul` (Prelims) or a direct `Finset` computation with
   `(M.law a).total_of_fintype`.
2. **Conjunct 4.** Take `β = α e^{−λs}`. Then `β e^{λs} = α` (`Real.exp_neg`, `mul_inv_cancel₀`), so
   `(shifted).payment(cw β λ) a = M.payment (cw α λ) a + αe^{−λs}φ_λ(s)`. The constant does not
   depend on `a`. Apply `bestResponse_iff_of_payment_eq_add` (Prelims).
3. **Conjunct 3.**
   - (→) A BR at `β ≥ 0` in the shifted model gives a BR in `M` at `α = β e^{λs} ≥ 0`, by
     conjunct 4 read backwards.
   - (←) A BR in `M` at `α ≥ 0` gives a shifted BR at `β = α e^{−λs} ≥ 0`.
4. **Conjunct 1** is conjunct 3 at `λ = 0`.
5. **Conjunct 2.** `linearWage (shifted) α j = α x_j + α s`. `payment` is linear, and the total
   mass is `1`.

**Dependencies:** `P1` ✓ (compiled, `Reduction.lean`); Prelims `bestResponse_iff_of_payment_eq_add`,
`payment_const_add`. Cf. `prop_noise` (PropNoise), the same mechanism with random `Z`.

**Difficulty:** easy–medium.
