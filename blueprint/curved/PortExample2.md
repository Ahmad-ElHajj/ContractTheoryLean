# Blueprint: `PortExample2` (port of DRT Example 2; PORTING's witness X2)

Lean file: `CurvedContracts/Results/PortExample2.lean`. Source: DRT Ex 2; PORTING #49 (G1).
Stage B original: `example2` in `LinearContractTheory/Results/Example2.lean`.

This file is the **hub for witness X2**. Its "every curved contract earns `< 5/3`" fact refutes the
six "attained" ports:
- `port_optimalContract_exists_b`;
- `port_proposition5_b`, `port_lemma7_b`, `port_proposition6_b`, `port_proposition7_b`,
  `port_proposition8_b`.

Prove the reusable lemmas below **before** the conjunction, and export them.

## `port_example2`

### Statement

In DRT's Example 2 (`x = (1, 3)`, action `i` gives outcome `i` surely, `c = (0, 4/3)`):
- the contract `(0, 4/3)` implements `a₂` with payoff `5/3 = OPT`;
- `CUR = 5/3`, yet every curved contract earns strictly less than `5/3`;
- for every `λ`, `CURat λ = max(1, U(λ))` with `U(λ) = 5/3 − (4/3)/(e^{2λ} + e^λ)`;
- `α = 0` implements `a₁` with payoff `1`;
- `α_λ = (4/3)/(φ_λ(3) − φ_λ(1))` implements `a₂` with payoff `U(λ)`.

```lean
def port_example2 : Prop :=
  ∀ M : Model (Fin 2) (Fin 2), IsExample2 M →
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ CUR M = 5/3 ∧
    (∀ α lam : ℝ, 0 ≤ α → payoff M (curvedWage M α lam) < 5/3) ∧
    (∀ lam : ℝ, CURat M lam = max 1 (5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam))) ∧
    (∀ lam : ℝ, Implements M (curvedWage M 0 lam) 0 ∧ payoff M (curvedWage M 0 lam) = 1) ∧
    ∀ lam : ℝ,
      Implements M (curvedWage M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) 1 ∧
        payoff M (curvedWage M (4/3 / (curvedTransform lam 3 - curvedTransform lam 1)) lam) =
          5/3 - 4/3 / (Real.exp (2 * lam) + Real.exp lam)
```

### Expected verdict: **true**

Sources:
- PORTING #49 (likely true; checked numerically at `λ ∈ {−1, 0, 1, 3, 10}`);
- my re-check at `λ ∈ {−2, −0.5, 0.3, 1, 3}`: the payoff at `α_λ` matches `U(λ)` to 1e-15.

All sources agree. Note `U(λ)` can be negative (`λ ≪ 0`), where `CURat = 1`.

### Proof

From `IsExample2 M` (as in Stage B `example2`'s proof):
- `M.payment t 0 = t 0` and `M.payment t 1 = t 1`;
- `R = (1, 3)`, `c = (0, 4/3)`;
- the model satisfies `IsSetting`, `IsOrderedSetting` and `MLRP`. `AuditC.X2M_ordered` and
  `AuditC.X2M_mlrp` (`audit/lean/C_C_RefuteX2.lean`) prove this for the concrete `X2M`; for an
  arbitrary `M` with `IsExample2 M`, redo the same `fin_cases` computations.

Write `φ_k := φ_λ(k)`. Then `φ_1 > 0` (`curvedTransform_pos`) and `φ_3 > φ_1`
(`curvedTransform_strictMono`).

**Key identity.** `φ_1/(φ_3 − φ_1) = 1/(e^{2λ} + e^λ)`.
- By `curvedTransform_add` ✓: `φ_λ(3) = φ_λ(1 + 2) = φ_1 + e^λ·φ_λ(2)` and
  `φ_λ(2) = φ_1 + e^λφ_1`.
- So `φ_3 − φ_1 = φ_1(e^λ + e^{2λ})`, using `Real.exp_add` or `Real.exp_nat_mul` for
  `e^{2λ} = (e^λ)²`.
- This holds for every `λ`, including `λ = 0`, with no case split.

**Conjuncts 1–3.** Stage B `example2 M hM`: `.1`, `.2.1` and `.2.2.1`.

**Conjunct 7** (`α = 0`, any `λ`). `cw 0 λ = 0` (`curvedWage_zero_share`). Utilities are
`(0, −4/3)`, so 0 is the unique best response, IR holds, and the payoff is `R_0 = 1`.

**Conjunct 8** (`α_λ := (4/3)/(φ_3 − φ_1)`).
- Utilities: `U_0 = α_λφ_1` and `U_1 = α_λφ_3 − 4/3 = α_λφ_1`, a tie.
- Profits: `1 − α_λφ_1` versus `3 − α_λφ_3`. Their difference is
  `profit_1 − profit_0 = 2 − α_λ(φ_3 − φ_1) = 2/3 > 0`. So `Selected` picks 1, and IR holds:
  `U_1 = α_λφ_1 ≥ 0`.
- Payoff: `3 − α_λφ_3 = 3 − (4/3)(1 + φ_1/(φ_3 − φ_1)) = 5/3 − (4/3)/(e^{2λ} + e^λ)`.

**Conjunct 5** (the strict bound; **export it as a lemma**).
- Let `α ≥ 0`, and let `a` be implemented (A3 + LL: `exists_implements`).
- If `a = 0`: payoff `= 1 − αφ_1 ≤ 1 < 5/3`.
- If `a = 1`: BR against 0 gives `α(φ_3 − φ_1) ≥ 4/3`. So `α > 0`, and
  `αφ_3 = α(φ_3 − φ_1) + αφ_1 ≥ 4/3 + αφ_1 > 4/3`. Hence payoff `= 3 − αφ_3 < 5/3`.

This is exactly the `nlinarith` argument of `AuditC.port_lemma7_b_false`.

**Conjunct 6** (`CURat λ = max 1 U(λ)`). Show `IsGreatest` of the defining set, then
`IsGreatest.csSup_eq`.
- *Membership:* `max 1 U` is attained by `α = 0` (payoff 1) or by `α_λ` (payoff `U`). Case on
  `le_total`.
- *Upper bound:* let `a` be implemented at `α`.
  - `a = 0` ⇒ payoff `≤ 1`.
  - `a = 1` ⇒ `α ≥ α_λ` (BR), so payoff `= 3 − αφ_3 ≤ 3 − α_λφ_3 = U(λ)`.

**Conjunct 4** (`CUR = 5/3`).
- `≤`: by conjunct 5, every element of the defining set is `< 5/3` (`isLUB_CUR`).
- `≥`: for `η > 0`, choose `λ := log(4/(3η) + 1)`. Then `e^λ > 4/(3η)`, so `U(λ) > 5/3 − η`, and
  `U(λ) ≤ CURat λ ≤ CUR` (`CURat_le_CUR`). Conclude with `le_of_forall_pos_lt_add`.
- Or: `CUR = sSup` with `IsLUB` via `isLUB_iff_le_iff` / `Real.isLUB_sSup`.

### Lean route

1. Local helper section `Example2Facts` (export these, since other files import them):
   ```lean
   variable {M : Model (Fin 2) (Fin 2)} (hM : IsExample2 M)
   lemma payment_ex2 (t : Fin 2 → ℝ) : M.payment t 0 = t 0 ∧ M.payment t 1 = t 1
   lemma expReward_ex2 : expReward M 0 = 1 ∧ expReward M 1 = 3
   lemma isSetting_ex2 : IsSetting M
   lemma isOrderedSetting_ex2 : IsOrderedSetting M
   lemma mlrp_ex2 : MLRP M
   lemma phi_ratio (lam : ℝ) :
       curvedTransform lam 1 / (curvedTransform lam 3 - curvedTransform lam 1) =
         1 / (Real.exp (2 * lam) + Real.exp lam)
   theorem payoff_curvedWage_lt_ex2 {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
       payoff M (curvedWage M α lam) < 5/3
   theorem CUR_ex2 : CUR M = 5/3
   ```
2. Assemble the eight conjuncts.

To instantiate the refutations, a concrete model is needed. Reuse `AuditC.X2M` from
`audit/lean/C_C_RefuteX2.lean` (`law i := StdSimplex.single i`, `cost := ![0, 4/3]`,
`reward := ![1, 3]`) with `isExample2_X2M : IsExample2 X2M := ⟨rfl, rfl, rfl, rfl⟩`. Put `X2M` in
this file, or in a shared `CurvedContracts/Witnesses/X2.lean`.

### Dependencies

- **Stage B:** `example2` (conjuncts 1–3: `OPT = 5/3`, `Implements ![0,4/3] 1`); Prelims
  `exists_implements`, `payoff_eq`.
- **DefinitionTests:** `curvedTransform_pos`, `curvedTransform_strictMono`,
  `curvedWage_zero_share`, `isLUB_CURat`, `isLUB_CUR`, `CURat_le_CUR`, `payment_curvedWage`.
- **Existing Lean:** `audit/lean/C_C_RefuteX2.lean` (`X2M`, `X2M_ordered`, `X2M_mlrp`,
  `curvedTransform_one_pos`).
- **Stage C claims:** none.
- **Used by:** `PortOptimalContractExists` (b), `PortProposition5` (b), `PortProposition6` (b),
  `PortProposition7` (b), `PortProposition8` (b). (`PortLemma7` (b) has its own proof.)

### Missing preliminaries

`curvedTransform_add` ✓ (`MlrpGap.md` appendix).

### Difficulty

Medium (about 200 lines). Risks:
- the `sSup` computations (conjuncts 4 and 6), which need care with `IsGreatest` and `IsLUB`;
- the `max` case split.

There is no mathematical risk.
