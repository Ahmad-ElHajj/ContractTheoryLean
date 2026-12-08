# Blueprint: `PortTheorem2` (port of DRT Theorem 2)

Lean file: `CurvedContracts/Results/PortTheorem2.lean`. Source: DRT Thm 2; PORTING #27 (G1).
Stage B original: `theorem2` in `LinearContractTheory/Results/Theorem2.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_theorem2_a` | **false** | witness S₄ (or S) at `λ = ln 2` | easy |
| `port_theorem2_b` | true | DRT `theorem2` + `N ≤ N_cur` + `ALG ≤ CUR` | easy |

## `port_theorem2_a`

### Statement

At each fixed curvature `λ`: `OPT ≤ N_λ·CURat λ` and `N_λ ≤ n`.

```lean
def port_theorem2_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    OPT M ≤ Ncurved M lam * CURat M lam ∧ Ncurved M lam ≤ Fintype.card A
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment: S at `λ = ln 2`, `OPT = 7`, `N_λ = 1`, `CURat = 1`;
- PORTING #27 (S);
- main.tex Thm 31(c) implies `¬(a)`.

All sources agree.

### Witness S₄ (see `PortLemma5.md`)

- Outcomes `x = (0, 7, 16)`; action 0: `(15/16)δ₀ + (1/16)δ₁₆`, cost `0`; action 1: `δ₇`, cost `1/2`.
- `L = ln 2`: `Φ_0 = 65535/(16L) > Φ_1 = 127/L`, so action 1 is never a curved best response at `L`.
- `curvedImpl = {0}`, so `Ncurved = 1`.

PORTING's original S (`x = (0, 8, 16)`, `c = (0, 1)`, `OPT = 7`) works the same way; S₄ is preferred
only to share one module with `PortTheorem4`.

**`CURat S₄ L ≤ 1`.**
- `CURat` is the least upper bound (`DefinitionTests.isLUB_CURat`).
- Take any `α ≥ 0`. Some action is implemented (A3 + LL: `exists_implements`), and it is not 1, so
  it is 0.
- So `payoff = R_0 − αΦ_0 ≤ 1` (`payoff_eq`, `profit_curvedWage`, `Φ_0 ≥ 0`).

**`OPT S₄ ≥ 13/2`.** Take `t := Pi.single 1 (1/2)` (pay `1/2` at `x = 7`).
- Payments are `(0, 1/2)`, so utilities are `(0, 0)`, a tie.
- Profits are `(1, 13/2)`, so `Implements t 1`, and IR holds (`0 ≥ 0`).
- `payoff t = 13/2`, and `t` is LL, so `13/2 ≤ OPT` (`payoff_le_OPT`).

Alternatively use `implements_of_full_extraction` (Prelims): action 1 is a best response with utility
0, and it maximizes welfare.

### Refutation

The claim gives `OPT ≤ 1·CURat ≤ 1 < 13/2 ≤ OPT`. Only `Ncurved = 1` is needed: `curvedImpl_S4`,
then `Set.ncard_singleton`.

### Lean route

Use the shared witness module (`PortLemma5.md`): `S4`, `pay_S4`, `S4_setting`,
`expTransfer_S4_log2`, `not_bestResponse_S4`, `curvedImpl_S4`. Add:

```lean
lemma CURat_S4_le : CURat S4 (Real.log 2) ≤ 1
lemma OPT_S4_ge : 13/2 ≤ OPT S4
```

Then:

```lean
theorem port_theorem2_a_verdict : ¬ port_theorem2_a := by
  intro h
  have h1 := (h S4 S4_setting (Real.log 2)).1
  rw [Ncurved, curvedImpl_S4, Set.ncard_singleton] at h1
  linarith [CURat_S4_le, OPT_S4_ge]
```

### Dependencies

- Stage C claims: none.
- Stage B Prelims: `exists_implements`, `payoff_eq`, `payoff_le_OPT`, and
  `implements_of_full_extraction` (optional).
- DefinitionTests: `isLUB_CURat`, `profit_curvedWage`, `expTransfer_nonneg`.

### Difficulty

Easy (about 40 lines on top of the S₄ module).

## `port_theorem2_b`

### Statement

Over all curvatures: `OPT ≤ N_cur·CUR` and `N_cur ≤ n`, where `N_cur` counts the actions implemented
by some curved contract with `α ∈ [0, 1]`.

```lean
def port_theorem2_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    OPT M ≤ NcurvedAny M * CUR M ∧ NcurvedAny M ≤ Fintype.card A
```

### Expected verdict: **true**

Sources: PORTING #27(b), "trivial". All agree.

### Proof

1. Stage B `theorem2 M hM`: `OPT ≤ N·ALG`.
2. `N ≤ N_cur` (`DefinitionTests.N_le_NcurvedAny`), `ALG ≤ CUR` (`DefinitionTests.ALG_le_CUR`),
   `0 ≤ ALG` (`ALG_nonneg hM.1`), and `0 ≤ N_cur`. So `N·ALG ≤ N_cur·CUR`, by
   `mul_le_mul (Nat.cast_le.2 _) _ ALG_nonneg (Nat.cast_nonneg _)`.
3. `N_cur ≤ card A`: `NcurvedAny M = (⋃ λ, curvedImpl M λ).ncard ≤ Nat.card A`
   (`Set.ncard_le_card`, exactly as in Prelims `N_le_card`).

### Lean route

```lean
theorem port_theorem2_b_verdict : port_theorem2_b := by
  intro A O _ _ M hM
  have h2 := (theorem2 M hM).1
  have hN : (N M : ℝ) ≤ NcurvedAny M := by exact_mod_cast DefinitionTests.N_le_NcurvedAny M
  have hA := DefinitionTests.ALG_le_CUR M
  have h0 := ALG_nonneg hM.1 (M := M)
  refine ⟨h2.trans (mul_le_mul hN hA h0 (Nat.cast_nonneg _)), ?_⟩
  -- as in Prelims `N_le_card`
  rw [NcurvedAny, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _
```

### Dependencies

- Stage B: `theorem2`, `ALG_nonneg`, and the proof pattern of `N_le_card`.
- DefinitionTests: `N_le_NcurvedAny`, `ALG_le_CUR`.
- Stage C claims: none.

### Missing preliminaries

```lean
theorem NcurvedAny_le_card [Fintype A] [Fintype O] (M : Model A O) :
    NcurvedAny M ≤ Fintype.card A
```

`PortTheorem2Welfare` also uses it.

### Difficulty

Easy (about 15 lines).
