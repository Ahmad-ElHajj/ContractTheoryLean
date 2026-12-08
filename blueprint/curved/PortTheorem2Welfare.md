# Blueprint: `PortTheorem2Welfare` (port of DRT Theorem 2, welfare version)

Lean file: `CurvedContracts/Results/PortTheorem2Welfare.lean`. Source: DRT Thm 2, welfare version;
PORTING #28 (G1). Stage B original: `theorem2_welfare` in `LinearContractTheory/Results/Theorem2.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_theorem2_welfare_a` | **false** | witness S₄ (or S) at `λ = ln 2` | easy |
| `port_theorem2_welfare_b` | true | `theorem2_welfare` + `N ≤ N_cur` + `ALG ≤ CUR` | easy |

## `port_theorem2_welfare_a`

### Statement

At each fixed `λ` and for every action `a`: `R_a − c_a ≤ N_λ·CURat λ`.

```lean
def port_theorem2_welfare_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (a : A), welfare M a ≤ Ncurved M lam * CURat M lam
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment (S at `λ = ln 2`: `W_1 = 7 > 1`); PORTING #28 (S). All
sources agree.

### Refutation

Witness S₄ (`PortLemma5.md`): `x = (0, 7, 16)`; action 0 is `(15/16)δ₀ + (1/16)δ₁₆` with cost `0`;
action 1 is `δ₇` with cost `1/2`.

At `λ = ln 2`:
- `Ncurved = 1` (`curvedImpl_S4 = {0}`);
- `CURat ≤ 1` (`CURat_S4_le`, see `PortTheorem2.md`).

The claim at `a = 1` gives `13/2 = W_1 ≤ 1·CURat ≤ 1`, which is false.

```lean
theorem port_theorem2_welfare_a_verdict : ¬ port_theorem2_welfare_a := by
  intro h
  have h1 := h S4 S4_setting (Real.log 2) 1
  rw [Ncurved, curvedImpl_S4, Set.ncard_singleton] at h1
  have hW : welfare S4 1 = 13/2 := by simp [welfare, expReward_S4, S4]; norm_num
  linarith [CURat_S4_le]
```

### Dependencies

The S₄ witness module (`PortLemma5.md`) and `CURat_S4_le` (`PortTheorem2.md`). No Stage C claims.

### Difficulty

Easy (about 15 lines, given the module).

## `port_theorem2_welfare_b`

### Statement

For every action `a`: `R_a − c_a ≤ N_cur·CUR`.

```lean
def port_theorem2_welfare_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ a : A, welfare M a ≤ NcurvedAny M * CUR M
```

### Expected verdict: **true**

Sources: PORTING #28(b), "trivial". All agree.

### Proof

`W_a ≤ N·ALG` (`theorem2_welfare M hM a`). Then `N·ALG ≤ N_cur·CUR`, using `N_le_NcurvedAny`,
`ALG_le_CUR`, `ALG_nonneg` and `mul_le_mul`, exactly as in `port_theorem2_b`.

### Dependencies

- Stage B: `theorem2_welfare`, `ALG_nonneg`.
- DefinitionTests: `N_le_NcurvedAny`, `ALG_le_CUR`.

### Difficulty

Easy (about 8 lines).
