# Blueprint: `PortTheorem4` (port of DRT Theorem 4)

Lean file: `CurvedContracts/Results/PortTheorem4.lean`. Source: DRT Thm 4; PORTING #31 (G1).
Stage B original: `theorem4` in `LinearContractTheory/Results/Theorem4.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_theorem4_a` | **false** | witness S₄ at `λ = ln 2`, `H = 8`, using the claim's own `K ≤ ⌈log₂ H⌉` | easy |
| `port_theorem4_b` | true | `theorem4` + `ALG ≤ CUR` | easy |

## `port_theorem4_a`

### Statement

If every expected reward lies in `[1, H)`, then for every curvature `λ`:
- `W_a ≤ 2K·CURat λ` for every `a`;
- `OPT ≤ 2K·CURat λ`;
- `K ≤ ⌈log₂ H⌉`,

where `K = rewardBuckets M` counts the nonempty buckets `[2^k, 2^{k+1})` of expected rewards.

```lean
def port_theorem4_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ H : ℝ, (∀ a, expReward M a ∈ Set.Ico 1 H) → ∀ lam : ℝ,
      (∀ a, welfare M a ≤ 2 * rewardBuckets M * CURat M lam) ∧
        OPT M ≤ 2 * rewardBuckets M * CURat M lam ∧ rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment (S with `H = 16` at `λ = ln 2`: `K = 2`,
`W_1 = 7 > 4 = 2K·CURat`); PORTING #31 (S). All sources agree.

### Witness

**Preferred: S₄ with `H = 8`** (`PortLemma5.md`).
- `x = (0, 7, 16)`; action 0 is `(15/16)δ₀ + (1/16)δ₁₆` with cost `0`; action 1 is `δ₇` with cost
  `1/2`.
- `R = (1, 7) ∈ [1, 8)`, `W = (1, 13/2)`.
- At `λ = ln 2`, `CURat ≤ 1` (`CURat_S4_le`) and `CURat ≥ 0`, since `payoff(cw 0) = R_0 = 1`.

Suppose the claim holds at `(S₄, H = 8, ln 2)`. Its third conjunct gives
`K ≤ ⌈log₂ 8⌉₊ = 3`. So its first conjunct at `a = 1` gives `13/2 ≤ 2K·CURat ≤ 2·3·1 = 6`, which
is false.

This avoids computing `K`. (In fact `K = 2`, buckets `{0, 2}`.) PORTING's S needs `H > 8`, hence
`⌈log₂ H⌉ ≥ 4`; there `2·4·1 = 8 > 7`, so the third conjunct is too weak. With S one must compute
`K = |{0, 3}| = 2` exactly. That also works, but S₄ is cheaper.

**`⌈log₂ 8⌉₊ = 3`.** Use `Real.logb 2 8 = 3`: write `8 = 2^3`, then `Real.logb_pow` (or
`Real.logb_self_rpow`) and `Real.logb_self_eq_one`. Then `Nat.ceil_natCast`.

### Lean route

```lean
theorem port_theorem4_a_verdict : ¬ port_theorem4_a := by
  intro h
  have hR : ∀ a, expReward S4 a ∈ Set.Ico 1 8 := by
    intro a; fin_cases a <;> simp [expReward_S4] <;> norm_num
  obtain ⟨hW, -, hK⟩ := h S4 S4_setting 8 hR (Real.log 2)
  have hlog : ⌈Real.logb 2 8⌉₊ = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
  have hK3 : (rewardBuckets S4 : ℝ) ≤ 3 := by exact_mod_cast hlog ▸ hK
  have hC := CURat_S4_le            -- ≤ 1
  have hC0 : 0 ≤ CURat S4 (Real.log 2) := …   -- payoff (cw 0) ≤ CURat, payoff = 1
  have h1 := hW 1                   -- 13/2 ≤ 2 K CURat
  nlinarith [...]
```

`CURat ≥ 0`: `(DefinitionTests.isLUB_CURat _ _).1 ⟨0, le_rfl, rfl⟩`, plus `payoff(cw 0) = 1 ≥ 0`.
Alternatively `0 ≤ payoff` because the zero contract implements action 0 (`payoff_eq`).

### Dependencies

- The S₄ witness module (`PortLemma5.md`) and `CURat_S4_le` (`PortTheorem2.md`).
- Mathlib: `Real.logb_pow`, `Real.logb_self_eq_one`, `Nat.ceil_natCast`.
- No Stage C claims.

### Difficulty

Easy (about 30 lines, given the module).

## `port_theorem4_b`

### Statement

As (a), with `CUR` in place of `CURat λ`.

```lean
def port_theorem4_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ H : ℝ, (∀ a, expReward M a ∈ Set.Ico 1 H) →
      (∀ a, welfare M a ≤ 2 * rewardBuckets M * CUR M) ∧
        OPT M ≤ 2 * rewardBuckets M * CUR M ∧ rewardBuckets M ≤ ⌈Real.logb 2 H⌉₊
```

### Expected verdict: **true**

Sources: PORTING #31(b), "trivial, `ALG ≤ CUR`". All agree.

### Proof

Stage B `theorem4 M hM hR` gives:
- `W_a ≤ 2K·ALG`;
- `OPT ≤ 2K·ALG`;
- `K ≤ ⌈log₂ H⌉`.

Multiply `ALG ≤ CUR` (`DefinitionTests.ALG_le_CUR`) by `2K ≥ 0` (`mul_le_mul_of_nonneg_left`,
`by positivity`). The third conjunct is unchanged.

### Dependencies

- Stage B: `theorem4`.
- DefinitionTests: `ALG_le_CUR`.

### Difficulty

Easy (about 8 lines).
