# Blueprint: `PortTheorem6` (port of DRT Theorem 6)

Lean file: `CurvedContracts/Results/PortTheorem6.lean`. Source: DRT Thm 6; PORTING #35 (G3). It
strengthens the lower half of main.tex Thm 31(b) (`thm_gaps_b`, `ThmGaps.lean`).
Stage B original: `theorem6` in `LinearContractTheory/Results/Theorem6.lean`.

## `port_theorem6`

### Statement

For every `n > 0` and `ε > 0`, some MLRP setting with `n` actions and 4 outcomes has `0 < CUR` and
`(n − 1 − ε)·CUR ≤ OPT`.

```lean
def port_theorem6 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 4), IsMLRPSetting M ∧ 0 < CUR M ∧ (n - 1 - ε) * CUR M ≤ OPT M
```

### Expected verdict: **true**

Sources:
- PORTING #35: likely true, from Stage B's instance with `CUR ≤ MON`;
- C_round3 and D_round3: together with `mlrp_gap_upper`, the worst case of `OPT/CUR` over MLRP
  settings is exactly `n − 1`;
- E_round3 §3: "Stage B's `theorem6` gives an `IsMLRPSetting` with `(n − 1 − ε)·MON ≤ OPT`, and
  `CUR ≤ MON`".

All sources agree.

### Proof

Let `n > 0` and `ε > 0`. Stage B `theorem6 n hn ε hε` gives `M` with:
- `IsMLRPSetting M`;
- `0 < MON M`;
- `(n − 1 − ε)·MON M ≤ OPT M`.

1. **`CUR ≤ MON`.** Use `DefinitionTests.CUR_le_MON hr hm`. Here `hr` is `hM.1.1.1`, and `hm` is
   `hM.2.1.monotone`, since `StrictMono M.reward` implies `Monotone`.
2. **`0 < CUR`.**
   - `OPT ≥ MON > 0` (`MON_le_OPT`).
   - Stage B `theorem2` (with `IsSetting M = hM.1.1`) gives `OPT ≤ N·ALG`. Hence `ALG > 0`: if
     `ALG ≤ 0`, then `N·ALG ≤ 0` since `N ≥ 0`.
   - So `0 < ALG ≤ CUR` (`ALG_le_CUR`).

   Alternative: the instance's zero-cost action has `R_z ≥ 1`, but that needs the opaque instance's
   internals. The `theorem2` route works with the `∃` as stated.
3. **The ratio.**
   - If `n − 1 − ε ≤ 0`: then `(n − 1 − ε)·CUR ≤ 0 ≤ OPT` (`OPT_nonneg hr`).
   - Otherwise: `(n − 1 − ε)·CUR ≤ (n − 1 − ε)·MON ≤ OPT` (`mul_le_mul_of_nonneg_left`).

### Lean route

```lean
theorem port_theorem6_verdict : port_theorem6 := by
  intro n hn ε hε
  obtain ⟨M, hM, hMON, hle⟩ := theorem6 n hn ε hε
  have hr := hM.1.1.1
  have hCM := DefinitionTests.CUR_le_MON M hr hM.2.1.monotone
  have hOPT : 0 < OPT M := hMON.trans_le (MON_le_OPT M)
  have hALG : 0 < ALG M := by
    have h2 := (theorem2 M hM.1.1).1
    by_contra h; push Not at h
    nlinarith [Nat.cast_nonneg (α := ℝ) (N M)]
  refine ⟨M, hM, hALG.trans_le (DefinitionTests.ALG_le_CUR M), ?_⟩
  rcases le_or_gt (↑n - 1 - ε) 0 with h | h
  · nlinarith [OPT_nonneg hr (M := M), DefinitionTests.CUR_le_OPT M hr]
  · exact (mul_le_mul_of_nonneg_left hCM h.le).trans hle
```

(Lemma names as in Stage B Prelims and DefinitionTests; adjust implicit arguments as needed.)

### Dependencies

- Stage B: `theorem6`, `theorem2`, `MON_le_OPT`, `OPT_nonneg`.
- DefinitionTests: `CUR_le_MON`, `ALG_le_CUR`, `CUR_le_OPT`.
- Stage C claims: none.
- Used by:
  - `thm_gaps_b` (ThmGaps.lean), whose lower half follows from this port via `IsMLRPSetting →
    IsSetting`;
  - the tightness remark of `mlrp_gap_upper`.

### Missing preliminaries

None.

### Difficulty

Easy (about 20 lines).
