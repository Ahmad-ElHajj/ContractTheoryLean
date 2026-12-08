# Blueprint: `CurvedContracts/Results/RemCurvedVsGeneral.lean` (main.tex Remark 23)

Writer: bpB. Labels refer to `Sec4Reduction.md` §2.

| claim | verdict | difficulty |
|---|---|---|
| `rem_curved_vs_general` | **FALSE** (existing Lean refutation) | easy |
| `rem_curved_vs_general_ne` | TRUE | easy–medium |

**Instance.**

```lean
def IsThreeActionDetInstance (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ) : Prop :=
  M.reward = ![0, 1, 2] ∧ (∀ i, M.law i = StdSimplex.single i) ∧ M.cost = ![0, cA, cH]
```

`M.payment t a = t a` (`payment_eq_of_law_eq_single`, Prelims). Hence
`Φ = (0, φ_λ(1), φ_λ(2))` and `φ_λ(2) − φ_λ(1) = e^λ φ_λ(1)` (`P1` ✓, with `y = s = 1`).
`φ_λ(1) > 0`. There is no `IsSetting` (the remark ranges over `c_H ≤ c_A`), but `c ≥ 0` comes
from `cost_nonneg`.

---

## `rem_curved_vs_general`: FALSE

```lean
def rem_curved_vs_general : Prop :=
  ∀ (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ), IsThreeActionDetInstance M cA cH → 0 < cA →
    (cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1))) ∧
    (CurvedImplementable M 1 ↔ cA < cH) ∧
    (MonotonelyImplementable M 1 ↔ cA < cH) ∧
    (0 ∈ curvatureSet M 1 → 2 * cA ≤ cH)
```

**Expected verdict: FALSE** (third conjunct, at `c_A = c_H`). Sources agree:
- the `-- SUSPECT` comment and the module docstring;
- auditors B, D and E round 1 (F5/F6);
- D_round1 l.78.

**Refutation (exists, sorry-free):** `AuditB.not_rem_curved_vs_general`
(`blueprint/curved/audit/lean/B_Refute1.lean`); also `D_Refute.lean`, `E_Scratch2.lean`.
- **Witness:** `detModel` with law `i = δ_i`, rewards `![0,1,2]`, costs `![0,1,1]`; `c_A = c_H = 1`.
- **Hypotheses.** `IsThreeActionDetInstance detModel 1 1` (`⟨rfl, fun _ => rfl, rfl⟩`) and `0 < 1`.
- **Failure.** `MonotonelyImplementable M 1` holds with `t = ![0, 1, 1]`:
  - LL ✓;
  - `Monotone` on `Fin 3` ✓;
  - agent utilities `(0, 1−1, 1−1) = (0, 0, 0)`, so `1` is a BR.

  But `c_A < c_H` is `1 < 1`, which is false. So the `↔` fails.

Port: change the import to `CurvedContracts.Results.RemCurvedVsGeneral` + `LinearContractTheory.Prelims`.

---

## `rem_curved_vs_general_ne` (companion: `c_A ≠ c_H`)

```lean
def rem_curved_vs_general_ne : Prop :=
  ∀ (M : Model (Fin 3) (Fin 3)) (cA cH : ℝ), IsThreeActionDetInstance M cA cH → 0 < cA →
    cA ≠ cH →
    (cA < cH → curvatureSet M 1 = Set.Iic (Real.log (cH / cA - 1))) ∧
    (CurvedImplementable M 1 ↔ cA < cH) ∧
    (MonotonelyImplementable M 1 ↔ cA < cH) ∧
    (0 ∈ curvatureSet M 1 → 2 * cA ≤ cH)
```

**Expected verdict: TRUE.** Sources: the companion table; D_round2 l.101 ("`c_A = c_H` was the only
failing case"); B_round2 l.107; A_round2 l.89 (the `log` argument is positive).

**Proof.** Write `φ₁ := φ_λ(1) > 0`. By `R7`, `1` is a BR at `α` iff both:
- `αφ₁ − c_A ≥ 0` (against `0`);
- `αφ₁ − c_A ≥ αφ_λ(2) − c_H`, i.e. `α e^λ φ₁ ≤ c_H − c_A` (against `2`).

1. **`c_A < c_H` ⟹ `Λ = Iic (log(c_H/c_A − 1))`.**
   - Some `α ≥ 0` works iff `c_A/φ₁ ≤ (c_H − c_A)/(e^λ φ₁)`. Take `α = c_A/φ₁`, the least
     possible.
   - That is iff `e^λ ≤ (c_H − c_A)/c_A = c_H/c_A − 1`, iff `λ ≤ log(c_H/c_A − 1)`
     (`Real.le_log_iff_exp_le`, argument `> 0`).
   - The same condition is `R18` with `k = 0`, `l = 2`, and `thm_det_equal_spacing`'s formula
     (`d = 1`). But this instance need not satisfy `IsSetting`: A2 can fail, e.g.
     `c = (0, 1, 2)` gives welfare ties. So prove it directly, or via `R18`, which needs only
     strictly increasing `Φ` and costs.
2. **`CurvedImplementable ↔ c_A < c_H`.**
   - (←) `Iic` is nonempty.
   - (→) By contradiction, assume `c_H < c_A` (`c_A ≠ c_H`). Then for every `α ≥ 0`, `λ`:
     `αφ_λ(2) − c_H > αφ₁ − c_A`, since `φ_λ(2) > φ₁` and `c_H < c_A`. So `1` is never a BR.
3. **`MonotonelyImplementable ↔ c_A < c_H`.**
   - (←) `t = ![0, c_A, c_A]`: LL, monotone (`0 ≤ c_A`). Utilities `(0, 0, c_A − c_H)`, so `1`
     is a BR.
   - (→) Assume `c_H < c_A`. Any monotone `t` has `t 2 ≥ t 1`, so
     `t 2 − c_H > t 1 − c_A`. Not a BR.
4. **`0 ∈ Λ_1` ⟹ `2c_A ≤ c_H`.** At `λ = 0`, `Φ = (0, 1, 2)` (`curvedTransform_zero_left`). The
   BR constraints give `α ≥ c_A` and `α ≤ c_H − c_A`.

**Lean tips.**
- `MonotonelyImplementable` is DRT's (`[Preorder O]` on `Fin 3`), with `M.BestResponse`.
- Monotonicity of `![0, c, c]`: `fin_cases` on pairs (`Fin.le_def`), as in `not_rem_curved_vs_general`.
- `φ_λ(2) = φ₁ + e^λ φ₁` from `P1` (`curvedTransform_add lam 1 1`).

**Dependencies:** `R7`, `P1` ✓; optionally `R18`; Prelims `payment_eq_of_law_eq_single`;
DefinitionTests `curvedTransform_pos`, `curvedTransform_zero_left`.

**Difficulty:** easy–medium.
