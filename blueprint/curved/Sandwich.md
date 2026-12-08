# Blueprint: main.tex eq. (1), the sandwich `LIN ≤ CUR ≤ MON ≤ OPT ≤ W`

Lean file: `CurvedContracts/Results/Sandwich.lean`, claim `sandwich`. Source: main.tex §1, eq. (1)
("Since linear ⊂ curved ⊂ monotone").

## `sandwich`

```lean
def sandwich : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsSetting M → Monotone M.reward →
      ALG M ≤ CUR M ∧ CUR M ≤ MON M ∧ MON M ≤ OPT M ∧ OPT M ≤ maxWelfare M
```

Statement. Take a setting with A1–A3 and nonnegative rewards, and order the outcomes so that
rewards increase. Then the best linear payoff is at most the best curved payoff, which is at most
the best monotone payoff, which is at most the best limited-liability payoff, which is at most
the optimal welfare `max_a (R_a − c_a)`.

**Expected verdict: true.** It is not flagged in the module docstring, PORTING or the audits.
A_round1 proved its first three links in DefinitionTests.

## Proof

1. `ALG ≤ CUR`. Linear contracts are the curved contracts with `λ = 0`, so `CURat M 0 = ALG M`
   (`curvedWage_zero`) and `CURat M 0 ≤ CUR M`. DefinitionTests `ALG_le_CUR M` ✓; it needs no
   hypothesis.
2. `CUR ≤ MON`. Every curved contract with `α ≥ 0` has limited liability (rewards `≥ 0`, so
   `φ_λ(x_j) ≥ 0`). It is monotone in the outcome order, because `φ_λ` is increasing and
   `M.reward` is monotone. So each curved payoff is `≤ MON` (`payoff_le_MON`), and so is their
   supremum (`isLUB_CUR`). DefinitionTests `CUR_le_MON M hM.1 hmono` ✓.
3. `MON ≤ OPT`. Prelims `MON_le_OPT M` ✓.
4. `OPT ≤ W`. Use `OPT_le_of_welfare_le hM.2.2.2 (v := maxWelfare M)` (Prelims; needs A3,
   `HasZeroCostAction`, which is `hM.2.2.2`). Each welfare is `≤ ⨆ a, welfare M a` by
   `le_ciSup (Finite.bddAbove_range _) a`.

Lean sketch:
```lean
theorem sandwich_verdict : sandwich := by
  intro A O _ _ _ M hM hmono
  exact ⟨ALG_le_CUR M, CUR_le_MON M hM.1 hmono, MON_le_OPT M,
    OPT_le_of_welfare_le hM.2.2.2 fun a => le_ciSup (Finite.bddAbove_range _) a⟩
```
Check the projection for A3: `IsSetting M = (∀ j, 0 ≤ reward j) ∧ StandardAssumptions …`, and
`StandardAssumptions = A1 ∧ A2 ∧ A3`. So A3 is `hM.2.2.2`.

## Dependencies

- Stage C claims: none.
- Stage B Prelims: `MON_le_OPT`, `OPT_le_of_welfare_le`, `payoff_le_MON`, `isLUB_MON`.
- DefinitionTests (to move to `CurvedContracts/Prelims`, see PropPhi.md §C): `ALG_le_CUR`,
  `CUR_le_MON`, `isLUB_CUR`, `CURat_zero`, `CURat_le_CUR`, `limitedLiability_curvedWage`,
  `monotone_curvedWage`, `curvedWage_zero`.
- atlas: none.

## Missing preliminaries

Only the moves from DefinitionTests above (`CURat_zero`, `isLUB_CUR`, `isLUB_CURat`,
`payoff_le_CUR`, `CURat_le_CUR`, `ALG_le_CUR`, `CUR_le_OPT`, `CUR_le_MON`, `CUR_eq_iSup_CURat`).
Many Stage C files (§§4–8 and the ports) will want these. Do not import DefinitionTests, which
imports `Results.PortLemma2`.

## Difficulty

Trivial to easy (about 5 lines). No risks. `[LinearOrder O]` is only needed by `MON`.
