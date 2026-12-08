# Blueprint: `PortProposition3` (port of DRT Proposition 3)

Lean file: `CurvedContracts/Results/PortProposition3.lean`. Source: DRT Prop 3; PORTING #37 (G2).
Stage B original: `proposition3` in `LinearContractTheory/Results/Proposition3.lean`.

## `port_proposition3`

### Statement

With rewards monotone in the outcome order, an action is curved-implementable (`Λ_a ≠ ∅`) iff no
convex combination of the other actions has a first-order dominating distribution at a strictly
lower cost.

```lean
def port_proposition3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O), Monotone M.reward →
    ∀ a : A, (CurvedImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a)
```

### Expected verdict: **false** (the `⟸` direction)

Sources:
- the `-- EXPECTED FALSE` comment (witness P3: the monotone contract `(0, 0, 5/7, 5/7)` makes
  action 1 a best response, but `Λ_1 = ∅`);
- PORTING #37 (P3, random search finds such cases often);
- the `⟹` direction is main.tex Cor 22, first sentence.

All sources agree. My numerical re-check: no `λ ∈ [−40, 40]` (80,001 grid points) makes action 1 a
best response for any `α ≥ 0`.

**Mechanism.** Curved increments over equally spaced rewards are geometric (`r = e^λ`). P3 needs a
flat–jump–flat increment pattern.

### Witness P3 (exact)

- Outcomes `x = (0, 1, 2, 3)` (`Fin 4`, `Monotone`).
- Action 0: `δ_{x=1}`, cost `0`.
- Action 1: `(3/10)δ₀ + (7/10)δ₂`, cost `1/2`.
- Action 2: `(3/10, 1/10, 3/10, 3/10)`, cost `11/20`.

(`IsSetting` also holds, with `R = (1, 7/5, 8/5)` and `W = (1, 9/10, 21/20)`, but the claim does not
need it.)

**Step 1: `¬ HasCheaperDominatingRivalMixture P3 1`.** By Stage B `proposition3`
(`MonotonelyImplementable ↔ ¬ HasCheaper…`), it suffices that `t := ![0, 0, 5/7, 5/7]` is LL,
monotone, and makes 1 a best response.
- Payments: `(0, (7/10)(5/7) = 1/2, (3/10 + 3/10)(5/7) = 3/7)`.
- Utilities: `(0, 0, 3/7 − 11/20 = −17/140)`.
- So 1 is a best response (tied with 0).

**Step 2: `¬ CurvedImplementable P3 1`, i.e. `Λ_1 = ∅`.** Fix `λ`, `α ≥ 0`, and write `φ := φ_λ`,
`r := e^λ > 0`. By `curvedTransform_add` ✓, `φ(2) = φ(1)(1 + r)` and `φ(3) = φ(1)(1 + r + r²)`,
for every `λ` (at `λ = 0`, `r = 1`). Put `s := αφ(1) ≥ 0`. Then:
- `Φ_0 = φ(1)`, `Φ_1 = (7/10)φ(2)`, `Φ_2 = (1/10)φ(1) + (3/10)φ(2) + (3/10)φ(3)`.
- BR against 0: `α(Φ_1 − Φ_0) ≥ 1/2`, i.e. `s(0.7r − 0.3) ≥ 1/2`.
- BR against 2: `α(Φ_2 − Φ_1) ≤ 1/20`, i.e. `s(0.3r² − 0.1r) ≤ 1/20`.

From these, `s > 0` and `0.7r − 0.3 > 0`. Multiply the first by `(0.3r² − 0.1r) > 0` and the second
by `(0.7r − 0.3)`. This gives `0.5(0.3r² − 0.1r) ≤ 0.05(0.7r − 0.3)`, i.e.
`0.15r² − 0.085r + 0.015 ≤ 0`. Its discriminant is `0.007225 − 0.009 < 0`, so this is impossible.

**Contradiction.** The claim at `a = 1` gives `CurvedImplementable P3 1` from Step 1, which
contradicts Step 2.

### Lean route

1. **Model.** `P3 : Model (Fin 3) (Fin 4)`. Build the laws with `simplexOfFun` (Prelims) from
   `![0,1,0,0]`, `![3/10,0,7/10,0]`, `![3/10,1/10,3/10,3/10]`. Then `payment_P3` for each action.
2. **Step 1.** `(proposition3 P3 1).1 ⟨t, LL, monotone, BR⟩`. Monotone `t` on `Fin 4`: `fin_cases`
   on pairs, or `Fin.monotone_iff_le_succ`.
3. **Step 2.**
   - `intro ⟨lam, α, hα, hbr⟩`.
   - Rewrite `φ(2)` and `φ(3)` with `curvedTransform_add` (`2 = 1 + 1`, `3 = 1 + 2`).
   - Set `r := Real.exp lam` (`r > 0`) and `s := α * φ 1`.
   - Get two inequalities from `hbr 0` and `hbr 2` (unfold `agentUtility_curvedWage`).
   - Close with
     `nlinarith [mul_pos …, sq_nonneg (r - 17/60), …]`. A certificate:
     `0.15r² − 0.085r + 0.015 = 0.15(r − 17/60)² + (0.015 − 0.085²/0.6) > 0`.
4. **Refutation.**
   `intro h; exact step2 ((h P3 hmono 1).2 step1)`.

### Dependencies

- Stage B: `proposition3`; Prelims `simplexOfFun`, `expectedUtility_simplexOfFun`.
- DefinitionTests (or local copies): `agentUtility_curvedWage`, `curvedTransform_pos`.
- Shared lemma ✓: `curvedTransform_add` (`MlrpGap.md` appendix).
- Stage C claims: none. The `⟹` direction is main.tex Cor 22 (`cor_never`, CorNever.lean), which is
  not needed.

### Missing preliminaries

`curvedTransform_add` ✓.

### Difficulty

Medium (about 100 lines). The model and payments are routine. The only real step is the
`nlinarith` certificate, which is a quadratic with negative discriminant.
