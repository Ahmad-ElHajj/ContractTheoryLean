# Blueprint: `PortOptimalContractExists` (port of DRT §2, "an optimal contract exists, and it is a min-pay contract")

Lean file: `CurvedContracts/Results/PortOptimalContractExists.lean`. Source: DRT §2 and App. A.3;
PORTING #4 (G2). Stage B original: `optimalContract_exists` in
`LinearContractTheory/Results/OptimalContract.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_optimalContract_exists_a` | true | breakpoint argument: payoff is maximized at a least share `α_min(a)` | medium |
| `port_optimalContract_exists_b` | **false** | witness X2: `CUR = 5/3` is not attained | easy, given `PortExample2` |

## `port_optimalContract_exists_a`

### Statement

For every curvature `λ`, some curved contract `(α, λ)` with `α ≥ 0` implements an action `a`, pays
exactly the minimal payment `P_a(λ)` (`minCurvedPayment`), and attains `CURat λ`.

```lean
def port_optimalContract_exists_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    ∃ (a : A) (α : ℝ), 0 ≤ α ∧ Implements M (curvedWage M α lam) a ∧
      α * expTransfer M lam a = minCurvedPayment M lam a ∧
      payoff M (curvedWage M α lam) = CURat M lam
```

### Expected verdict: **true**

Sources:
- PORTING #4(a): "the payoff is usc in α, ≤ 0 for large α; the optimum sits at a breakpoint";
- main.tex Prop 13(e) (`prop_carry_e_pos`, second conjunct) is the attainment part.

All sources agree.

### Proof

Fix `λ`. Write `Φ_b := Φ_b(λ) ≥ 0` (`expTransfer_nonneg`), `K := {a | λ ∈ Λ_a}`, and
`ℓ_a := minCurvedShare M λ a` for `a ∈ K`.

1. **Least shares are attained.** For `a ∈ K`, `ℓ_a ≥ 0` and `a ∈ BR(cw ℓ_a λ)`
   (`DefinitionTests.isLeast_minCurvedShare`). Also `P_a(λ) = ℓ_a·Φ_a`
   (`DefinitionTests.minCurvedPayment_eq`).
2. **`K` is nonempty.** The zero-cost `z` is a best response to `cw 0 λ = 0`, since `−c_z = 0 ≥ −c_b`.
3. **Candidate.** Let `g(a) := payoff M (cw ℓ_a λ)` for `a ∈ K`. Choose `a' ∈ K` maximizing `g`
   (`Finset.exists_max_image` on `K.toFinset`), and put `α* := ℓ_{a'} ≥ 0`.
4. **`payoff(cw α λ) ≤ g(a')` for every `α ≥ 0`.**
   - Let `b` be implemented at `α` (A3 + LL: `exists_implements`). Then `b ∈ K`, witnessed by `α`,
     and `ℓ_b ≤ α`.
   - So `payoff(α) = R_b − αΦ_b ≤ R_b − ℓ_bΦ_b`.
   - `R_b − ℓ_bΦ_b = profit(cw ℓ_b λ, b) ≤ payoff(cw ℓ_b λ) = g(b) ≤ g(a')`. The middle step is
     Prelims `profit_le_payoff`: A3, LL, and `b ∈ BR(cw ℓ_b λ)`.
5. **Attainment.** `CURat λ = g(a') = payoff(cw α* λ)` (`IsGreatest.csSup_eq`, membership by `α*`).
6. **The implemented action pays its minimum.**
   - Let `a''` be implemented at `α*`. Then `a'' ∈ K`, `ℓ_{a''} ≤ α*`, and
     `payoff(α*) = R_{a''} − α*Φ_{a''}`.
   - If `Φ_{a''} = 0`: both `α*Φ_{a''}` and `P_{a''} = ℓ_{a''}·0` are `0`.
   - If `Φ_{a''} > 0` and `ℓ_{a''} < α*`, then
     `g(a'') ≥ R_{a''} − ℓ_{a''}Φ_{a''} > R_{a''} − α*Φ_{a''} = payoff(α*) = g(a') ≥ g(a'')`,
     a contradiction. So `ℓ_{a''} = α*`, and `α*Φ_{a''} = ℓ_{a''}Φ_{a''} = P_{a''}(λ)`.
7. Output `a := a''`, `α := α*`.

The `Φ_{a''} = 0` case covers the reward-0 actions behind the `prop_carry_e` counterexample (B_round1
S2). No strict monotonicity is needed.

### Lean route

About 70 lines in one `theorem`. Notes:
- Prelims `profit_le_payoff` needs `[Finite A]`, A3, LL and BR. LL is
  `DefinitionTests.limitedLiability_curvedWage M λ hα hM.1`.
- Use `payoff_eq` and `DefinitionTests.profit_curvedWage` to turn payoffs into `R − αΦ`.
- `K.toFinset`: `Set.toFinite`, or `Finset.univ.filter (fun a => lam ∈ curvatureSet M a)` with
  `Classical.decPred`.
- For the `CURat` equality, `(DefinitionTests.isLUB_CURat M λ).unique (IsGreatest.isLUB ⟨…, …⟩)`.

### Dependencies

- **Stage B Prelims:** `exists_implements`, `payoff_eq`, `profit_le_payoff`.
- **DefinitionTests:** `isLeast_minCurvedShare`, `minCurvedPayment_eq`, `expTransfer_nonneg`,
  `limitedLiability_curvedWage`, `profit_curvedWage`, `isLUB_CURat`.
- **Stage C claims:** none. `prop_carry_e_pos` (PropCarry.lean, second conjunct) is closely related.
  The two can share this argument: `prop_carry_e_pos`'s attainment is steps 1–5 with `a := a'`.

### Missing preliminaries

None beyond DefinitionTests.

### Difficulty

Medium (about 70 lines). The only subtlety is step 6: the action implemented at the optimal share
may differ from the maximizing `a'`.

## `port_optimalContract_exists_b`

### Statement

Over all curvatures: some curved contract `(α, λ)`, with `α ≥ 0`, implements `a` at the least payment
of all curved contracts making `a` a best response, and attains `CUR`.

```lean
def port_optimalContract_exists_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∃ (a : A) (α lam : ℝ), 0 ≤ α ∧ Implements M (curvedWage M α lam) a ∧
      M.payment (curvedWage M α lam) a =
        sInf {M.payment (curvedWage M β l) a |
          (β : ℝ) (l : ℝ) (_ : 0 ≤ β ∧ M.BestResponse (curvedWage M β l) a)} ∧
      payoff M (curvedWage M α lam) = CUR M
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment (witness X2: `CUR = 5/3` is not attained);
- PORTING #4(b) and §5.2 item 6;
- main.tex Prop 29, last clause (`prop_usc_not_attained`).

All sources agree.

### Refutation

Witness X2: `X2M` with `IsExample2 X2M` (`PortExample2.md`); `IsSetting X2M` (`isSetting_ex2`).

The claim gives `α ≥ 0`, `λ` with `payoff(cw α λ) = CUR X2M = 5/3` (`CUR_ex2`). But
`payoff_curvedWage_lt_ex2 hα λ` gives `< 5/3`. Contradiction.

```lean
theorem port_optimalContract_exists_b_verdict : ¬ port_optimalContract_exists_b := by
  intro h
  obtain ⟨a, α, lam, hα, -, -, hpay⟩ := h X2M (isSetting_ex2 isExample2_X2M)
  have := payoff_curvedWage_lt_ex2 isExample2_X2M hα lam
  rw [hpay, CUR_ex2 isExample2_X2M] at this
  exact lt_irrefl _ this
```

(Or use `port_example2_verdict X2M isExample2_X2M`, conjuncts 4 and 5, if the helpers are not
exported.)

### Dependencies

- `port_example2` (`PortExample2.lean`), or its exported lemmas `payoff_curvedWage_lt_ex2`,
  `CUR_ex2`, `isSetting_ex2`, and the concrete `X2M`.

### Difficulty

Easy (about 10 lines), given `PortExample2`.
