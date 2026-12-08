# Blueprint: DRT Example 2 (linear contracts can be suboptimal)

Lean target: `example2` in `LinearContractTheory/Results/Example2.lean`.
Paper: DRT §1, Example 2.

## Statement

```lean
theorem example2 (M : Model (Fin 2) (Fin 2)) (hM : IsExample2 M) :
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ ALG M = 1 ∧
      Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧
      Implements M (linearWage M (2/3)) 1 ∧ payoff M (linearWage M (2/3)) = 1
```

## Paper proof (DRT)

The paper only asserts the values. The verification is short:
- **Point masses.** The laws are point masses, so `payment t a = t a`, `R = (1, 3)` and
  `welfare = (1, 5/3)`.
- **`t = (0, 4/3)`.**
  - Agent utilities are `(0, 0)`.
  - The tie goes to `a₂`, whose profit `5/3` beats `1`.
  - `OPT ≤ max welfare = 5/3`.
- **Linear contracts.** Under share `α`, the agent gets `(α, 3α − 4/3)` and the principal gets
  `(1 − α, 3(1 − α))`.
  - Implementing `a₁` earns `1 − α ≤ 1`.
  - Implementing `a₂` requires `3α − 4/3 ≥ α`, i.e. `α ≥ 2/3`, and then earns `3(1 − α) ≤ 1`.
  - `α = 0` and `α = 2/3` attain `1`. At `α = 2/3` there is a tie, broken in favour of `a₂`.

## Proposed Lean route

**Checked.** The proof below elaborates with no `sorry`, and its axioms are `propext`,
`Classical.choice`, `Quot.sound`. The scratch file is
`/tmp/claude-1000/s/632937414102/scratchpad/bp/Ex2Test.lean`. It makes a good first proof
target.

1. **`pay`.** `M.payment t i = t i` by `simp only [Model.payment, h0, h1, expectedUtility_single]`
   (atlas).
2. **`impl`.** A local criterion for `Implements` on any `t, a`:
   - best response;
   - the profit comparison among tied actions only;
   - IR.
3. **`Implements` and payoff values.** Prove each by `fin_cases` and `simp`/`norm_num`, using
   `agentUtility_linearWage` and `profit_linearWage` for the linear contracts.
4. **`OPT = 5/3`.**
   - `isLUB_OPT.unique (IsGreatest.isLUB ⟨⟨t, LL, payoff⟩, _⟩)`.
   - The upper bound: `exists_implements`, then `payoff_eq`, then `profit_le_welfare`, then a
     case split on the action.
5. **`ALG = 1`.**
   - `isLUB_ALG.unique` with greatest element `α = 0`.
   - The upper bound: for the implemented `a`, take the best-response inequality against
     action `0`, rewrite with `agentUtility_linearWage`, then `fin_cases a <;> simp_all <;> nlinarith`.

```lean
theorem example2 (M : Model (Fin 2) (Fin 2)) (hM : IsExample2 M) :
    Implements M ![0, 4/3] 1 ∧ payoff M ![0, 4/3] = 5/3 ∧ OPT M = 5/3 ∧ ALG M = 1 ∧
      Implements M (linearWage M 0) 0 ∧ payoff M (linearWage M 0) = 1 ∧
      Implements M (linearWage M (2/3)) 1 ∧ payoff M (linearWage M (2/3)) = 1 := by
  obtain ⟨hx, h0, h1, hc⟩ := hM
  have pay : ∀ t : Fin 2 → ℝ, M.payment t 0 = t 0 ∧ M.payment t 1 = t 1 := fun t => by
    simp only [Model.payment, h0, h1, expectedUtility_single]; exact ⟨trivial, trivial⟩
  have hR0 : expReward M 0 = 1 := by simp [expReward, (pay _).1, hx]
  have hR1 : expReward M 1 = 3 := by simp [expReward, (pay _).2, hx]
  have hc0 : M.cost 0 = 0 := by simp [hc]
  have hc1 : M.cost 1 = 4/3 := by simp [hc]
  have hz : HasZeroCostAction M.cost := ⟨0, hc0⟩
  have hr : ∀ j, 0 ≤ M.reward j := by intro j; fin_cases j <;> simp [hx] <;> norm_num
  -- generic: on Fin 2, BR/Selected reduce to two comparisons
  have U : ∀ t a, M.agentUtility t a = M.payment t a - M.cost a := fun _ _ => rfl
  have P : ∀ t a, M.profit t a = expReward M a - M.payment t a := fun _ _ => rfl
  have impl : ∀ t a, (∀ j, M.agentUtility t j ≤ M.agentUtility t a) →
      (∀ j, M.agentUtility t j = M.agentUtility t a → M.profit t j ≤ M.profit t a) →
      0 ≤ M.agentUtility t a → Implements M t a :=
    fun t a hbr hsel hir => ⟨⟨hbr, fun j hj => hsel j (le_antisymm (hbr j) (hj a))⟩, hir⟩
  -- (1),(2)
  have hT : Implements M ![0, 4/3] 1 := by
    apply impl <;> [intro j; intro j _; skip] <;> (try fin_cases j) <;>
      simp [U, P, (pay _).1, (pay _).2, hc0, hc1, hR0, hR1] <;> norm_num
  have hTp : payoff M ![0, 4/3] = 5/3 := by
    rw [payoff_eq hT, P, hR1, (pay _).2]; norm_num
  -- (5),(6)
  have hL0 : Implements M (linearWage M 0) 0 := by
    refine impl _ _ (fun j => ?_) (fun j hj => ?_) ?_ <;> (try fin_cases j) <;>
      simp only [agentUtility_linearWage, profit_linearWage] at * <;>
      simp [hR0, hR1, hc0, hc1] at * <;> norm_num at *
  have hL0p : payoff M (linearWage M 0) = 1 := by
    rw [payoff_eq hL0, profit_linearWage, hR0]; norm_num
  have hL1 : Implements M (linearWage M (2/3)) 1 := by
    refine impl _ _ (fun j => ?_) (fun j hj => ?_) ?_ <;> (try fin_cases j) <;>
      simp only [agentUtility_linearWage, profit_linearWage] at * <;>
      simp [hR0, hR1, hc0, hc1] at * <;> norm_num at *
  have hL1p : payoff M (linearWage M (2/3)) = 1 := by
    rw [payoff_eq hL1, profit_linearWage, hR1]; norm_num
  -- (3) OPT
  have hOPT : OPT M = 5/3 := by
    refine (isLUB_OPT (M := M)).unique (IsGreatest.isLUB ⟨⟨_, ?_, hTp⟩, ?_⟩)
    · intro o; fin_cases o <;> simp <;> norm_num
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha⟩ := exists_implements hz ht
    rw [payoff_eq ha]
    have := profit_le_welfare ha
    fin_cases a <;> simp_all [welfare] <;> linarith
  -- (4) ALG
  have hALG : ALG M = 1 := by
    refine (isLUB_ALG (M := M)).unique (IsGreatest.isLUB ⟨⟨0, le_rfl, hL0p⟩, ?_⟩)
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨a, ha⟩ := exists_implements hz (limitedLiability_linearWage M hα hr)
    rw [payoff_eq ha, profit_linearWage]
    have hbr := ha.1.1 0
    rw [agentUtility_linearWage, agentUtility_linearWage] at hbr
    fin_cases a <;> simp_all <;> nlinarith
  exact ⟨hT, hTp, hOPT, hALG, hL0, hL0p, hL1, hL1p⟩

```

## Depends on

- Results: none.
- Definition.lean:
  - `IsExample2`, `Implements`, `payoff`, `OPT`, `ALG`, `welfare`, `expReward`;
  - `payoff_eq`, `exists_implements`, `profit_le_welfare`;
  - `profit_linearWage`, `agentUtility_linearWage`;
  - `isLUB_OPT`, `isLUB_ALG`.
- atlas: `expectedUtility_single`, `limitedLiability_linearWage`.
- Mathlib: `IsLUB.unique`, `IsGreatest.isLUB`, `fin_cases`, `nlinarith`.

## Missing preliminaries

None needed. `payment_eq_of_law_eq_single` (see `Theorem3.md`) would replace the local `pay`.

## Notes and risks

- **Easy. Done in scratch.**
- `IsExample2` does not include `IsSetting`, and the proof does not need it: A3 (`c₀ = 0`) and
  nonnegative rewards are derived directly.
- The statement is correct as written.
