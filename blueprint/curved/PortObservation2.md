# Blueprint: `PortObservation2` (port of DRT Observation 2)

Lean file: `CurvedContracts/Results/PortObservation2.lean`. Source: DRT Obs 2; PORTING #8 (G1).
Stage B original: `observation2` in `LinearContractTheory/Results/Observation2.lean`.

## `port_observation2`

### Statement

Under A1–A3, every curved contract with `α ≥ 0` implements at most one action.

```lean
def port_observation2 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, 0 ≤ α → ∀ a b : A,
      Implements M (curvedWage M α lam) a → Implements M (curvedWage M α lam) b → a = b
```

### Expected verdict: **false**

Sources:
- `-- EXPECTED FALSE` comment: W′ at `λ = ln 2`, `α = 2 ln 2/13`.
- PORTING #8: likely false, witness W′.
- Auditor C, round 1: **F**, W′ exact, **machine-checked**.

All sources agree.

**Mechanism.** At an agent tie, equal profits and equal utilities give only `W_a = W_b`.
DRT's step `(1 − α)R_a = (1 − α)R_b ⇒ R_a = R_b` has no analogue, because the principal's
profit is `R − αΦ`, not `(1 − α)R`.

### Witness W′ (exact)

Let `L = ln 2`, so that `e^{Lx} = 2^x` and `α φ_L(x) = (α/L)(2^x − 1)`.

- Outcomes `x = (0, 1, 3, 4)` (`Fin 4`).
- Actions (`Fin 3`), with laws and costs:

  | Action | Law | Cost |
  |---|---|---|
  | 0 | `δ_{x=1}` | `0` |
  | 1 | `½δ_{x=0} + ½δ_{x=4}` | `1` |
  | 2 | `δ_{x=3}` | `3/2` |

- `R = (1, 2, 3)`, `W = (1, 1, 3/2)`.
- `ψ̄ := LΦ = E[2^x − 1] = (1, 15/2, 7)`.

**Hypotheses of the claim:**
- `IsSetting`:
  - rewards `≥ 0`;
  - A1: `R` is injective and increasing, and `c` is increasing;
  - A2: the welfare maximizer, action 2, is unique;
  - A3: `c₀ = 0`.
- `λ = L`.
- `α = 2L/13 ≥ 0`.

**Computation at `α = 2L/13`:**
- The payments are `(2/13)(2^x − 1)` per outcome, that is `(0, 2/13, 14/13, 30/13)`.
- Expected payments are `(2/13, 15/13, 14/13)`.
- Agent utilities are `(2/13, 2/13, −11/26)`, so actions 0 and 1 are the best responses.
- Profits are `R − payment = (11/13, 11/13, ·)`, a tie. So both are `Selected`.
- IR holds: the utility is `2/13 ≥ 0`.

Hence `Implements … 0` and `Implements … 1`, with `0 ≠ 1`.

### Lean route

The proof already exists:
`blueprint/curved/audit/lean/C_C_RefuteWp.lean`, `AuditC.port_observation2_false : ¬ port_observation2`.
It is sorry-free, and its axioms are `propext, Classical.choice, Quot.sound`.

Port it as follows:
1. Replace `import CurvedContracts.Showcase` with the file's existing `public import CurvedContracts.Definition`. Same names; add `public import LinearContractTheory.Prelims` if needed. The script uses `mix`, `StdSimplex.single`, `expectedUtility_single` and `expectedUtility_mix` (atlas), and `Model.profit_add_agentUtility`.
2. Change the verdict type to `¬ port_observation2` and paste the proof. Helper defs and lemmas go in a `namespace PortObservation2` (or a shared witness module; see below).
3. The proof's `exp_log_two_mul''` (`Real.exp (Real.log 2 * n) = 2 ^ n`) duplicates DefinitionTests' `curvedTransform_log_natCast`; either works.

### Shared witness module (recommended)

W′ is also the cheapest witness for `port_corollary1` (`PortCorollary1.md`) and for `port_lemma2`
(`PortLemma2.md`). W differs from W′ only in its costs `(0, 3/2, 9/5)`, and it refutes
`port_lemma1_a` and `port_corollary2_a`. So I propose a shared module,
`CurvedContracts/Witnesses/WModel.lean` (it imports only `CurvedContracts.Definition` and the
Stage B prelims):

```lean
/-- Witness family W(c₁, c₂): x = (0,1,3,4); δ₁ (cost 0), ½δ₀+½δ₄ (cost c₁), δ₃ (cost c₂). -/
noncomputable def wModel (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) : Model (Fin 3) (Fin 4) where
  law i := if i = 1 then mix (1/2) (by norm_num) (by norm_num) (StdSimplex.single 0)
      (StdSimplex.single 3) else StdSimplex.single (![1, 0, 2] i)
  cost := ![0, c₁, c₂]
  cost_nonneg := by intro a; fin_cases a <;> simp [h₁, h₂]
  reward := ![0, 1, 3, 4]
-- payment lemma (any wage), expReward = (1, 2, 3),
-- expTransfer (log 2) = (1, 15/2, 7) / log 2,
-- IsSetting for (c₁, c₂) ∈ {(1, 3/2), (3/2, 9/5)}
```

`WpM` of `C_C_RefuteWp.lean` is `wModel 1 (3/2) …`. The module must **not** import
`DefinitionTests`, so that `PortLemma2` can use it.

### Dependencies

- Stage C claims: none.
- Existing Lean: `audit/lean/C_C_RefuteWp.lean`.
- atlas: `mix`, `expectedUtility_mix`, `expectedUtility_single`, `Model.profit_add_agentUtility`.
- Mathlib: `Real.log_pos`, `Real.exp_log`, `Real.log_pow`.

### Missing preliminaries

None beyond the optional shared `wModel` module.

### Difficulty

Easy: the proof exists. Port it, about 120 lines. Risk: the `fin_cases`/`simp` steps may need
small edits after the Showcase→Definition switch. The names are identical.
