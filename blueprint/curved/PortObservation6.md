# Blueprint: `PortObservation6` (port of DRT Observation 6)

Lean file: `CurvedContracts/Results/PortObservation6.lean`. Source: DRT Obs 6; PORTING #24 (G1).
Stage B original: `observation6` in `LinearContractTheory/Results/Observation6.lean`.

## `port_observation6`

### Statement

At a fixed curvature `λ`: if `Φ_{a'}(λ) < Φ_a(λ)` and `W_{a'} ≤ W_a`, then
`W_a − W_{a'} ≤ R_a − α_{a',a}(λ)·Φ_a(λ)`. DRT's `(1 − α)R_a` becomes revenue `R_a` minus payment
`α Φ_a(λ)`.

```lean
def port_observation6 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (a a' : A), expTransfer M lam a' < expTransfer M lam a →
      welfare M a' ≤ welfare M a →
        welfare M a - welfare M a' ≤
          expReward M a - indiffShareCurved M lam a' a * expTransfer M lam a
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment (witness P at `λ = ln 2`: `1/10` versus `−71/65`);
- PORTING #24 and §4;
- auditor C, round 1: machine-checked.

All sources agree.

**Mechanism** (PORTING #24). The port is equivalent to `α_{a',a}(λ)·Φ_{a'}(λ) ≤ R_{a'}`: the
principal's profit at `a'` at the indifference share is `≥ 0`. This fails when `a'` has a larger
`Φ/R` ratio than `a`.

### Witness P (exact)

Let `L = ln 2`.
- Outcomes `x = (0, 3, 4)` (`Fin 3`).
- Action 0: `¾δ₀ + ¼δ₄`, cost `0`. Action 1: `δ₃`, cost `19/10`.
- `R = (1, 3)`, `W = (1, 11/10)`.
- `Φ(L) = (15/4, 7)/L`.

Instantiate the claim with `a := 1`, `a' := 0`:
- `Φ_0 = 15/(4L) < 7/L = Φ_1` ✓;
- `W_0 = 1 ≤ 11/10 = W_1` ✓.

At the indifference share `α_{0,1}(L) = (19/10)/((7 − 15/4)/L) = 38L/65`:
- LHS `= 11/10 − 1 = 1/10`;
- RHS `= 3 − (38L/65)(7/L) = 3 − 266/65 = −71/65 < 1/10`.

`IsSetting`:
- rewards `≥ 0`;
- A1: `R = (1, 3)` is injective, and `c₀ = 0 < 19/10 = c₁`;
- A2: action 1 is the unique welfare maximizer;
- A3: `c₀ = 0`.

### Lean route

The proof already exists: `blueprint/curved/audit/lean/C_C_RefuteP.lean`,
`AuditC.port_observation6_false : ¬ port_observation6`. It is sorry-free and kernel-checked against
`CurvedContracts.Showcase`, whose names now live in `CurvedContracts.Definition`.

1. Use the file's `public import CurvedContracts.Definition`.
   - The script uses `mix`, `expectedUtility_mix` and `expectedUtility_single` (atlas), which
     `Definition` re-exports.
   - Its `exp_log_two_mul'` duplicates `DefinitionTests.curvedTransform_log_natCast`; either works.
2. Change the verdict type to `¬ port_observation6` and paste the proof. Put `PM`, `pay_P`, `expR_P`
   and `PM_setting` in a namespace `PortObservation6`, or in a shared witness module (below).

**Shared witness.** The same model `PM` refutes `port_lemma4` (`PortLemma4.md`). Put it in a module
both files import, e.g. `CurvedContracts/Witnesses/PModel.lean`, with `PM`, `pay_P`, `expR_P`,
`PM_setting` and `expTransfer_PM_log2 : expTransfer PM (log 2) = ![15/4, 7] / log 2`. Do not import
`DefinitionTests` in that module.

### Dependencies

- Stage C claims: none.
- Existing Lean: `audit/lean/C_C_RefuteP.lean`.
- Stage B: `IsSetting`, `welfare`.

### Missing preliminaries

None, apart from the optional shared witness module.

### Difficulty

Easy: port an existing proof of about 90 lines.
