# Blueprint: `PortObservation3Example` (port of DRT App. D.1, the example after Obs 3)

Lean file: `CurvedContracts/Results/PortObservation3Example.lean`. Source: DRT App. D.1;
PORTING #10 (G1). Stage B original: `observation3_example` in
`LinearContractTheory/Results/Observation3.lean`.

## `port_observation3_example`

### Statement

The model is DRT's example: `x = (1, 3, 6)`, action `i` leads surely to outcome `i`, and
`c = (0, 1, 2)`. The claim says that for every curvature `λ`:
- the curved contracts with `α ∈ [0, 1]` implement exactly the actions `{0, 2}`;
- the curved contract at the indifference share `α_{1,2}(λ)` (between the middle and the last
  action) implements action `0`.

```lean
def port_observation3_example : Prop :=
  ∀ M : Model (Fin 3) (Fin 3), IsObservation3Example M → ∀ lam : ℝ,
    curvedImpl M lam = {0, 2} ∧
      Implements M (curvedWage M (indiffShareCurved M lam 1 2) lam) 0
```

### Expected verdict: **false**

Sources:
- `-- EXPECTED FALSE` comment: witness O3 at `λ = −ln 2`. It notes that both conjuncts hold for `λ > λ̄ ≈ −0.1644` (auditor E, round 1).
- PORTING #10: likely false.
- Auditor C, round 1: **F**, O3 exact, **machine-checked**.

**One correction in round 2.** Auditor E showed that the least share making action 2 a best
response at `λ = −ln 2` is `64 ln 2/7`, not `128 ln 2/31`; C round 2 accepted it. The
refutation below uses only the second conjunct, so the correction does not affect it.

### Witness O3 (exact)

`M = O3M`: laws `single i`, costs `![0, 1, 2]`, rewards `![1, 3, 6]`. `IsObservation3Example`
holds by `⟨rfl, fun _ => rfl, rfl⟩`. Take `λ = −L` with `L = ln 2`.

- `φ_{−L}(x) = (1 − 2^{−x})/L`, so `Φ = (1/2, 7/8, 63/64)/L`.
- `indiffShareCurved M (−L) 1 2 = (2 − 1)/((63/64 − 7/8)/L) = 64L/7`.
- At `α = 64L/7` the agent's utilities are `(32/7, 7, 7)`. So action `0` is **not** a best response: `7 > 32/7`.

The second conjunct is therefore false. The first conjunct is false too: `curvedImpl = {0}`,
because action 2 needs `α ≥ 64L/7 > 1`. The first conjunct is not needed.

### Lean route

The proof already exists: `blueprint/curved/audit/lean/C_C_RefuteO3.lean`,
`AuditC.port_observation3_example_false`. It is sorry-free.

1. Port it into the Results file, replacing the Showcase import with `CurvedContracts.Definition`. The names are the same.
2. Set the verdict type to `¬ port_observation3_example`.

The core of the proof: `(h O3M O3M_isExample (-Real.log 2)).2.1.1 1` is the best-response
inequality at action 1. Unfold `agentUtility`, `curvedWage`, `indiffShareCurved`, `expTransfer`
and `curvedTransform`. Rewrite `exp(−L·n) = 1/2^n`, then use `field_simp` and `norm_num`.

### Dependencies

- Stage C claims: none.
- Existing Lean: `audit/lean/C_C_RefuteO3.lean`.
- atlas: `expectedUtility_single`.
- Mathlib: `Real.log_inv`, `Real.log_pow`, `Real.exp_log`.

### Missing preliminaries

None. Optionally, a shared `exp_neg_log_two_mul (n : ℕ) : Real.exp (-Real.log 2 * n) = ((2:ℝ)^n)⁻¹`;
DefinitionTests' `curvedTransform_log_natCast` with `b = 1/2` also works.

### Difficulty

Easy: the proof exists and is about 30 lines. Risk: negligible.

**Note.** If the orchestrator wants the true region as a separate claim (PORTING decision 8:
`λ > λ̄ = ln u*`, where `u*` is the root in `(0, 1)` of `u⁴ + u³ + u² − u − 1`), it would be
medium to hard and is not part of this file.
