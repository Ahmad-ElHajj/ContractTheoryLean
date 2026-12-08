# Blueprint: `PortTheorem1` (port of DRT Theorem 1, robust optimality, readings A and B)

Lean file: `CurvedContracts/Results/PortTheorem1.lean`. Source: DRT Thm 1; PORTING #23 (G1).
Stage B original: `theorem1` in `LinearContractTheory/Results/Theorem1.lean`. Its proof chains
`lemma3`, then `observation5`, then optimality of `α` under `F`, then independence of the
linear payoff from `F` (Cor 4).

Both ports are expected **false**. Each one breaks at a different link of the Stage B chain:

| Reading | Link that fails | Ported claim behind it |
|---|---|---|
| (A) | "linear payoff is the same under every compatible `F`" | `port_corollary4_b` |
| (B) | Lemma 3 | `port_lemma3_b` |

The other links do hold: `port_lemma3_a`, `port_observation5`, and `port_optimalLinear_exists_b`
(the optimal `α` exists in reading B).

## `port_theorem1_a` (reading A; `∃`-form)

### Statement

Take DRT's ambiguity set and any curvature `λ`. The claim: some curved contract `(α, λ)` with
`α ≥ 0` has the maximum worst-case payoff among all limited-liability contracts.

The claim is stated in `∃`-form, not as "an optimal `α` is robust". The reason: `IsOptimalCurved`
can be unsatisfiable (`port_optimalLinear_exists_a` is false), which would make the implication
form vacuous.

```lean
def port_theorem1_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∃ α ≥ 0, ∀ t : O → ℝ, Model.LimitedLiability t →
      S.worstCase t ≤ S.worstCase (S.curvedContract α lam)
```

### Expected verdict: **false**

Sources:
- The `-- EXPECTED FALSE` comment gives two exact witnesses: auditor C's RA at `λ = 1`, and auditor E's at `λ = log 4`.
- PORTING #23(A): likely false (RA; `max_α min_F ≈ 0.525 < 3/4`).
- Auditor C, round 1: **F**, with an exact certificate.
- Auditor E, round 1: exact witness.

All sources agree.

### Witness E (recommended; shared with `port_optimalLinear_exists_a`)

The data are as in `PortOptimalLinearExists.md`:
- `S = eAmb` with `x = (0, 1, 2)`, `R = (1/2, 1)` and `c = (0, 1/10)`;
- `λ = L₄ = log 4`;
- the family `F^A` with `F^A 0 = (3/4, 0, 1/4)` and `F^A 1 = δ₁`.

`IsAmbiguous` holds (see that file).

**Refutation.** Suppose `α ≥ 0` satisfies the claim. Take `t = S.linearContract (1/5)`. It has
limited liability because `x ≥ 0`.

1. **`worstCase t ≥ 4/5`.** Use the lower-bound half of `isGLB_worstCase`: show `4/5 ≤ payoff_F(t)` for every compatible `F`.
   - By Stage B `AmbiguousSetting.payoff_linearContract_congr hF hA (1/5)`, `payoff_F(t) = payoff_{F^A}(t)`.
   - Under `F^A`, `t` pays `R/5 = (1/10, 1/5)`. The utilities are `(1/10, 1/10)`, a tie.
   - The profits are `(2/5, 4/5)`, so action 1 is `Selected`. IR holds.
   - The payoff is `4/5`.
2. **`worstCase (cw α L₄) ≤ 1/2`.**
   - `worstCase (cw α L₄) ≤ payoff_{F^A}(cw α L₄)`, by the membership half of `isGLB_worstCase`.
   - `payoff_{F^A}(cw α L₄) = 1/2 − α·15/(4L₄)` (`payoff_eLawA_curved`), which is `≤ 1/2`.
3. So `4/5 ≤ 1/2`, a contradiction.

### Alternative witness RA (auditor C, `λ = 1`)

- `x = (0, 1, 2)`.
- Action `z`: mean `1/2`, cost `0`. Action `i*`: mean `3/2`, cost `1/2`.
- `worstCase(linear 1/2) = 3/4`.
- For every `α ≥ 0`, split at `α_B = 2/((e − 1)(e + 3)) ≈ 0.2035`:
  - if `α < α_B`, the laws `F_B` (`z = (3/4, 0, 1/4)`, `i* = (0, 1/2, 1/2)`) give payoff `≤ 1/2`;
  - otherwise, `F_A` (`i* = (1/4, 0, 3/4)`) gives payoff `< 3/4`.

RA needs `e`-arithmetic; prefer E.

## `port_theorem1_b` (reading B)

### Statement

The principal knows `R` and `T = Φ(λ)`. The claim: every `α` with `IsOptimalCurvedAt lam T α`
has, over the `F` compatible with `(R, T)`, the maximum worst-case payoff among all
limited-liability contracts.

```lean
def port_theorem1_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ α : ℝ, S.IsOptimalCurvedAt lam T α →
      ∀ t : O → ℝ, Model.LimitedLiability t →
        S.worstCaseAt lam T t ≤ S.worstCaseAt lam T (S.curvedContract α lam)
```

### Expected verdict: **false**

Sources:
- `-- EXPECTED FALSE` comment: witness S with `T = Φ(ln 2)`. The linear contract `1/7` has worst case `48/7`; every curved contract has worst case at most `1`.
- PORTING #23(B): likely false.
- Auditor C, round 1: **F**, S exact. Auditor C notes that `α = 0` is `IsOptimalCurvedAt`, so the claim is not vacuous.

All sources agree.

### Witness S (shared with `port_lemma3_b`; data in `PortLemma3.md`)

- `S = sAmb`: `x = (0, 8, 16)`, `c = (0, 1)`, `R = (1, 8)`.
- `λ = L = ln 2`, `T = (65535/(16L), 255/L)`.
- The family `F₀`:
  - action 0: `(15/16)δ₀ + (1/16)δ₁₆`;
  - action 1: `δ₈`.
- `IsAmbiguousAt L T` holds.

**Refutation.** Take `α = 0` and `t = S.linearContract (1/7)`.

1. **`IsOptimalCurvedAt L T 0`.** We need `0 ≤ 0`, and for every `CompatibleAt` family `F` and every `β ≥ 0`, `payoff_F(cw β) ≤ payoff_F(cw 0)`.
   - Under any `CompatibleAt` family, the payments are `β·T_a`. Since `T₀ > T₁` and `c₀ < c₁`, action 0 is the unique best response, and IR holds.
   - So `payoff_F(cw β) = 1 − βT₀ ≤ 1 = payoff_F(cw 0)`.
   - This is the `α₀ = 0` case of `payoff_affineCurvedContract_sAmb_le` (`PortLemma3.md`), with equality at `β = 0`.
2. **`worstCaseAt t ≥ 48/7`.** Use the lower-bound half of `isGLB_worstCaseAt`.
   - Every `CompatibleAt` family is `Compatible`, so by `payoff_linearContract_congr` the payoff equals its value under `F₀`, which is `48/7` (`PortLemma3.md`).
3. **`worstCaseAt (cw 0) ≤ payoff_{F₀}(cw 0) = 1`.** This is the membership half of `isGLB_worstCaseAt`.
4. So `48/7 ≤ 1`, a contradiction.

## Transformed-model reuse (both readings)

Stage B's `theorem1` does not transfer to `G_λ`. Stage B's links behave as follows:

| Stage B link | Fate under curved contracts |
|---|---|
| `lemma3` | (A) true (`port_lemma3_a`); (B) **false** (`port_lemma3_b`, same witness S) |
| `observation5` | true for both (`port_observation5`, generic `payoff_const_add_le`) |
| `IsOptimalLinear α` gives optimality under `F` | `IsOptimalCurved` / `IsOptimalCurvedAt` (definitional) |
| `payoff_linearContract_congr` (the linear payoff does not depend on `F`) | (A) **false** in general (`port_corollary4_b`); (B) true (`payoff_curvedContract_congrAt`) |

So the reading-(A) proof breaks at the last link, and the reading-(B) proof breaks at the first.
These are exactly the links the witnesses exploit.

## Lean route

Both readings are refuted by contradiction:

```lean
theorem port_theorem1_a_verdict : ¬ port_theorem1_a := by
  intro h
  obtain ⟨α, hα, hmax⟩ := h eAmb (Real.log 4) isAmbiguous_eAmb
  have h1 := hmax (eAmb.linearContract (1/5)) (LL proof)
  have hlow : 4/5 ≤ eAmb.worstCase (eAmb.linearContract (1/5)) :=
    (eAmb.isGLB_worstCase isAmbiguous_eAmb _).2 (by rintro _ ⟨F, hF, rfl⟩; …)  -- = 4/5
  have hup : eAmb.worstCase (eAmb.curvedContract α (Real.log 4)) ≤ 1/2 :=
    ((eAmb.isGLB_worstCase isAmbiguous_eAmb _).1 ⟨eLawA, compatible_eLawA, rfl⟩).trans (…)
  linarith

theorem port_theorem1_b_verdict : ¬ port_theorem1_b := by
  intro h
  have := h sAmb (Real.log 2) sT isAmbiguousAt_sAmb 0 isOptimalCurvedAt_sAmb_zero
    (sAmb.linearContract (1/7)) (LL proof)
  -- lower bound 48/7 via (isGLB_worstCaseAt …).2, upper bound 1 via (isGLB_worstCaseAt …).1
  linarith
```

## Dependencies

- **Stage C claims.** None is needed as a theorem.
  - Shared witnesses: E, with `PortOptimalLinearExists` (proposed `CurvedContracts/Witnesses/AmbiguousE.lean`); S, with `PortLemma3` (proposed `CurvedContracts/Witnesses/AmbiguousS.lean`). Schedule the witness modules first.
  - `isGLB_worstCaseAt` (shared prelim; also `PortCorollary5`).
- **Stage B.** `AmbiguousSetting.isGLB_worstCase`, `payoff_linearContract_congr`, `isSetting_toModel`, `payoff_eq`, `payment_linearContract`.
- **atlas.** `mix`, `expectedUtility_mix`, `expectedUtility_single`.
- **DefinitionTests.** `phi_log`, `curvedTransform_log_natCast`, `payment_curvedWage`.

## Missing preliminaries

- `isGLB_worstCaseAt` ✓ (compiled; `PortCorollary5.md`).
- `payment_curvedContract_of_compatibleAt` ✓ and `payment_affineCurvedContract_of_compatibleAt` (not compiled; easy).
- The witness modules (E, S) with the lemmas listed in `PortOptimalLinearExists.md` and `PortLemma3.md`.

## Difficulty

- (A): medium. The E instance is shared with `PortOptimalLinearExists`. Once it exists, about 30 lines remain.
- (B): medium. The S instance is shared with `PortLemma3`. Once it exists, about 30 lines remain.
