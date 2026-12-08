# Blueprint: `PortCorollary4` (port of DRT Corollary 4)

Lean file: `CurvedContracts/Results/PortCorollary4.lean`. Source: DRT Cor 4; PORTING #17 (G1).
Stage B original: `corollary4` and `Corollary4.linearWage_congr_equiv` in
`LinearContractTheory/Results/Corollary4.lean`.

## `port_corollary4_a` (both roles of `R` preserved)

### Statement

Let `M` and `M'` be two settings, and let `b : A ≃ A'` be a bijection of actions that preserves:
- expected rewards (the revenue role);
- costs;
- expected transfers `Φ(λ)` (the slope role).

Then for every `α ∈ [0, 1]`, the curved contract `(α, λ)` has the same implementability and the
same principal payoff in `M` and in `M'`. The hypothesis `hΦ` is added to DRT's statement; it is
recorded in the docstring and in auditor C's table.

```lean
def port_corollary4_a : Prop :=
  ∀ {A O A' O' : Type} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O'), IsSetting M → IsSetting M' → ∀ b : A ≃ A',
    (∀ a, expReward M' (b a) = expReward M a) → (∀ a, M'.cost (b a) = M.cost a) →
    ∀ lam : ℝ, (∀ a, expTransfer M' lam (b a) = expTransfer M lam a) →
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      (∀ a, Implements M (curvedWage M α lam) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧
        payoff M (curvedWage M α lam) = payoff M' (curvedWage M' α lam)
```

### Expected verdict: **true**

Sources:
- file docstring: true;
- PORTING #17(a): likely true, via Stage B `implements_congr`/`payoff_congr`;
- auditor C, round 1: T (utilities and profits are preserved).

All sources agree.

### Proof

Implementation and payoff depend only on three quantities per action: cost, expected reward, and
expected payment. Under `cw α λ` the payment is `αΦ_a`, so all three are preserved by `b`.

### Transformed-model reuse

Stage B's `Corollary4.linearWage_congr_equiv` cannot be used on `G_λ`, `G'_λ`: it would preserve
`expReward G_λ = Φ` but not the revenue `R`, and `Implements` on `G_λ` is not `Implements` on
`M`. Instead, reuse the **generic** Stage B lemmas `implements_congr_equiv` and
`payoff_congr_equiv` (Prelims). They take cost, `expReward` and payment equalities directly. The
claim's hypotheses `IsSetting` and `α ∈ [0, 1]` are not used.

### Lean route (compiled in scratch ✓, `bp/bpD/Prelim1.lean`)

```lean
theorem port_corollary4_a_verdict : port_corollary4_a := by
  intro A O A' O' _ _ _ _ M M' _ _ b hR hc lam hΦ α _
  have hc' : ∀ a, M.cost a = M'.cost (b a) := fun a => (hc a).symm
  have hR' : ∀ a, expReward M a = expReward M' (b a) := fun a => (hR a).symm
  have hp : ∀ a, M.payment (curvedWage M α lam) a = M'.payment (curvedWage M' α lam) (b a) :=
    fun a => by rw [payment_curvedWage, payment_curvedWage, hΦ]
  exact ⟨implements_congr_equiv b hc' hR' hp, payoff_congr_equiv b hc' hR' hp⟩
```

`payment_curvedWage` is the DefinitionTests lemma (signature `(M) (α lam) (a)`), or the proposed
Prelims copy.

## `port_corollary4_b` (literal: only `R` and `c` preserved)

### Statement

The same as (a), but without `hΦ`: the bijection preserves only expected rewards and costs, as
in DRT.

```lean
def port_corollary4_b : Prop :=
  ∀ {A O A' O' : Type} [Fintype A] [Fintype O] [Fintype A'] [Fintype O']
    (M : Model A O) (M' : Model A' O'), IsSetting M → IsSetting M' → ∀ b : A ≃ A',
    (∀ a, expReward M' (b a) = expReward M a) → (∀ a, M'.cost (b a) = M.cost a) →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      (∀ a, Implements M (curvedWage M α lam) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧
        payoff M (curvedWage M α lam) = payoff M' (curvedWage M' α lam)
```

### Expected verdict: **false**

Sources:
- `-- EXPECTED FALSE` comment: witness C4 at `λ = ln 2`, `α = ln 2/5`;
- PORTING #17(b): likely false. DRT itself says "This property is special to linear contracts";
- auditor C, round 1: **F**, C4 exact, **machine-checked**.

All sources agree.

### Witness C4 (exact)

`O = Fin 3` with `x = (0, 2, 4)`, and `A = Fin 2` in both settings.

| Setting | Action 0 | Action 1 |
|---|---|---|
| `M` | `δ_{x=0}`, cost 0 | `δ_{x=2}`, cost 1 |
| `M'` | `δ_{x=0}`, cost 0 | `½δ₀ + ½δ₄`, cost 1 |

Both settings have `R = (0, 2)` and `c = (0, 1)`. The bijection is `b = Equiv.refl`. Take
`λ = L = ln 2` and `α = L/5 ∈ [0, 1]`.

Hypotheses:
- **`IsSetting` for both settings.** Rewards are `≥ 0`. A1: `R` is injective and increasing, as is `c`. A2: `W = (0, 1)`, with a unique maximizer. A3 holds.
- **Equal `R` and `c`.** By construction.

Computation:
- At `α = L/5` the payments are `(1/5)(2^x − 1)`.
- In `M`, utilities are `(0, 3/5 − 1) = (0, −2/5)`, so action 0 is implemented.
- In `M'`, utilities are `(0, (1/5)·(15/2) − 1) = (0, 1/2)`, so action 1 is implemented.

The first conjunct at `a = 1` fails: `Implements M' … 1` holds, but `Implements M … 1` does not.

### Lean route

The proof exists: `blueprint/curved/audit/lean/C_C_RefuteC4.lean`,
`AuditC.port_corollary4_b_false : ¬ port_corollary4_b`. It is sorry-free. To use it:
1. Port it into the Results file. Change the import from Showcase to `CurvedContracts.Definition`; the names are the same.
2. Keep its helpers (`C4M`, `C4M'`, `pay_M`, `pay_M'`, `setting_of`, `exp_log_two_mul`) in a local namespace.

### Dependencies

- Stage C claims: none.
- Stage B (Prelims): `implements_congr_equiv`, `payoff_congr_equiv`.
- DefinitionTests: `payment_curvedWage`.
- Existing Lean: `audit/lean/C_C_RefuteC4.lean`.

### Missing preliminaries

- `payment_curvedWage` ✓ (move to Prelims).

### Difficulty

- (a): easy (compiled, 6 lines).
- (b): easy (port the existing proof, about 100 lines).
