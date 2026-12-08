# Blueprint: `PortLemma1` (port of DRT Lemma 1)

Lean file: `CurvedContracts/Results/PortLemma1.lean`. Source: DRT Lemma 1; PORTING #12 (G1),
orchestrator decision 2. Stage B original: `lemma1` in `LinearContractTheory/Results/Lemma1.lean`
(helpers `Lemma1.exists_onUpperEnvelope_of_le`, `Lemma1.onUpperEnvelope_lt`).

`Env λ α a` below abbreviates `OnUpperEnvelope (expTransfer M lam) M.cost α a`. It says that the
line `αΦ_a − c_a` is maximal, nonnegative, and that ties go to the highest `Φ`.

## `port_lemma1_a` (welfare `R − c`)

### Statement

For `0 ≤ α < α' ≤ 1`, suppose `a` is on the envelope at `α`. Then:
- some `a'` is on the envelope at `α'`;
- every such `a'` is either `a`, or has `Φ_a < Φ_{a'}`, `c_a < c_{a'}` and `R_a − c_a ≤ R_{a'} − c_{a'}`.

```lean
def port_lemma1_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α α' : ℝ, 0 ≤ α → α < α' → α' ≤ 1 → ∀ a : A,
      OnUpperEnvelope (expTransfer M lam) M.cost α a →
        (∃ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a') ∧
        ∀ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a' →
          a' = a ∨ (expTransfer M lam a < expTransfer M lam a' ∧ M.cost a < M.cost a' ∧
            welfare M a ≤ welfare M a')
```

### Expected verdict: **false**

Sources:
- `-- EXPECTED FALSE` comment: W at `λ = ln 2`. The envelope action is 0 at `α = 0` and 1 at `α' = 1/2`; welfare goes from 1 to 1/2.
- PORTING #12(a): likely false.
- Auditor C, round 1: **F**, W exact. C's S7 suggests `α' = ln 2`: rational payments, easier Lean.

All sources agree.

**Mechanism.** At `α ≤ 1` the agent maximizes `Φ − c`, not `R − c`.

### Witness W (exact)

Let `L = ln 2`. Use `wModel (3/2) (9/5)` from the proposed shared module (see `PortObservation2.md`):
- `x = (0, 1, 3, 4)`;
- action 0: law `δ_{x=1}`, cost `0`;
- action 1: law `½δ₀ + ½δ₄`, cost `3/2`;
- action 2: law `δ_{x=3}`, cost `9/5`.

Then:
- `R = (1, 2, 3)`, `W = (1, 1/2, 6/5)`;
- `LΦ = ψ̄ = (1, 15/2, 7)`.

Data of the refutation: `λ = L`, `α = 0`, `α' = L`, `a = 0`, and the second conjunct at `a' = 1`.

Checks:
- **`IsSetting`.**
  - Rewards `≥ 0`.
  - A1: `R` is injective, and `R`-order = `c`-order.
  - A2: action 2 is the unique welfare maximizer (`6/5 > 1 > 1/2`).
  - A3: `c₀ = 0`.
- **Shares.** `0 ≤ α = 0 < α' = L ≤ 1` (`Real.log_le_sub_one_of_pos`: `ln 2 ≤ 1`).
- **`Env λ 0 0`.**
  - `0 ≤ 0·Φ₀ − 0`.
  - Every line at `α = 0` is `−c_b ≤ 0`.
  - Ties: `−c_b = 0` forces `b = 0`, so `Φ_b ≤ Φ_0` holds trivially. `fin_cases b; norm_num`.
- **`Env λ L 1`.** At `α' = L` the agent's lines are `ψ̄ − c = (1, 6, 26/5)`.
  - Action 1 is the unique maximum, and `6 ≥ 0`.
  - Ties occur only for `b = 1`.
- **The conclusion fails at `a' = 1`.**
  - `1 = 0` is false.
  - `welfare 0 = 1 ≤ welfare 1 = 1/2` is false.

### Lean route

`intro h`, then `have := (h (wModel …) hW L 0 L le_rfl hL0 hL1 0 hEnv0).2 1 hEnv1`, then
`rcases this with h | ⟨-, -, hw⟩`:
- the first case is `Fin` decidability;
- in the second, rewrite with `welfare`, `expReward_wModel` and `norm_num`.

The payments at `α' = L` are `L·φ_L(x) = 2^x − 1 = (0, 1, 7, 15)`. Use `curvedTransform_log_natCast`
or the auditor's `exp_log_two_mul`.

## `port_lemma1_b` (welfare `Φ − c`)

### Statement

The same as `port_lemma1_a`, with the last inequality replaced by
`Φ_a − c_a ≤ Φ_{a'} − c_{a'}`, the welfare of `G_λ`.

```lean
def port_lemma1_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α α' : ℝ, 0 ≤ α → α < α' → α' ≤ 1 → ∀ a : A,
      OnUpperEnvelope (expTransfer M lam) M.cost α a →
        (∃ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a') ∧
        ∀ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a' →
          a' = a ∨ (expTransfer M lam a < expTransfer M lam a' ∧ M.cost a < M.cost a' ∧
            expTransfer M lam a - M.cost a ≤ expTransfer M lam a' - M.cost a')
```

### Expected verdict: **true**

Sources:
- file docstring: true;
- PORTING #12(b): likely true;
- auditor C, round 1: T (proof sketch; random: 0 failures).

All sources agree. PORTING notes that (b) fails without the cap `α' ≤ 1`.

### Proof

**(i) Existence.** `Env λ α a` gives `0 ≤ αΦ_a − c_a`. Since `Φ_a ≥ 0` (nonnegative rewards) and
`α ≤ α'`, we get `0 ≤ α'Φ_a − c_a`. Some line is then nonnegative at `α'`, so an envelope action
exists by `exists_onUpperEnvelope`.

**(ii) Comparison.** Let `a' ≠ a` be on the envelope at `α'`. Envelope optimality gives

- (E1) `αΦ_{a'} − c_{a'} ≤ αΦ_a − c_a`, at `α`;
- (E2) `α'Φ_a − c_a ≤ α'Φ_{a'} − c_{a'}`, at `α'`.

Then:
1. Adding (E1) and (E2) gives `(α' − α)(Φ_{a'} − Φ_a) ≥ 0`, so `Φ_a ≤ Φ_{a'}`.
2. If `Φ_a = Φ_{a'}`, then (E1) and (E2) give `c_a ≤ c_{a'}` and `c_{a'} ≤ c_a`. So `c_a = c_{a'}`, and `a = a'` by cost injectivity (A1 on `M`), a contradiction. Hence `Φ_a < Φ_{a'}`.
3. By (E1) and `α ≥ 0`: `c_{a'} − c_a ≥ α(Φ_{a'} − Φ_a) ≥ 0`. Cost injectivity makes the inequality strict: `c_a < c_{a'}`.
4. By (E2) and `α' ≤ 1`: `c_{a'} − c_a ≤ α'(Φ_{a'} − Φ_a) ≤ Φ_{a'} − Φ_a`.

Without the cap, step 4 fails. The envelope tie clause is not used.

**Transformed-model reuse.**
- **(i) transfers.** Stage B's `Lemma1.exists_onUpperEnvelope_of_le` is generic in `(R, c)` and needs only `∀ a, 0 ≤ R a`. Instantiate it with `R := Φ`.
- **(ii) does not transfer.** Stage B's `Lemma1.onUpperEnvelope_lt` needs `NoDominatedActions T c`, which is A1 on `G_λ = (Φ, c)`. That fails in general: on witness S, `Φ₀ > Φ₁` while `c₀ < c₁`. The adapted lemma below replaces A1 on `G_λ` by:
  - `c` injective, which follows from A1 on `M`;
  - `0 ≤ α`, which the claim provides.

  Stage B never needed `0 ≤ α`, since A1 gave the cost order directly.

### Lean route (compiled in scratch ✓, `bp/bpD/Prelim1.lean`)

```lean
theorem onUpperEnvelope_lt_of_cost_injective {T c : A → ℝ} (hc : Function.Injective c)
    {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α < α') (hα' : α' ≤ 1) {a a' : A}
    (ha : OnUpperEnvelope T c α a) (ha' : OnUpperEnvelope T c α' a') :
    a' = a ∨ (T a < T a' ∧ c a < c a' ∧ T a - c a ≤ T a' - c a') := by
  by_cases heq : a' = a
  · exact Or.inl heq
  refine Or.inr ?_
  have h₁ := ha.2.1 a'
  have h₂ := ha'.2.1 a
  have hle : T a ≤ T a' := by
    by_contra hlt
    have : 0 < (α' - α) * (T a - T a') := mul_pos (sub_pos.2 hαα') (sub_pos.2 (not_le.1 hlt))
    nlinarith
  have hlt : T a < T a' := by
    refine lt_of_le_of_ne hle fun h => heq (hc ?_).symm
    rw [h] at h₁ h₂
    linarith
  have hcle : c a ≤ c a' := by nlinarith [mul_nonneg hα (sub_nonneg.2 hle)]
  have hcost : c a < c a' := lt_of_le_of_ne hcle fun h => heq (hc h).symm
  refine ⟨hlt, hcost, ?_⟩
  have : α' * (T a' - T a) ≤ 1 * (T a' - T a) :=
    mul_le_mul_of_nonneg_right hα' (sub_nonneg.2 hle)
  linarith

theorem port_lemma1_b_verdict : port_lemma1_b := by
  intro A O _ _ M hM lam α α' hα hαα' hα' a ha
  exact ⟨Lemma1.exists_onUpperEnvelope_of_le
      (DefinitionTests.expTransfer_nonneg M hM.1 lam) hαα'.le ha,
    fun _ ha' => onUpperEnvelope_lt_of_cost_injective hM.noDominatedActions.cost_injective
      hα hαα' hα' ha ha'⟩
```

### Dependencies (file)

- Stage C claims: none.
- Stage B:
  - `Lemma1.exists_onUpperEnvelope_of_le`;
  - `exists_onUpperEnvelope`, `NoDominatedActions.cost_injective`, `IsSetting.noDominatedActions` (Prelims).
- DefinitionTests:
  - `expTransfer_nonneg`;
  - for (a): `curvedTransform_log_natCast`.
- Shared witness: `wModel` (proposed; see `PortObservation2.md`).

### Missing preliminaries

- `onUpperEnvelope_lt_of_cost_injective` ✓ (above). Its natural home is a curved Prelims file. `PortCorollary2` and `PortCorollary3` do not need it.
- `expTransfer_nonneg` ✓ (DefinitionTests; move to Prelims).
- `wModel` and its payment, `expReward` and `IsSetting` lemmas (shared with Obs 2, Lemma 2, Cor 1, Cor 2).

### Difficulty

- (a): easy to medium. The work is the W instance: `IsSetting`, plus the two envelope memberships, which hold by `fin_cases` and `norm_num` after rewriting the `exp` values.
- (b): easy, compiled.
