# Blueprint: `PortLemma3` (port of DRT Lemma 3, readings A and B)

Lean file: `CurvedContracts/Results/PortLemma3.lean`. Source: DRT Lemma 3; PORTING #20 (G1)
and §1.3. Stage B original: `lemma3` in `LinearContractTheory/Results/Lemma3.lean`, with the
public helpers `Lemma3.exists_implements_affineContract`, `Lemma3.payoff_le_affineContract`
and `Lemma3.expectedUtility_twoPoint_of_eq_zero`.

## `port_lemma3_a` (reading A: the principal knows only `R`)

### Statement

Take DRT's ambiguous setting and a fixed curvature `λ`. For every limited-liability contract
`t` there are compatible distributions `F` and an affine-curved contract `α₀ + α₁ φ_λ(x)`, with
`α₀, α₁ ≥ 0`, whose payoff under `F` is at least that of `t`.

```lean
def port_lemma3_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∀ t : O → ℝ, Model.LimitedLiability t →
      ∃ F, S.Compatible F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
        payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)
```

### Expected verdict: **true**

- File docstring: true.
- PORTING #20(A): likely true. It sketches the argument: take `F′` on `{x = 0, x_max}`; if `t_m < t₁`, use DRT's Claim 1 with `acw 0 0`.
- Auditor C, round 1: T (the `F′` argument checked).

All sources agree.

### Proof

Let `o₁` be the outcome with `x = 0` (A4) and `oₘ` an outcome with the largest reward
`x_m > 0` (`exists_extreme_outcomes`). Let `F′_a` be the two-point law on `{o₁, oₘ}` with mean
`R_a`. It is compatible, and for every payment vector `d`:

  `E_{F′_a}[d] = d(o₁) + (d(oₘ) − d(o₁))·R_a/x_m`  (`Lemma3.expectedUtility_twoPoint_of_eq_zero`).

**Case `t(oₘ) < t(o₁)`.** This is DRT's Claim 1, copied from Stage B.
- The affine-curved contract `(0, 0)` is the zero contract, the same function as `S.affineContract 0 0` (`funext; simp`).
- Stage B's Claim-1 branch shows `payoff_{F′} t ≤ payoff_{F′} (affineContract 0 0)`:
  - the zero contract implements the zero-cost action `i`, which has the lowest `R`;
  - `t − 0` has an `F′`-expectation `t₁ + (t_m − t₁)R_k/x_m`, which is largest at the lowest `R`, that is, at `i`, and nonnegative there;
  - so `Lemma3.payoff_le_affineContract` applies (payment shift).

**Case `t(oₘ) ≥ t(o₁)`.** Take `α₀ = t(o₁) ≥ 0` and `α₁ = (t(oₘ) − t(o₁))/φ_λ(x_m) ≥ 0`. Note `φ_λ(x_m) > 0` because `x_m > 0`.
- The affine-curved contract takes the value `α₀ + α₁φ_λ(0) = t(o₁)` at `o₁` and `α₀ + α₁φ_λ(x_m) = t(oₘ)` at `oₘ`.
- So under `F′` both contracts have the same expected payment at every action.
- Costs and `R` are the same in both models (the same model), so `payoff_congr` gives **equality**.

No Claim 3 or Claim 4 is needed, because `F′` makes every contract payment-equivalent to the chord
through its two end values. Stage B needed the split laws `F″` only because the linear-in-`x`
affine chord must pass through `(0, t₁)` and `(x_m, t_m)`. Here the chord is affine in `φ_λ(x)`,
and it does pass through both points.

### Transformed-model reuse

Stage B's `lemma3` on `S` gives an affine contract in `x`. That contract is not affine-curved, and
under Stage B's `F″` the two contracts are not payment-equivalent. So `lemma3` is not reused.
The reused pieces are:
- the `F′` construction: `twoPoint`, `expectedUtility_twoPoint_mean`, `Lemma3.expectedUtility_twoPoint_of_eq_zero`;
- Stage B's Claim-1 branch, copied;
- `Lemma3.exists_implements_affineContract` and `Lemma3.payoff_le_affineContract`.

### Lean route (compiled in scratch ✓, `bp/bpD/Prelim4.lean`)

```lean
theorem port_lemma3_a_verdict : port_lemma3_a := by
  intro A O _ _ S lam hS t ht
  classical
  obtain ⟨o₁, oₘ, hx₁, hxm, hmax, hRm⟩ := S.exists_extreme_outcomes hS
  have h1m : S.reward o₁ < S.reward oₘ := by rw [hx₁]; exact hxm
  have hR0 : ∀ a, S.reward o₁ ≤ S.expReward a := fun a => by
    rw [hx₁]; exact S.expReward_nonneg a
  set F' : A → StdSimplex ℝ O := fun a => twoPoint S.reward o₁ oₘ (S.expReward a) h1m (hR0 a)
    (hRm a)
  have hF' : S.Compatible F' := fun a => expectedUtility_twoPoint_mean _ _ _ _ _ _ _
  have hF'eu : ∀ (d : O → ℝ) a, expectedUtility d (F' a) =
      d o₁ + (d oₘ - d o₁) / S.reward oₘ * S.expReward a := fun d a =>
    Lemma3.expectedUtility_twoPoint_of_eq_zero _ _ _ _ _ hx₁
  have hφm : 0 < curvedTransform lam (S.reward oₘ) := DefinitionTests.curvedTransform_pos hxm
  have hφ1 : curvedTransform lam (S.reward o₁) = 0 := by
    rw [hx₁]; exact DefinitionTests.curvedTransform_zero_right lam
  rcases lt_or_ge (t oₘ) (t o₁) with hlt | hle
  · have h00 : S.affineCurvedContract 0 0 lam = S.affineContract 0 0 := by
      funext j; simp [AmbiguousSetting.affineCurvedContract, AmbiguousSetting.affineContract]
    refine ⟨F', hF', 0, 0, le_rfl, le_rfl, ?_⟩
    rw [h00]
    obtain ⟨i, hi⟩ := Lemma3.exists_implements_affineContract hS (le_refl (0 : ℝ)) le_rfl
    have hi' := hi F' hF'
    have hci : S.cost i = 0 := by
      obtain ⟨z, hz⟩ := hS.2.2.2.2.1.2.2
      have h := hi'.1.1 z
      simp only [Model.agentUtility, AmbiguousSetting.payment_affineContract hF',
        AmbiguousSetting.cost_toModel, hz] at h
      linarith [S.cost_nonneg i]
    have hRi : ∀ k, S.expReward i ≤ S.expReward k :=
      hS.2.2.2.2.1.1.reward_le_of_cost_eq_zero S.cost_nonneg hci
    have hd : ∀ o, (t - S.affineContract 0 0) o = t o := fun o => by
      simp [AmbiguousSetting.affineContract]
    refine Lemma3.payoff_le_affineContract hS hF' ht hi' (fun k => ?_) ?_
    · rw [hF'eu, hF'eu, hd, hd]
      have hs : (t oₘ - t o₁) / S.reward oₘ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hlt.le) hxm.le
      nlinarith [hRi k]
    · exact le_expectedUtility_of_forall_le (fun o => by rw [hd]; exact ht o) _
  · set α₀ := t o₁
    set α₁ := (t oₘ - t o₁) / curvedTransform lam (S.reward oₘ) with hα₁def
    refine ⟨F', hF', α₀, α₁, ht o₁, div_nonneg (sub_nonneg.2 hle) hφm.le, le_of_eq ?_⟩
    refine payoff_congr (M := S.toModel F') (M' := S.toModel F') (fun _ => rfl) (fun _ => rfl)
      (fun a => ?_)
    rw [AmbiguousSetting.payment_toModel, AmbiguousSetting.payment_toModel, hF'eu, hF'eu]
    simp only [AmbiguousSetting.affineCurvedContract, hφ1, mul_zero, add_zero]
    rw [hα₁def]
    field_simp
    ring
```

## `port_lemma3_b` (reading B: the principal knows `R` and `T = Φ(λ)`)

### Statement

As (A), but compatibility is `CompatibleAt lam T`: the distributions must match both `R_a` and
`T_a = E_{F_a}[φ_λ(x)]`. The hypothesis `IsAmbiguous` becomes `IsAmbiguousAt lam T`.

```lean
def port_lemma3_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∀ t : O → ℝ, Model.LimitedLiability t →
      ∃ F, S.CompatibleAt lam T F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
        payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)
```

### Expected verdict: **false**

- The `-- EXPECTED FALSE` comment gives witness S with `T = Φ(ln 2)`. It adds that the refutation is unchanged with a 4th unused outcome, so it is not an artifact of `3 ≤ card O`.
- PORTING #20(B): likely false.
- Auditor C, round 1: **F**, S exact.

All sources agree.

### Witness S (exact)

**The setting.** `S : AmbiguousSetting (Fin 2) (Fin 3)` with:
- `reward = ![0, 8, 16]`;
- `cost = ![0, 1]`;
- `expReward = ![1, 8]`.

Take `λ = L = ln 2`, so `φ_L(x) = (2^x − 1)/L`, and `T = ![65535/(16L), 255/L]`.

**The compatible family.** `F₀`, with:
- `F₀ 0 = mix (15/16) (single 0) (single 2)`, which is `(15/16)δ_{x=0} + (1/16)δ_{x=16}`;
- `F₀ 1 = single 1`, which is `δ_{x=8}`.

**Hypotheses.**
- `IsAmbiguous S`:
  - `3 ≤ card (Fin 3)`;
  - rewards are `≥ 0` and injective;
  - `F₀` is compatible: means `16/16 = 1` and `8`;
  - A1: `R = (1, 8)` is injective, and `1 < 8 → 0 < 1`;
  - A2: `W = (1, 7)`, unique maximum;
  - A3: `c₀ = 0`;
  - A4: `x = 0` occurs.
- `CompatibleAt L T F₀`:
  - `E_{F₀ 0}[φ] = (1/16)(2^16 − 1)/L = 65535/(16L)`;
  - `E_{F₀ 1}[φ] = (2^8 − 1)/L = 255/L`.
- So `IsAmbiguousAt L T` holds.

`T₀ = 4095.9375/L > T₁ = 255/L`, while `c₀ < c₁`.

**The contract.** `t = S.linearContract (1/7)`, with limited liability since rewards are `≥ 0`.

**Refutation.** Suppose the claim gives `F` with `CompatibleAt L T F`, `α₀, α₁ ≥ 0`, and
`payoff_F t ≤ payoff_F (acw α₀ α₁ L)`.

1. **`payoff_F t = 48/7`.**
   - `F` is compatible (`hF.1`), so by Stage B `AmbiguousSetting.payoff_linearContract_congr hF.1 hF₀.1 (1/7)` the payoff is the one under `F₀`.
   - Under `F₀`, the payments are `R/7 = (1/7, 8/7)` and the utilities are `(1/7, 1/7)`, a tie.
   - Profits are `(6/7, 48/7)`, so action 1 is `Selected`. IR holds.
   - The payoff is `8 − 8/7 = 48/7`.
2. **`payoff_F (acw α₀ α₁ L) ≤ 1`.**
   - Under any `CompatibleAt` family, the payment at `a` is `α₀ + α₁T_a`. Use `payment_affineCurvedContract_of_compatibleAt`, proposed below.
   - The utilities are `α₀ + α₁T₀` and `α₀ + α₁T₁ − 1`. The first is strictly larger, since `T₀ ≥ T₁` and `α₁ ≥ 0`.
   - So action 0 is the unique best response: `Selected` holds trivially, and IR holds.
   - The payoff is `1 − α₀ − α₁T₀ ≤ 1`.
3. So `48/7 ≤ 1`, a contradiction.

**Remarks.** No uniqueness of the compatible `F` is needed: both computations hold for every
`CompatibleAt` family. `IsAmbiguousAt` holds, so the claim is not vacuous.

### Dependencies (file)

- Stage C claims: none. The shared witness S is also used by `port_theorem1_b` (`PortTheorem1.md`). I propose a shared module `CurvedContracts/Witnesses/AmbiguousS.lean` holding:
  - `sAmb`, `sLaw`;
  - `isAmbiguousAt_sAmb`;
  - `payoff_linearContract_sAmb : ∀ F, S.Compatible F → payoff (S.toModel F) (S.linearContract (1/7)) = 48/7`;
  - `payoff_affineCurvedContract_sAmb_le : ∀ F, S.CompatibleAt L T F → 0 ≤ α₀ → 0 ≤ α₁ → payoff … ≤ 1`.
- Stage B:
  - Prelims: `twoPoint`, `expectedUtility_twoPoint_mean`, `AmbiguousSetting.exists_extreme_outcomes`, `payment_toModel`, `payment_affineContract`, `payoff_congr`, `payoff_linearContract_congr`, `NoDominatedActions.reward_le_of_cost_eq_zero`;
  - Lemma3: `Lemma3.*` (three helpers);
  - Prelims: `le_expectedUtility_of_forall_le`.
- DefinitionTests: `curvedTransform_pos`, `curvedTransform_zero_right`, `curvedTransform_log_natCast` (for S).
- atlas: `mix`, `expectedUtility_mix`, `expectedUtility_single`.

### Missing preliminaries

- `payment_affineCurvedContract_of_compatibleAt (hF : S.CompatibleAt lam T F) (α₀ α₁ : ℝ) (a : A) : (S.toModel F).payment (S.affineCurvedContract α₀ α₁ lam) a = α₀ + α₁ * T a`. Not compiled. Proof: `payment_const_add` plus the compiled `payment_curvedContract_of_compatibleAt`, ✓ in `bp/bpD/Prelim3.lean`.
- `curvedTransform_pos`, `curvedTransform_zero_right` ✓ (DefinitionTests; move to Prelims).

### Difficulty

- (A): easy to medium (compiled, about 50 lines).
- (B): medium. The work is the S instance: `IsAmbiguous`, `CompatibleAt` via `mix` expectations and `2^16`, and two implementation computations. It shares with `PortTheorem1`.
