# Blueprint: `PortLemma5` (port of DRT Lemma 5)

Lean file: `CurvedContracts/Results/PortLemma5.lean`. Source: DRT Lemma 5; PORTING #26 (G1).
Stage B original: `lemma5` in `LinearContractTheory/Results/Lemma5.lean`.

## `port_lemma5`

### Statement

At a fixed curvature `λ`, the top action `e (N_λ − 1)` of `curvedImpl M λ` maximizes welfare, and
`OPT ≤ W_{e(N_λ − 1)}`.

```lean
def port_lemma5 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e →
      (∀ a, welfare M a ≤ welfare M (e (Ncurved M lam - 1))) ∧
        OPT M ≤ welfare M (e (Ncurved M lam - 1))
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment: instance S at `λ = ln 2`, `curvedImpl = {0}`, top welfare `1`,
  while `W_1 = 7 = OPT`;
- PORTING #26 (S).

All sources agree.

**Mechanism.** At `α ≤ 1` the agent maximizes `Φ − c`, not `R − c`. If the welfare maximizer has a
smaller `Φ(λ)` than a cheaper action, it is never a best response. This is main.tex Thm 31(c)'s
phenomenon.

### Witness S₄ (shared with `PortTheorem2`, `PortTheorem2Welfare`, `PortTheorem4`)

This is PORTING's S with the middle reward lowered from 8 to 7 and `c₁ = 1/2`, so that the same
model also refutes `port_theorem4_a` cheaply (see `PortTheorem4.md`). S itself works equally well
here.

- Outcomes `x = (0, 7, 16)` (`Fin 3`).
- Action 0: `(15/16)δ₀ + (1/16)δ₁₆`, cost `0`. Action 1: `δ₇`, cost `1/2`.
- `R = (1, 7)`, `W = (1, 13/2)`.
- At `L = ln 2`: `Φ_0(L) = (1/16)(2^16 − 1)/L = 65535/(16L)` and `Φ_1(L) = (2^7 − 1)/L = 127/L`.
  So `Φ_0 > Φ_1`.

`IsSetting`:
- rewards `≥ 0`;
- A1: `R_0 = 1 < 7 = R_1` and `c_0 = 0 < 1/2 = c_1`;
- A2: action 1 (`W = 13/2`) is the unique welfare maximizer;
- A3: `c_0 = 0`.

**Key fact: action 1 is never a curved best response at `λ = L`.** For `α ≥ 0`:
`U_1 − U_0 = α(Φ_1 − Φ_0) − 1/2 ≤ −1/2 < 0`.

**`curvedImpl S₄ L = {0}`.**
- `⊆`: an implemented action is a best response, so it is not 1.
- `⊇`: `α = 0` gives utilities `(0, −1/2)`, so 0 is the unique best response; IR holds.

Hence `Ncurved = ({0} : Set (Fin 2)).ncard = 1` (`Set.ncard_singleton`).

### Refutation

Take `e := fun _ => 0`. Then `IsCurvedImplEnum S₄ L e`:
- `StrictMonoOn` on `Iio 1 = {0}` holds trivially (`Set.strictMonoOn_singleton`, after
  `Set.Iio 1 = {0}` in `ℕ`);
- `e '' Iio 1 = {0}`.

The first conjunct at `a = 1` says `W_1 = 13/2 ≤ W_{e 0} = W_0 = 1`, which is false. (The `OPT`
conjunct fails too: `OPT ≥ 13/2`, see `PortTheorem2.md`.)

### Lean route

1. Build the shared module `CurvedContracts/Witnesses/S4Model.lean`, modeled on `PM` in
   `audit/lean/C_C_RefuteP.lean`:
   ```lean
   noncomputable def S4 : Model (Fin 2) (Fin 3) where
     law i := if i = 0 then mix (15/16) (by norm_num) (by norm_num)
         (StdSimplex.single 0) (StdSimplex.single 2) else StdSimplex.single 1
     cost := ![0, 1/2]
     cost_nonneg := by intro a; fin_cases a <;> norm_num
     reward := ![0, 7, 16]
   lemma pay_S4 (w : Fin 3 → ℝ) :
       S4.payment w 0 = 15/16 * w 0 + 1/16 * w 2 ∧ S4.payment w 1 = w 1
   lemma expReward_S4 : expReward S4 0 = 1 ∧ expReward S4 1 = 7
   lemma S4_setting : IsSetting S4
   lemma expTransfer_S4_log2 :
       expTransfer S4 (Real.log 2) 0 = 65535/16 / Real.log 2 ∧
       expTransfer S4 (Real.log 2) 1 = 127 / Real.log 2
   lemma not_bestResponse_S4 {α : ℝ} (hα : 0 ≤ α) :
       ¬ S4.BestResponse (curvedWage S4 α (Real.log 2)) 1
   lemma curvedImpl_S4 : curvedImpl S4 (Real.log 2) = {0}
   ```
   The values of `Φ` follow from `curvedTransform_log_natCast` (`φ_{log 2}(n) = (2^n − 1)/log 2`;
   DefinitionTests, or the local `exp_log_two_mul'` of the audit file).
2. Refute: specialize the claim at `S4`, `S4_setting`, `Real.log 2`, `e := fun _ => 0`; rewrite
   `Ncurved S4 _ = 1`; then `(h.1 1)` together with `welfare` values gives `13/2 ≤ 1`, and
   `norm_num` closes the goal.

### Dependencies

- Stage C claims: none.
- Existing Lean: the pattern of `audit/lean/C_C_RefuteP.lean` (model via `mix`, payments,
  `IsSetting`).
- DefinitionTests (optional): `curvedTransform_log_natCast`, `agentUtility_curvedWage`.

### Missing preliminaries

The shared S₄ witness module above. It is also used by `PortTheorem2`, `PortTheorem2Welfare` and
`PortTheorem4`.

### Difficulty

Easy, about 80 lines, mostly the witness module.
