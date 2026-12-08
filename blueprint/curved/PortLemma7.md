# Blueprint: `PortLemma7` (port of DRT Lemma 7)

Lean file: `CurvedContracts/Results/PortLemma7.lean`. Source: DRT Lemma 7; PORTING #44 (G2). Also
contains the variant `port_lemma7_a_strict` (fix pass 2). Stage B original: `lemma7` in
`LinearContractTheory/Results/Lemma7.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_lemma7_a` | **false** | witness T (tied top rewards): min-pay `1/10`, curved infimum `3/20` | easy-medium |
| `port_lemma7_a_strict` | **true** | weak Lemma 7 + top-limit approximation; **machine-checked in scratch** ✓ | easy (port) |
| `port_lemma7_b` | **false** | witness X2; **existing proof** `AuditC.port_lemma7_b_false` | easy (port) |

This file also defines **witness T**, shared with `PortProposition6` and `PortProposition8`.

## Witness T (exact; shared)

- Outcomes `x = (0, 1, 1)` (`Fin 3`): `Monotone`, not `StrictMono`.
- Action 0: `(1/2, 1/4, 1/4)`, cost `0`. Action 1: `(1/4, 1/4, 1/2)`, cost `1/20`.
- `R = (1/2, 3/4)`, `W = (1/2, 7/10)`.

`IsOrderedSetting T`:
- rewards `≥ 0`;
- A1: `R_0 < R_1` and `c_0 < c_1`;
- A2: action 1 is the unique welfare maximizer;
- A3: `c_0 = 0`;
- `Monotone reward`;
- every outcome is reachable (action 0 gives positive mass to all three).

`MLRP T`: the only pair is `c_0 < c_1`, which needs `LR(F_1, F_0)`, i.e.
`F_1(j)F_0(j') ≤ F_1(j')F_0(j)` for `j < j'`:
- `(0,1)`: `1/16 ≤ 1/8`;
- `(0,2)`: `1/16 ≤ 1/4`;
- `(1,2)`: `1/16 ≤ 1/8`.

**Facts.**
1. **Curved contracts on T.** `cw α λ = β·(0, 1, 1)` with `β := αφ_λ(1) ≥ 0`, since
   `φ_λ(0) = 0`.
   - Action 1 is a best response iff `(3/4)β − 1/20 ≥ (1/2)β`, iff `β ≥ 1/5`.
   - Its payment is `(3/4)β ≥ 3/20`.
2. **Top-only `(0, 0, s)`.** Action 1 is a best response iff `s/2 − 1/20 ≥ s/4`, iff `s ≥ 1/5`. The
   payment is `s/2`, so the minimum payment for action 1 is `1/10`, at `s = 1/5`.
3. **`OPT ≥ 13/20`.** `t₀ := Pi.single 2 (1/5)` gives utilities `(1/20, 1/20)`, a tie, and profits
   `(9/20, 13/20)`. So `Implements t₀ 1` with payoff `13/20`.
4. **`CUR ≤ 3/5`.**
   - If action 1 is implemented: `β ≥ 1/5`, so the payoff is `3/4 − (3/4)β ≤ 3/5`.
   - If action 0 is implemented: the payoff is `≤ R_0 = 1/2`.

Lean model, with `simplexOfFun` (Prelims) for both laws:

```lean
noncomputable def TModel : Model (Fin 2) (Fin 3) where
  law i := if i = 0 then simplexOfFun ![1/2, 1/4, 1/4] _ _ else simplexOfFun ![1/4, 1/4, 1/2] _ _
  cost := ![0, 1/20]
  cost_nonneg := …
  reward := ![0, 1, 1]
lemma payment_T (t) : TModel.payment t 0 = t 0/2 + t 1/4 + t 2/4 ∧
    TModel.payment t 1 = t 0/4 + t 1/4 + t 2/2
lemma isOrderedSetting_T : IsOrderedSetting TModel
lemma mlrp_T : MLRP TModel
lemma bestResponse_curvedWage_T_one_iff : … ↔ 1/5 ≤ α * curvedTransform lam 1
lemma OPT_T_ge : 13/20 ≤ OPT TModel
lemma CUR_T_le : CUR TModel ≤ 3/5
```

Put these in a shared module, `CurvedContracts/Witnesses/T.lean`.

## `port_lemma7_a`

### Statement

Under MLRP, if the highest-cost action `a` is weakly implementable, then some min-pay contract `t` for
`a` exists, and the infimum of the payments of curved contracts that make `a` a best response with
participation equals `payment t a`.

```lean
def port_lemma7_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ t, M.IsMinPay 0 t a ∧
          sInf {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
            (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
              M.Participates 0 (curvedWage M α lam) a)} = M.payment t a
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment (witness T: min-pay `1/10`, curved infimum `3/20`);
- PORTING #44(a) and §5.2 item 7;
- auditors C and E (round 1).

All sources agree.

### Refutation

Witness T, with `a := 1` (`htop`: `c_0 = 0 ≤ 1/20`). Weak implementability: `Pi.single 2 (1/5)`.
The claim gives `t` with `IsMinPay 0 t 1` and `sInf S = payment t 1`. Then:
1. **`payment t 1 ≤ 1/10`.** Apply `IsMinPay`'s minimality to `v := Pi.single 2 (1/5)`, which is LL,
   a best response, and IR (`U_1 = 1/20 ≥ 0`). Its payment is `1/10`.
2. **`3/20 ≤ sInf S`.**
   - `S` is nonempty: at `λ = 0`, `α = 1/5`, `cw = (0, 1/5, 1/5)` is a best response with IR, and its
     payment is `3/20`.
   - Every element is `(3/4)β` with `β ≥ 1/5` (Fact 1).
   - So `le_csInf` applies.
3. `3/20 ≤ sInf S = payment t 1 ≤ 1/10` is a contradiction.

### Dependencies

- The witness-T module.
- DefinitionTests: `curvedTransform_zero_right`, `payment_curvedWage`.
- Stage C claims: none.

### Difficulty

Easy-medium (about 60 lines on top of the T module).

## `port_lemma7_a_strict`

### Statement

As `port_lemma7_a`, plus `StrictMono M.reward`.

```lean
def port_lemma7_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ t, M.IsMinPay 0 t a ∧
          sInf {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
            (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
              M.Participates 0 (curvedWage M α lam) a)} = M.payment t a
```

### Expected verdict: **true**

Sources:
- the module docstring: "true (likely)";
- C_round2 §4: a proof sketch, and 15,558 instances with worst gap `9.6e-12`;
- D_round2 and E_round2: "true"; E_round3_gap_proof §4 remark: "steps 2 and 3 together are the
  content of `port_lemma7_a_strict`".

All sources agree. **The proof is now machine-checked:**
`BpE.port_lemma7_a_strict_proof : port_lemma7_a_strict` in
`/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpE/Scratch1.lean`. It has no `sorry`, and
its axioms are `propext, Classical.choice, Quot.sound`. The code is reproduced in `MlrpGap.md`'s
appendix.

### Proof

1. Unpack `IsOrderedSetting` into `hr`, `hA1`, `z` (with `c_z = 0`) and `hreach`.
2. Let `ℓ` be the top outcome (`Finite.exists_max id`), so `IsTop ℓ`.
3. By `htop` and cost injectivity, every `b ≠ a` is strictly cheaper.
4. `hpos`: if a cheaper rival exists, then `F_{a,ℓ} > 0` (reachability plus
   `Lemma7.weights_top_pos`).
5. **Weak Lemma 7.** `Lemma7.exists_topOnly_lowerIC` (with `himpl` from weak implementability) gives
   `v ≥ 0` such that:
   - (IC) `Pi.single ℓ v` is IC against every cheaper `b`;
   - (min) `F_{a,ℓ}v ≤ payment t' a` for every LL `t'` that is IC against cheaper actions.

   Put `V := F_{a,ℓ}v`.
6. **The min-pay contract** is `t := Pi.single ℓ v`. It is LL, a best response (IC plus "every `b`
   is cheaper"), and IR (`participates_of_zero_cost`), and it is minimal by (min). Its payment is `V`
   (`Lemma7.payment_single`). This is exactly Stage B `lemma7`'s proof.
7. **Lower bound.** Every `s ∈ S` satisfies `V ≤ s`: curved contracts are LL, and a best response is
   IC against cheaper actions.
8. **Approximation: `V + η` lies in (or above) `S` for every `η > 0`.**
   - *A rival exists.* Use the top-mass gap `weights_top_lt` ✓ (laws differ because `R_b < R_a` by
     A1). `x_j < x_ℓ` for `j ≠ ℓ` by `StrictMono`. `x_ℓ > 0` because some `j ≠ ℓ` exists: a rival
     has `F_{b,ℓ} < 1`. (IC) rearranges to `(c_a − c_b)F_{a,ℓ} ≤ V(F_{a,ℓ} − F_{b,ℓ})`. Then
     `exists_bestResponse_curvedWage_payment_eq` ✓ gives `α > 0` and `λ` with `a` a best response
     and payment exactly `V + η`. IR follows from `participates_of_zero_cost`.
   - *No rival.* Then `a = z`, and `cw 0 0` has payment `0 ≤ V + η`.
9. `sInf S = V`: use `le_csInf` for `≥`, and `csInf_le` with `le_of_forall_pos_lt_add` for `≤`.

### Lean route

Paste `port_lemma7_a_strict_proof` (about 90 lines) together with the shared lemmas
(`weights_top_lt`, `tendsto_scaled_expTransfer`, `exists_bestResponse_curvedWage_payment_eq`). Put
the shared lemmas in `CurvedContracts/Prelims.lean`; see `MlrpGap.md`.

### Dependencies

- **Stage B:** `Lemma7.exists_topOnly_lowerIC`, `Lemma7.weights_top_pos`,
  `Lemma7.eq_of_weights_top_eq`, `Lemma7.mul_le_of_isTop`, `Lemma7.payment_single`,
  `NoDominatedActions.cost_injective`, `.cost_lt_iff`.
- **atlas:** `Model.participates_of_zero_cost`.
- **DefinitionTests:** `limitedLiability_curvedWage`, `payment_curvedWage`,
  `agentUtility_curvedWage`.
- **Stage C claims:** none.
- **Shared with:** `MlrpGap` (same top-limit lemmas).

### Difficulty

Easy: the route is verified; this is a port of about 90 lines plus the shared lemmas.

## `port_lemma7_b`

### Statement

Under MLRP, if the highest-cost action `a` is weakly implementable, some curved contract (`α ≥ 0`) is
a min-pay contract for `a`.

```lean
def port_lemma7_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M → ∀ a : A, (∀ b, M.cost b ≤ M.cost a) →
      M.WeaklyImplementable a →
        ∃ α lam : ℝ, 0 ≤ α ∧ M.IsMinPay 0 (curvedWage M α lam) a
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment (X2: the minimum payment `4/3` is never attained, since curved
  contracts pay `αφ_λ(1) > 0` at `x = 1`);
- PORTING #44(b);
- auditor C: **machine-checked**.

All sources agree.

### Refutation

The proof already exists: `blueprint/curved/audit/lean/C_C_RefuteX2.lean`,
`AuditC.port_lemma7_b_false : ¬ port_lemma7_b`. It is sorry-free, with standard axioms.
- `X2M`: `x = (1, 3)`, point masses, `c = (0, 4/3)`.
- `IsOrderedSetting` (`X2M_ordered`) and `MLRP` (`X2M_mlrp`).
- Weak implementability via `![0, 4/3]`.
- The claim gives `α ≥ 0`, `λ` with `IsMinPay`. BR against 0 gives `αφ(3) − 4/3 ≥ αφ(1)`, and
  minimality against `![0, 4/3]` gives `αφ(3) ≤ 4/3`. With `φ(1) > 0` this is a contradiction
  (`nlinarith`).

Port it: switch `CurvedContracts.Showcase` to `Definition` (same names), and use `¬ port_lemma7_b` as
the verdict type. If `PortExample2` exports `X2M`, reuse it.

### Dependencies

`audit/lean/C_C_RefuteX2.lean` (self-contained).

### Difficulty

Easy (port of about 70 lines).
