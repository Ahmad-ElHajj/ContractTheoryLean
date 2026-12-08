# Blueprint: `PortProposition6` (port of DRT Proposition 6)

Lean file: `CurvedContracts/Results/PortProposition6.lean`. Source: DRT Prop 6; PORTING #45 (G2). Also
contains the variant `port_proposition6_a_strict` (fix pass 2). Stage B original: `proposition6` in
`LinearContractTheory/Results/Proposition6.lean`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_proposition6_a` | **false** | witness T: `CUR ≤ 3/5 < 13/20 ≤ OPT` | easy, given the T module |
| `port_proposition6_a_strict` | **true** | C's self-contained argument: weak Lemma 7 for the CDFP action, top-limit approximation with the binding constraint, CDFP + Abel for the costlier actions | medium-hard |
| `port_proposition6_b` | **false** | witness X2: no optimal curved contract | easy, given `PortExample2` |

## `port_proposition6_a`

### Statement

Under MLRP, if some action satisfying CDFP is implemented by an optimal contract, then `CUR = OPT`.

```lean
def port_proposition6_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment (witness T: CDFP is automatic for two actions;
  `CUR = 3/5 < 13/20 = OPT`);
- PORTING #45(a);
- C_round2's engine reproduces T (`0.65` vs `0.6`).

All sources agree.

### Refutation

Witness T (`PortLemma7.md`): `x = (0, 1, 1)`; `F_0 = (1/2, 1/4, 1/4)`, `F_1 = (1/4, 1/4, 1/2)`;
`c = (0, 1/20)`. It satisfies `IsOrderedSetting` and `MLRP`.

**The hypothesis `∃ a t, CDFP a ∧ optimal ∧ Implements`.** Stage B `optimalContract_exists` (with
`IsSetting` = `hM.1`) gives `a`, `t` with `Implements t a ∧ IsOptimalContract t`. Then `CDFP T a`
holds for every `a`, by the two-action lemma below. So no explicit `OPT` is needed.

**Contradiction.** `CUR ≤ 3/5` (`CUR_T_le`) and `13/20 ≤ OPT` (`OPT_T_ge`), so `CUR ≠ OPT`.

**Two-action CDFP lemma (new).** In a model with two actions of distinct costs, every action
satisfies CDFP. Suppose `c_a = θc_{a'} + (1−θ)c_{a''}` with `θ ∈ [0, 1]`.
- If `a' = a''`: then `c_a = c_{a'}`, so `a = a'` by injectivity, and the mixture is `F_a`.
- If `a' ≠ a''`: one of them is `a`. If `a' = a`, then `(1−θ)(c_a − c_{a''}) = 0`, so `θ = 1`. If
  `a'' = a`, then `θ = 0`. Either way the mixture is `F_a`.

`FirstOrderDominates f f` holds by `le_refl`.

```lean
theorem cdfp_of_fin_two [Fintype O] [LinearOrder O] {M : Model (Fin 2) O}
    (hc : M.cost 0 ≠ M.cost 1) (a : Fin 2) : CDFP M a
```

Generalize to any `A` with `Fintype.card A = 2` if convenient.

### Dependencies

- The T module (`PortLemma7.md`).
- Stage B `optimalContract_exists`.
- The new lemma `cdfp_of_fin_two`.
- Stage C claims: none.

### Difficulty

Easy (about 40 lines on top of the T module).

## `port_proposition6_a_strict`

### Statement

As `port_proposition6_a`, plus `StrictMono M.reward`.

```lean
def port_proposition6_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M
```

### Expected verdict: **true**

Sources:
- the docstring: "true (likely)";
- C_round2 §4: a self-contained sketch, and 15,503 instances with worst gap `5e-13`;
- D_round2: a sketch via DRT's Prop 6 with the knife-edge discussion;
- E_round2: true; 1,326 settings with no gap.

All sources agree. I followed C's sketch, made it fully explicit below, and filled two gaps: the
positivity of `F_{a,ℓ}` and the case `c_a = 0`.

### Proof

Let `a`, `t*` be given: `CDFP a`, `t*` optimal (LL, `payoff t* = OPT`), and `Implements t* a`. So
`OPT = R_a − payment t* a` (`payoff_eq`). `CUR ≤ OPT` always (`CUR_le_OPT`), so it suffices to show
`CUR ≥ OPT − η` for every `η > 0`. Let `ℓ` be the top outcome.

**Case `c_a = 0`.** Costs are injective, so `a = z`.
- `OPT = R_z − payment t* z ≤ R_z`.
- The zero contract `cw 0 λ` has `z` as a best response (all utilities are `−c_b ≤ 0`).
- So `CUR ≥ payoff(cw 0 λ) ≥ profit_z = R_z`, by Prelims `profit_le_payoff`.

**Case `c_a > 0`.** Let `Lw := {b | c_b < c_a}` (it contains `z`) and `Up := {b | c_b > c_a}`.
1. **`F_{a,ℓ} > 0`.** Reachability gives `a₀` with `F_{a₀,ℓ} > 0`.
   - `a₀ = a`: done.
   - `c_{a₀} < c_a`: use `Lemma7.weights_top_pos (hmlrp a₀ a _)`.
   - `c_{a₀} > c_a`: apply CDFP(a) to the pair `(z, a₀)` with `θ := 1 − c_a/c_{a₀} ∈ (0, 1)`, so
     that `c_a = θ·0 + (1−θ)c_{a₀}`. Then
     `F_{a,ℓ} ≥ θF_{z,ℓ} + (1−θ)F_{a₀,ℓ} > 0` (`Lemma7.le_of_firstOrderDominates_top`).
2. **Top-mass gap** for `b ∈ Lw`: `F_{b,ℓ} < F_{a,ℓ}`. Use `weights_top_lt` ✓ with
   `hmlrp b a`; the laws differ since `R_b < R_a`.
3. **Unique positive top reward.** `x_j < x_ℓ` for `j ≠ ℓ` (`StrictMono`). `x_ℓ > 0`, since
   `F_{z,ℓ} < F_{a,ℓ} ≤ 1` forces some `j ≠ ℓ`.
4. **Dual bound.** `Lemma7.exists_topOnly_lowerIC`, with `himpl := t*` (`a` is a best response at
   `t*`), gives `v ≥ 0` such that:
   - (IC) `(c_a − c_b) ≤ v(F_{a,ℓ} − F_{b,ℓ})` for `b ∈ Lw`;
   - (min) `V := F_{a,ℓ}v ≤ payment t* a`.

   So `OPT ≤ R_a − V`.
5. **Large `λ`.** Let `ψ_b(λ) := λe^{−λx_ℓ}Φ_b(λ) → F_{b,ℓ}` (`tendsto_scaled_expTransfer` ✓).
   Eventually (finitely many `b`, `eventually_all`), for every `b ∈ Lw`:
   - `ψ_a > ψ_b`;
   - `(c_a − c_b)ψ_a/(ψ_a − ψ_b) < V + η`, since the limit is
     `(c_a − c_b)F_{a,ℓ}/(F_{a,ℓ} − F_{b,ℓ}) ≤ V` by (IC);
   - `λ > 0`.

   Fix such a `λ`.
6. **Binding share.** Choose `b* ∈ Lw` maximizing `r(b) := (c_a − c_b)/(ψ_a − ψ_b)`
   (`Finset.exists_max_image`). Put `s := r(b*)` and `α := s·λe^{−λx_ℓ} ≥ 0`, so that
   `αΦ_b = sψ_b`.
7. **`a` is a best response to `cw α λ`.**
   - *Against `b ∈ Lw`:* `s(ψ_a − ψ_b) ≥ r(b)(ψ_a − ψ_b) = c_a − c_b`.
   - *Against `b' ∈ Up` with `ψ_{b'} ≤ ψ_a`:* `s(ψ_{b'} − ψ_a) ≤ 0 < c_{b'} − c_a`.
   - *Against `b' ∈ Up` with `ψ_{b'} > ψ_a`:* take `θ := (c_{b'} − c_a)/(c_{b'} − c_{b*}) ∈ (0, 1)`,
     so that `c_a = θc_{b*} + (1−θ)c_{b'}`. CDFP(a) gives that `F_a` first-order dominates
     `θF_{b*} + (1−θ)F_{b'}`. The function `j ↦ λe^{−λx_ℓ}φ_λ(x_j)` is `≥ 0` and monotone in `j`
     (`StrictMono reward` and `curvedTransform_strictMono`). So Abel summation
     (`Proposition3.sum_mul_le_of_firstOrderDominates`, Stage B) gives
     `ψ_a ≥ θψ_{b*} + (1−θ)ψ_{b'}`. Hence
     `(1−θ)s(ψ_{b'} − ψ_a) ≤ θs(ψ_a − ψ_{b*}) = θ(c_a − c_{b*}) = (1−θ)(c_{b'} − c_a)`.
     Divide by `1 − θ > 0`.
8. **Payoff.** `CUR ≥ payoff(cw α λ) ≥ profit_a = R_a − sψ_a` (Prelims `profit_le_payoff`).
   And `sψ_a = (c_a − c_{b*})ψ_a/(ψ_a − ψ_{b*}) < V + η`. So `CUR > R_a − V − η ≥ OPT − η`.

**Why not reuse `exists_bestResponse_curvedWage_payment_eq`.** That lemma needs the gap against
*every* rival, but costlier actions can have more top mass. So step 7's costlier case is new. Steps
1–5 reuse the shared lemmas.

### Lean route

About 200 lines. Steps 1–5 follow the verified scratch code of `MlrpGap`/`port_lemma7_a_strict`
(`MlrpGap.md` appendix). Steps 6–7 are new.
- Rewrite `ψ_b` as a sum: `ψ_b = ∑ j, F_{b,j}·(λe^{−λx_ℓ}φ_λ(x_j))`. This is
  `expTransfer = M.payment …`, an `expectedUtility`, so the sum form is `∑ j, w_j * f j`. Then
  `Proposition3.sum_mul_le_of_firstOrderDominates` applies with `f := F_a.weights`,
  `g := θF_{b*} + (1−θ)F_{b'}` and `t_j := λe^{−λx_ℓ}φ_λ(x_j)`.
- CDFP's mixture is `fun o => θ * F_{a'} o + (1−θ) * F_{a''} o`. Split the sum with
  `Finset.sum_add_distrib` and `Finset.mul_sum`.

### Dependencies

- **Stage B:** `Lemma7.exists_topOnly_lowerIC`, `Lemma7.weights_top_pos`,
  `Lemma7.le_of_firstOrderDominates_top`, `Lemma7.eq_of_weights_top_eq`,
  `Proposition3.sum_mul_le_of_firstOrderDominates`, `NoDominatedActions.*`; Prelims
  `profit_le_payoff`, `payoff_eq`.
- **DefinitionTests:** `CUR_le_OPT`, `payoff_le_CUR`, `limitedLiability_curvedWage`,
  `profit_curvedWage`, `agentUtility_curvedWage`, `curvedTransform_strictMono`,
  `curvedTransform_nonneg`.
- **Shared lemmas ✓:** `tendsto_scaled_expTransfer`, `weights_top_lt` (`MlrpGap.md` appendix).
- **Stage C claims:** none. Stage B `proposition6` is **not** needed: C's argument is
  self-contained.

### Missing preliminaries

```lean
/-- `ψ_b = ∑ j F_{b,j} g_j` with `g` monotone and nonnegative. -/
theorem scaled_expTransfer_eq_sum [Fintype O] (M : Model A O) (l x : ℝ) (b : A) :
    l * Real.exp (-(l * x)) * expTransfer M l b =
      ∑ j, (M.law b).weights j * (l * Real.exp (-(l * x)) * curvedTransform l (M.reward j))
```

### Difficulty

Medium-hard (about 200 lines). Risks:
- the bookkeeping of the max over `Lw` at a fixed `λ`;
- the Abel step's sum manipulations.

There is no mathematical risk: three auditors and about 15k numerical instances agree.

## `port_proposition6_b`

### Statement

Under MLRP and the CDFP hypothesis, some curved contract (`α ≥ 0`) is optimal.

```lean
def port_proposition6_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) →
        ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment (X2); PORTING #45(b). All sources agree.

### Refutation

Witness X2 (`PortExample2.md`):
- `IsOrderedSetting X2M`, `MLRP X2M` (`isOrderedSetting_ex2`, `mlrp_ex2`; or
  `AuditC.X2M_ordered`/`X2M_mlrp`);
- hypothesis: `a := 1`, `t := ![0, 4/3]` (optimal and implements 1 by Stage B `example2`), and
  `CDFP X2M 1` by `cdfp_of_fin_two` (costs `0 ≠ 4/3`).

The conclusion gives a curved contract with `payoff = OPT = 5/3`. That contradicts
`payoff_curvedWage_lt_ex2`.

### Dependencies

- `PortExample2` (exported lemmas, `X2M`);
- Stage B `example2`;
- `cdfp_of_fin_two` (above).

### Difficulty

Easy (about 15 lines).
