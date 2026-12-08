# Blueprint: `PortOptimalLinearExists` (port of DRT §4, "an optimal linear contract is well defined")

Lean file: `CurvedContracts/Results/PortOptimalLinearExists.lean`. Source: DRT §4, after Thm 1;
PORTING #22 (G1). Stage B original: `optimalLinear_exists` in
`LinearContractTheory/Results/Theorem1.lean`. The Stage B proof uses `linearShare_le_one_wlog`
(`ALG` is attained) and `payoff_linearContract_congr`, which is the content of Cor 4.

## `port_optimalLinear_exists_a` (reading A: only `R` known)

### Statement

Take DRT's ambiguity set and a fixed curvature `λ`. Some `α ≥ 0` gives a curved contract of
curvature `λ` that is optimal (among curved contracts of curvature `λ`) under **every**
compatible `F`.

```lean
def port_optimalLinear_exists_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ), S.IsAmbiguous →
    ∃ α, S.IsOptimalCurved lam α
```

Here `S.IsOptimalCurved lam α := 0 ≤ α ∧ ∀ F, S.Compatible F → ∀ β ≥ 0, payoff_F (cw β) ≤ payoff_F (cw α)`.

### Expected verdict: **false**

Sources:
- The `-- EXPECTED FALSE` comment gives two exact witnesses: auditor C's RA at `λ = 1`, and auditor E's at `λ = log 4`.
- PORTING #22(A): likely false (RA).
- Auditor C, round 1: **F**, exact certificate.
- Auditor E, round 1: exact witness; rechecked in round 2.

All sources agree. DRT's argument goes through Cor 4, whose literal port `port_corollary4_b` is
false.

### Witness E (recommended; rational once `L₄ := log 4` is factored out)

**The setting.** `S : AmbiguousSetting (Fin 2) (Fin 3)` with
- `reward = ![0, 1, 2]`;
- `cost = ![0, 1/10]`;
- `expReward = ![1/2, 1]`.

Take `λ = L₄ = log 4`. Then `φ_{L₄}(x) = (4^x − 1)/L₄ = (0, 3, 15)/L₄`
(`curvedTransform_log_natCast` / `phi_log 4`).

**Two compatible families.**
- `F^A`: `F^A 0 = mix (1/4) (single 2) (single 0)`, that is `(3/4, 0, 1/4)`; `F^A 1 = single 1`.
- `F^B`: `F^B 0 = mix (1/2) (single 0) (single 1)`, that is `(1/2, 1/2, 0)`; `F^B 1 = single 1`.

Both are compatible: the means are `1/2` and `1`.

**`IsAmbiguous S`.**
- `card (Fin 3) = 3`.
- Rewards are `≥ 0` and injective.
- `F^A` is compatible.
- A1: `R = (1/2, 1)` is injective, and `R₀ < R₁ → c₀ < c₁`.
- A2: `W = (1/2, 9/10)`, unique maximizer.
- A3: `c₀ = 0`.
- A4: `x = 0` occurs.

**Under `F^A`.** `Φ^A = (15/4, 3)/L₄`. Since `Φ^A₀ > Φ^A₁` and `c₀ < c₁`, for every `β ≥ 0`
action 0 is the **unique** best response:
`β·15/(4L₄) > β·3/L₄ − 1/10` (the difference is `3β/(4L₄) + 1/10 > 0`).
IR holds. So `payoff_A(cw β) = 1/2 − β·15/(4L₄)`.

**Under `F^B`.**
- At `β = L₄/15`, `Φ^B = (3/2, 3)/L₄`:
  - payments are `(1/10, 1/5)`;
  - utilities are `(1/10, 1/10)`, a tie;
  - profits are `(2/5, 4/5)`, so action 1 is implemented;
  - `payoff_B(cw (L₄/15)) = 4/5`.
- At `β = 0` the contract `cw 0` is the zero contract:
  - utilities are `(0, −1/10)`;
  - action 0 is implemented;
  - `payoff_B(cw 0) = 1/2`.

**Refutation.**
1. Suppose `α` satisfies `IsOptimalCurved L₄ α`.
2. From `hopt.2 F^A hA 0 le_rfl`: `1/2 ≤ 1/2 − α·15/(4L₄)`. Hence `α ≤ 0`, so `α = 0`.
3. From `hopt.2 F^B hB (L₄/15) (by positivity)`: `4/5 ≤ payoff_B(cw 0) = 1/2`. Contradiction.

All numbers were checked in exact arithmetic (`bp/bpD/check.py`; auditors C and E).

### Alternative witness RA (auditor C, `λ = 1`)

**The setting.**
- `x = (0, 1, 2)`.
- Action `z`: mean `1/2`, cost `0`.
- Action `i*`: mean `3/2`, cost `1/2`.

**Two compatible families.**
- `F1`: `z = (3/4, 0, 1/4)`, `i* = (1/4, 0, 3/4)`.
- `F3`: `z = (1/2, 1/2, 0)`, same `i*`.

**Optimal shares.**

| Family | Unique optimal share | Payoff |
|---|---|---|
| `F1` | `1/(e² − 1)` | `3/4` |
| `F3` | `2/((e − 1)(3e + 1))` | `3e/(3e + 1)` |

The two optima coincide only if `e = 1`.

This witness needs `e`-arithmetic and uniqueness arguments, so it is not recommended for Lean.

### Lean route (witness E)

**Shared module.** Put the instance in a shared witness module, for example
`CurvedContracts/Witnesses/AmbiguousE.lean`, since `PortTheorem1` reuses it. Contents:
- `eAmb`, `eLawA`, `eLawB`;
- `isAmbiguous_eAmb`, `compatible_eLawA`, `compatible_eLawB`;
- `payoff_eLawA_curved (β ≥ 0) : payoff (eAmb.toModel eLawA) (eAmb.curvedContract β L₄) = 1/2 − β * (15/4) / L₄`;
- `payoff_eLawB_curved_share : … (L₄/15) … = 4/5`;
- `payoff_eLawB_curved_zero : … 0 … = 1/2`.

**Implementation lemmas.**
- Prove each implementation with `Implements`, `Model.Selected` and IR. Alternatively use `implements_curvedWage_iff_onUpperEnvelopeWelfare` (DefinitionTests / proposed Prelims) with explicit `Φ`.
- Then `payoff_eq`.

**Payment computation.**
- `payment (cw β λ) a = β · Φ_a`, by `payment_curvedWage`.
- `Φ_a = expectedUtility (φ ∘ x) (F a)`, computed with `expectedUtility_mix` and `expectedUtility_single`.

## `port_optimalLinear_exists_b` (reading B: `R` and `T = Φ(λ)` known)

### Statement

```lean
def port_optimalLinear_exists_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (S : AmbiguousSetting A O) (lam : ℝ) (T : A → ℝ),
    S.IsAmbiguousAt lam T → ∃ α, S.IsOptimalCurvedAt lam T α
```

### Expected verdict: **true**

Sources:
- File docstring: true.
- PORTING #22(B): likely true ("the payoff depends only on `(R, T, c)` (`payoff_congr`), and `CURλ` is attained").
- Auditor C, round 1: T.

All sources agree.

### Proof

1. Fix `F₀` with `CompatibleAt lam T F₀`; it exists by `IsAmbiguousAt`. `S.toModel F₀` is a setting by `isSetting_toModel`, which only needs `Compatible`.
2. **`CURat` is attained** on `S.toModel F₀`: some `α ≥ 0` has `payoff(cw β) ≤ payoff(cw α)` for all `β ≥ 0`. This is the shared prelim `exists_isGreatest_payoff_curvedWage` below.
3. Take any `F` with `CompatibleAt lam T F` and any `β ≥ 0`. The curved payoff is the same under `F` and `F₀`, because costs, expected rewards and expected payments all agree:
   - costs are the same;
   - expected rewards are both `S.expReward`;
   - expected payments are `β·T_a` in both cases (by `payoff_congr`).

   So `payoff_F(cw β) = payoff_{F₀}(cw β) ≤ payoff_{F₀}(cw α) = payoff_F(cw α)`.

**Proof of step 2 (`exists_isGreatest_payoff_curvedWage`).** It only needs nonnegative rewards
and A3. It adapts atlas `exists_optimal_bounded_share` from `[0, 1]` to `[0, K]`.

1. Let `K := ∑_a R_a/Φ_a`. With `x/0 = 0`, this is `≥ R_b/Φ_b` for each `b`.
2. **Shares `β > K`.** Let `b` be the implemented action. Then `payoff = R_b − βΦ_b ≤ 0`:
   - if `Φ_b = 0`, then `R_b = 0` (`expTransfer_eq_zero_iff`);
   - otherwise `β > R_b/Φ_b`.
3. **Shares in `[0, K]`.** Each feasible set `{α ∈ [0, K] | a is a best response}` is compact, and `v_a(α) = R_a − αΦ_a` is continuous. So the finite union of images has a greatest element `v_{a*}(α*)`.
4. The action implemented at `α*` has profit `≥ v_{a*}(α*)`, by `Selected`, since `a*` is a best response at `α*`.
5. Hence `payoff(cw α*)` dominates every `β ∈ [0, K]`. It also dominates every `β > K`, because `payoff(cw α*) ≥ v_z(0) = R_z ≥ 0`.

### Transformed-model reuse

**Stage B `optimalLinear_exists` on `G_λ` does not apply.**
- Its compatibility notion is "same `expReward G_λ = T`". `S` has no `G_λ` counterpart: the transformed setting has rewards `φ_λ(x)`, and `IsAmbiguous` (A1, A2) on `(T, c)` can fail.
- Its optimality is for `payoff G_λ`, whose revenue is `T`, not `R`.

**The plan copies Stage B's two-step structure.**
1. Attainment. Stage B uses `linearShare_le_one_wlog`. Its curved port `port_linearShare_le_one_wlog_a` is **false** (the optimum can have `α > 1`), so it is replaced by the uncapped attainment lemma.
2. Independence of `F`. Stage B uses `payoff_linearContract_congr`. It is replaced by `payoff_curvedContract_congrAt`, the Cor 4(a) mechanism with `T` known.

**Atlas `exists_optimal_bounded_share` cannot be applied to a model either.** Its profit uses the model's own reward both as revenue and as slope. Hence the copied proof.

### Lean route (compiled in scratch ✓, `bp/bpD/Prelim3.lean`, including the attainment lemma)

```lean
theorem payment_curvedContract_of_compatibleAt {lam : ℝ} {T : A → ℝ}
    {F : A → StdSimplex ℝ O} (hF : S.CompatibleAt lam T F) (α : ℝ) (a : A) :
    (S.toModel F).payment (S.curvedContract α lam) a = α * T a := by
  rw [show S.curvedContract α lam = curvedWage (S.toModel F) α lam from rfl, payment_curvedWage]
  exact congrArg (α * ·) (hF.2 a)

theorem payoff_curvedContract_congrAt {lam : ℝ} {T : A → ℝ} {F G : A → StdSimplex ℝ O}
    (hF : S.CompatibleAt lam T F) (hG : S.CompatibleAt lam T G) (α : ℝ) :
    payoff (S.toModel F) (S.curvedContract α lam) = payoff (S.toModel G) (S.curvedContract α lam) :=
  payoff_congr (M := S.toModel F) (M' := S.toModel G) (fun _ => rfl)
    (fun b => (hF.1 b).trans (hG.1 b).symm)
    (fun b => (payment_curvedContract_of_compatibleAt hF α b).trans
      (payment_curvedContract_of_compatibleAt hG α b).symm)

theorem port_optimalLinear_exists_b_verdict : port_optimalLinear_exists_b := by
  intro A O _ _ S lam T hS
  obtain ⟨hSa, F₀, hF₀⟩ := hS
  have hset := AmbiguousSetting.isSetting_toModel hSa hF₀.1
  obtain ⟨α, hα, hmax⟩ := exists_isGreatest_payoff_curvedWage hset.1 hset.hasZeroCostAction lam
  refine ⟨α, hα, fun F hF β hβ => ?_⟩
  rw [payoff_curvedContract_congrAt hF hF₀, payoff_curvedContract_congrAt hF hF₀ α]
  exact hmax β hβ
```

The attainment lemma, compiled. `R`, `Φ` and `K` are local `set`s.

```lean
theorem exists_isGreatest_payoff_curvedWage [Finite A] (hr : ∀ j, 0 ≤ M.reward j)
    (hz : HasZeroCostAction M.cost) (lam : ℝ) :
    ∃ α, 0 ≤ α ∧ ∀ β, 0 ≤ β → payoff M (curvedWage M β lam) ≤ payoff M (curvedWage M α lam)
```

The full proof, about 60 lines, is in `/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpD/Prelim3.lean`. Its structure:
1. Copy the compactness block of atlas `exists_optimal_bounded_share`, with:
   - `Set.Icc 0 K` in place of `Set.Icc 0 1`;
   - `u a α := α * Φ a - M.cost a`;
   - `v a α := R a - α * Φ a`.
2. `obtain ⟨p, hp, hmax⟩ := hc'.exists_isGreatest hne`.
3. The implemented action `y` at the maximizer satisfies `v a α ≤ profit y`, by `hy.1.2 a ha`.
4. For `β ≤ K`, use `hmax`. For `β > K`, use `payoff ≤ 0 ≤ v z 0 ≤ payoff(cw α)`, case-splitting `Φ_b = 0` (`DefinitionTests.expTransfer_eq_zero_iff`) or `Φ_b > 0` (`div_le_iff₀`, `nlinarith`).

### Dependencies (file)

- **Stage C claims.**
  - (b) needs the attainment lemma. The same lemma is the core of `port_optimalContract_exists_a` (`PortOptimalContractExists.lean`, another writer's file), and it gives `CURat M lam = payoff (cw α lam)`. **Schedule:** prove `exists_isGreatest_payoff_curvedWage` once in the shared Prelims, before either file.
  - (a) is independent. Witness E is shared with `port_theorem1_a`.
- **Stage B.**
  - `payoff_congr`, `isSetting_toModel`, `exists_implements`, `payoff_eq`, `expReward_nonneg` (Prelims and Definition).
  - For (a) only: `payoff_linearContract_congr`.
- **atlas.**
  - `Model.Selected`.
  - For (a): `mix`, `expectedUtility_mix`, `expectedUtility_single`.
- **DefinitionTests.** `expTransfer_nonneg`, `expTransfer_eq_zero_iff`, `curvedTransform_nonneg`, `payment_curvedWage`, `phi_log`.
- **Mathlib.** `IsCompact.exists_isGreatest`, `isCompact_Icc`, `isClosed_iInter`, `isClosed_le`, `isCompact_iUnion`, `IsCompact.image`.

### Missing preliminaries

- `exists_isGreatest_payoff_curvedWage` ✓. A corollary to add: `CURat_eq_payoff : ∃ α ≥ 0, payoff M (cw α lam) = CURat M lam`, via `IsGreatest.csSup_eq`.
- `payment_curvedContract_of_compatibleAt` ✓ and `payoff_curvedContract_congrAt` ✓.
- `expTransfer_eq_zero_iff`, `expTransfer_nonneg` ✓ (DefinitionTests; move to Prelims).

### Difficulty

- (a): medium. The work is the E instance: `IsAmbiguous`, two families, and three payoff computations, about 120 lines. It is shared with `PortTheorem1`.
- (b): easy once the attainment lemma is in Prelims (all compiled).
