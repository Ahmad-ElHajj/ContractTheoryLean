# Blueprint: `PortTheorem7` (port of DRT Theorem 7, App. F.2)

Lean file: `CurvedContracts/Results/PortTheorem7.lean`. Source: DRT Thm 7; PORTING #30 (G1), with the
variant `port_theorem7_a_ge3` (fix pass 2). Stage B original: `theorem7` in
`LinearContractTheory/Results/Theorem7.lean`, with instances `Theorem7.model k hδ hη` (`n = k + 1 ≥ 2`)
and `Theorem7.oneModel` (`n = 1`).

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_theorem7_a` | **false** | `mlrp_gap_upper` at `n = 2`, `ε = 1/2` | easy, given `MlrpGap` |
| `port_theorem7_a_ge3` | **false** | `mlrp_gap_upper` at `n = 3`, `ε = 1/2` | easy, given `MlrpGap` |
| `port_theorem7_b` | true | DRT's App. F.2 instance, rescaled, plus small-curvature bounds and persistence of strict implementation | medium-hard |

## `port_theorem7_a`

### Statement

For every `n > 0` and `ε > 0`, some MLRP setting with `n` actions and **3** outcomes has `0 < CUR`,
`(n − ε)·CUR ≤ OPT` and `NcurvedAny M = n`.

```lean
def port_theorem7_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ NcurvedAny M = n
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment;
- PORTING #30 (CT, `n = 2`);
- E_round2 F10, C_round3, D_round3, and `AuditE3.refutations_of_mlrp_gap_upper` (fourth component,
  kernel-checked).

All sources agree. At `n = 1` the claim holds (`oneModel`), so the refutation uses `n = 2`.

### Refutation

At `n = 2`, `ε = 1/2`: `(3/2)·CUR ≤ OPT ≤ CUR` with `0 < CUR`, a contradiction. In Lean:

```lean
theorem port_theorem7_a_verdict : ¬ port_theorem7_a := by
  intro h
  obtain ⟨M, hM, hpos, hle, -⟩ := h 2 (by norm_num) (1/2) (by norm_num)
  have := mlrp_gap_upper_verdict M hM le_rfl
  norm_num at hle this
  nlinarith
```

**Alternative.** `cor_two_value` plus the action-relabelling bridge (cost-ordered `IsMLRPSetting`
versus index-ordered `IsTP2`), exactly as in `PortTheorem3.md`. Here `m := 2` (outcomes `Fin 3`). Not
recommended.

### Dependencies, difficulty

`mlrp_gap_upper` (`MlrpGap.lean`) and `audit/lean/E_Scratch6.lean`. Easy.

## `port_theorem7_a_ge3`

### Statement

As `port_theorem7_a`, for `3 ≤ n`.

```lean
def port_theorem7_a_ge3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ NcurvedAny M = n
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment; E_round2 (F10); C_round3; D_round3. C_round2's "OPEN" is
superseded (C_round3 §1).

### Refutation

At `n = 3`, `ε = 1/2`: `(5/2)·CUR ≤ OPT ≤ 2·CUR`, a contradiction. This is the second component of
`AuditE3.refutations_of_mlrp_gap_upper`.

### Dependencies, difficulty

As above. Easy, given `MlrpGap`.

## `port_theorem7_b`

### Statement

For every curvature `λ`, every `n > 0` and `ε > 0`, some MLRP setting with `n` actions and 3
outcomes has `0 < CURat λ`, `(n − ε)·CURat λ ≤ OPT`, and all `n` actions in `curvedImpl M λ`.

```lean
def port_theorem7_b : Prop :=
  ∀ lam : ℝ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 3),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ Ncurved M lam = n
```

### Expected verdict: **true**

Sources:
- PORTING #30(b), "likely true (scaling + usc)";
- the docstring note (auditor C, round 1);
- C_round2 S3: `N_λ = n` survives because, in DRT's instance, every action is implemented on a
  nondegenerate α-interval in `[0, 1]`, with the last breakpoint `< 1`.

All sources agree.

### Proof

**`λ = 0`.** Stage B `theorem7` gives the instance: `CURat M 0 = ALG M` (`CURat_zero`) and
`Ncurved M 0 = N M` (`Ncurved_zero`).

**`n = 1`, any `λ`.** Take `M := Theorem7.oneModel` (`IsMLRPSetting` ✓, one action of reward 1,
cost 0). Every curved contract implements the single action, with payoff `1 − αΦ(λ) ≤ 1`, and
`α = 0` gives payoff `1`. So:
- `CURat = 1 > 0`;
- `(1 − ε)·1 ≤ 1 = ALG ≤ OPT` (`ALG_oneModel`, `ALG_le_OPT`);
- `curvedImpl = {0} = univ`, so `Ncurved = 1`.

**`n = k + 1 ≥ 2`, `λ ≠ 0`.** Use the parameters of Stage B `theorem7`'s proof, but with `ε/2`:
`δ := min (1/2) (ε/(4(k+1)))` and `η₀ := min (1/4) (ε/(8(k+1)))`. Let `G := Theorem7.model k hδ hη₀`.
Stage B gives:
- `IsMLRPSetting G` (`isMLRPSetting_model`, which needs `1 ≤ k`);
- `ALG G ≤ 1 + 2η₀` (`ALG_model_le`) and `1 ≤ ALG G` (`one_le_ALG_model`);
- `1 + k(1 − δ) + η₀ ≤ OPT G` (`welfare_top_le_OPT`);
- `N G = k + 1`. Each action `i` is implemented by the share `α_i = 1 − δ^i` (`implements_model`).

Let `M := scaledModel G s hs` for a small `s > 0`, and put `μ := sλ`. Then (scaling API, see
`PortTheorem3.md`):
- `CURat M λ = s·CURat G μ`;
- `OPT M = s·OPT G`;
- `Implements M (cw α λ) a ↔ Implements G (cw α μ) a`, hence `curvedImpl M λ = curvedImpl G μ`;
- `IsMLRPSetting M`.

It remains to find `μ` near `0`, with `μ/λ > 0`, such that:

1. **`CURat G μ ≤ 1 + 2η₀ + ε₁`.** Use the predecessor bound. Let `i` be the implemented action.
   - `i = 0`: `payoff ≤ R_0 = 1`.
   - `i ≥ 1`: IC against `i − 1` gives `payoff ≤ g_i(μ) := R_i − (c_i − c_{i−1})·Φ_i(μ)/(Φ_i(μ) − Φ_{i−1}(μ))`.
   - `g_i` is continuous at `0` (`Φ_b(μ) → R_b` by `tendsto_curvedTransform_zero` ✓ and
     `tendsto_finsetSum`).
   - `g_i(0) = (1 − α_{i−1,i})·R_i`. This is `1` for ladder actions `i < k` (`ladder_step`), and
     `≤ 1 + 2η₀` for the top action `k`. That bound is the algebra in Stage B `ALG_model_le`
     (`hkey`), which uses only IC against the predecessor: redo it for
     `α = α_{k−1,k} = (c_k − c_{k−1})/(R_k + η₀ − R_{k−1})`.
   - So eventually `g_i(μ) < 1 + 2η₀ + ε₁` for all `i`.
2. **`curvedImpl G μ = univ`: strict implementation persists.** For each `i`:
   - At `α_i = 1 − δ^i`, action `i` beats every higher action strictly (`hlt` in the proof of
     `implements_model`) and every lower action weakly (it ties with `i − 1`).
   - At `α'_i := α_i + τ`, for a small `τ > 0` with `α'_i < 1`, every comparison is strict. Against
     lower `m`, the utility gap grows by `τ(R_i − R_m) > 0`. Against higher `m`, the strict gap
     survives a small `τ`, since it is affine in `α`.
   - Utilities `α Φ_b(μ) − c_b` are continuous in `μ`, so for `μ` near `0`, `i` is the **unique**
     best response to `cw α'_i μ`. Hence `M.StrictlyImplements`, so `Selected` (atlas
     `selected_of_strict`), and `Participates` by A3 and LL (`participates_of_zero_cost`). So
     `i ∈ curvedImpl G μ`, with share `α'_i ∈ [0, 1]`.
   - `Filter.eventually_all` covers the finitely many `i`.
   - Then `Ncurved M λ = ncard univ = n`.
3. **`0 < CURat M λ`.** `CURat ≥ payoff(cw 0 λ) = s·R_0 = s > 0`.
4. **The ratio.**
   `(n − ε)·CURat M λ ≤ (n − ε)·s(1 + 2η₀ + ε₁) ≤ s(n − ε/2) ≤ s·(1 + k(1 − δ) + η₀) ≤ OPT M`,
   for `ε₁` small. If `n − ε ≤ 0` it is trivial. The middle inequality is the same arithmetic as
   in `theorem7`, with the `ε/2` parameters.

Pick `μ := sλ` with `s ↓ 0`, from `Tendsto (fun s => s * lam) (𝓝[>] 0) (𝓝 0)`.

**Alternative.** Use main.tex's `rem_readings_units` (scaling) and `prop_usc` + `eq_payment_value`
(usc of `CURat` at `0`) for item 1. Item 2 (persistence of `N_λ = n`) still needs the strict
argument above.

### Dependencies

- **Stage B:**
  - `theorem7`;
  - `Theorem7.model`, `isMLRPSetting_model`, `implements_model`, `ALG_model_le`,
    `one_le_ALG_model`, `welfare_top_le_OPT`, `expReward_model`, `cost_model`, `strictMono_*_model`;
  - `Theorem7.oneModel`, `isMLRPSetting_oneModel`, `ALG_oneModel`;
  - `Theorem3.ladder_step`, `ladder_util_add_gap_le`, `ladder_util_le`;
  - Prelims `exists_implements`, `payoff_eq`.
- **atlas:** `Model.selected_of_strict`, `Model.participates_of_zero_cost`.
- **DefinitionTests:** `CURat_zero`, `Ncurved_zero`, `isLUB_CURat`, `agentUtility_curvedWage`,
  `profit_curvedWage`.
- **Stage C claims:** none on the preferred route.

### Missing preliminaries

- The scaling API (`curvedWage_scaledModel`, `implements_scaledModel_iff`, `CURat_scaledModel`,
  `OPT_scaledModel`, `isMLRPSetting_scaledModel`), as in `PortTheorem3.md`. Add:
  ```lean
  theorem curvedImpl_scaledModel [Fintype O] (M : Model A O) {k : ℝ} (hk : 0 < k) (lam : ℝ) :
      curvedImpl (scaledModel M k hk.le) lam = curvedImpl M (k * lam)
  ```
- Continuity of `Φ` in `λ`:
  ```lean
  theorem tendsto_expTransfer_zero [Fintype O] (M : Model A O) (b : A) :
      Tendsto (fun l => expTransfer M l b) (𝓝 0) (𝓝 (expReward M b))
  ```
  From `tendsto_curvedTransform_zero` ✓ and `tendsto_finsetSum`.
- Persistence of strict implementation:
  ```lean
  theorem eventually_implements_curvedWage_of_strict [Fintype A] [Fintype O] {M : Model A O}
      (hz : HasZeroCostAction M.cost) (hr : ∀ j, 0 ≤ M.reward j) {α : ℝ} (hα : 0 ≤ α) {a : A}
      (h : ∀ b, b ≠ a → α * expReward M b - M.cost b < α * expReward M a - M.cost a) :
      ∀ᶠ μ in 𝓝 0, Implements M (curvedWage M α μ) a
  ```
- The small-curvature payoff bound through a predecessor, generalizing the ladder version of
  `PortTheorem3.md`:
  ```lean
  theorem eventually_payoff_curvedWage_le [Fintype A] [Fintype O] {M : Model A O}
      (hr : ∀ j, 0 ≤ M.reward j) (hz : HasZeroCostAction M.cost) {B : ℝ}
      (pred : A → Option A) (hnone : ∀ a, pred a = none → expReward M a ≤ B)
      (hsome : ∀ a p, pred a = some p → M.cost p < M.cost a ∧ expReward M p < expReward M a ∧
        expReward M a - (M.cost a - M.cost p) * expReward M a /
          (expReward M a - expReward M p) < B) :
      ∀ᶠ μ in 𝓝 0, ∀ α, 0 ≤ α → payoff M (curvedWage M α μ) ≤ B
  ```
  `pred a = some p` is used only through IC against `p`.

### Difficulty

Medium-hard, about 300 lines. Risks:
- the top-action algebra (a copy of `hkey` in `ALG_model_le`);
- the strict-implementation persistence, which needs explicit strict margins at `α'_i`.

There is no mathematical risk: C_round2 checked that every action is implemented on an open
α-interval inside `(0, 1)`.
