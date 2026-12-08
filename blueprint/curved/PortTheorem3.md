# Blueprint: `PortTheorem3` (port of DRT Theorem 3)

Lean file: `CurvedContracts/Results/PortTheorem3.lean`. Source: DRT Thm 3; PORTING #29 (G1). Also
contains the variant `port_theorem3_a_ge3` (fix pass 2).
Stage B original: `theorem3` in `LinearContractTheory/Results/Theorem3.lean`, whose instance is
`Theorem3.ladderModel`.

| Claim | Verdict | Route | Difficulty |
|---|---|---|---|
| `port_theorem3_a` | **false** | `mlrp_gap_upper` at `n = 2`, `ε = 1/2` (kernel-checked implication) | easy, given `MlrpGap` |
| `port_theorem3_a_ge3` | **false** | `mlrp_gap_upper` at `n = 3`, `ε = 1/2` (kernel-checked implication) | easy, given `MlrpGap` |
| `port_theorem3_b` | true | DRT ladder, rescaled, plus a small-curvature bound | medium |

## `port_theorem3_a`

### Statement

For every `n > 0` and `ε > 0`, some MLRP setting with `n` actions and `n` outcomes has `0 < CUR`,
`(n − ε)·CUR ≤ OPT` and `MON = OPT`.

```lean
def port_theorem3_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ MON M = OPT M
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment: at `n = 2`, `ε = 1/2`, through main.tex Cor 28 (`cor_two_value`),
  and also at every `n ≥ 2` by `mlrp_gap_upper`;
- PORTING #29: false at `n = 2` (CT);
- auditors C and E (round 1);
- E_round3 and C_round3: `mlrp_gap_upper` refutes it at every `n ≥ 2`.

All sources agree. At `n = 1` the claim is true (`CUR = OPT = R`), so the refutation must use
`n ≥ 2`.

### Refutation

Instantiate at `n = 2`, `ε = 1/2`. This gives `M` with `IsMLRPSetting M`, `0 < CUR`, and
`(3/2)·CUR ≤ OPT`. `mlrp_gap_upper M hM (le_refl 2)` gives `OPT ≤ (2 − 1)·CUR = CUR`. Hence
`(3/2)·CUR ≤ CUR` with `CUR > 0`, a contradiction.

**Lean.** This is `AuditE3.refutations_of_mlrp_gap_upper`, third component
(`audit/lean/E_Scratch6.lean`, kernel-checked against the Showcase). Port it with
`hb := mlrp_gap_upper_verdict`:

```lean
theorem port_theorem3_a_verdict : ¬ port_theorem3_a := by
  intro h
  obtain ⟨M, hM, hpos, hle, -⟩ := h 2 (by norm_num) (1/2) (by norm_num)
  have := mlrp_gap_upper_verdict M hM le_rfl
  norm_num at hle this
  nlinarith
```

Import `CurvedContracts.Results.MlrpGap`.

**Alternative, without `MlrpGap` (not recommended): `cor_two_value` (CorTwo.lean).** It needs the
relabelling that auditor D raised (D_round2, S2):
- `IsMLRPSetting` is cost-ordered: MLR of `F_{a'}` over `F_a` whenever `c_a < c_{a'}`.
- `cor_two_value` assumes the index-ordered `IsTP2 M`, `M.cost 0 = 0`, `0 < M.cost 1` and
  `0 < (M.law 1).weights (Fin.last 1)`.

The bridge:
1. If `M.cost 0 ≠ 0`, then `M.cost 1 = 0` (A3). Swap the two actions: let
   `M' = ⟨M.law ∘ swap, M.cost ∘ swap, …⟩`.
2. `OPT M' = OPT M` and `CUR M' = CUR M`, by `payoff_congr_equiv` (Prelims) applied to every
   contract.
3. `IsSetting M'`: A1 and A2 are invariant under a bijection.
4. With `c'_0 = 0 < c'_1` (injective costs), cost-ordered MLRP gives MLR of `F'_1` over `F'_0`. That
   is `IsTP2 M'` by `DefinitionTests.isTP2_iff`.
5. `0 < F'_{1,last}`: reachability plus `Lemma7.weights_top_pos`.
6. `Fin 2 = Fin (1 + 1)` definitionally, so `m := 1`.

Then `CUR = OPT`, and `(3/2)·CUR ≤ CUR` contradicts `CUR > 0`. This route makes `PortTheorem3`
depend on `CorTwo`, whose proof needs the same `λ → ∞` limit as `MlrpGap`. Prefer `MlrpGap`.

### Dependencies

- `mlrp_gap_upper` (`MlrpGap.lean`; route fully verified in scratch, see `MlrpGap.md`).
- Existing Lean: `audit/lean/E_Scratch6.lean`.

### Difficulty

Easy (5 lines), once `MlrpGap` is proved.

## `port_theorem3_a_ge3`

### Statement

As `port_theorem3_a`, for `n ≥ 3` only.

```lean
def port_theorem3_a_ge3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ MON M = OPT M
```

### Expected verdict: **false**

Sources:
- the `-- EXPECTED FALSE` comment and the module docstring: false by `mlrp_gap_upper`;
- E_round2 (F9), C_round3 and D_round3: false given `mlrp_gap_upper`;
- C_round2 called it OPEN, which C_round3 states is superseded.

The sources now agree.

### Refutation

Instantiate at `n = 3`, `ε = 1/2`. Then `(5/2)·CUR ≤ OPT ≤ 2·CUR` with `CUR > 0`, a contradiction.
This is `AuditE3.refutations_of_mlrp_gap_upper`, first component; the proof is the same 5 lines
with `h 3 le_rfl (1/2)` and `mlrp_gap_upper_verdict M hM (by norm_num)`.

### Dependencies, difficulty

As for `port_theorem3_a`: easy, given `MlrpGap`.

## `port_theorem3_b`

### Statement

For every curvature `λ`, every `n > 0` and `ε > 0`, some MLRP setting with `n` actions and `n`
outcomes has `0 < CURat λ`, `(n − ε)·CURat λ ≤ OPT` and `MON = OPT`.

```lean
def port_theorem3_b : Prop :=
  ∀ lam : ℝ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ MON M = OPT M
```

### Expected verdict: **true**

Sources: PORTING #29(b), "likely true (scaling + usc)"; the docstring's note (auditor C, round 1);
C_round2 (S3). All agree.

### Proof

**Case `λ = 0`.** `CURat M 0 = ALG M` (`DefinitionTests.CURat_zero`), and Stage B `theorem3` gives
the instance verbatim.

**Case `λ ≠ 0`.** Let `G := ladderModel n 0 hδ le_rfl` (Stage B, `Theorem3`), with
`δ := min (1/2) (ε / (2n))` as in `theorem3`. Stage B gives:
- `IsMLRPSetting G` (`isMLRPSetting_ladderModel`);
- `ALG G = 1` (`ALG_ladderModel_eq_one`);
- `OPT G = MON G = W_top = 1 + (n − 1)(1 − δ) ≥ n − ε/2` (`OPT_ladderModel`);
- `G` is the point-mass model with rewards `x_i = δ^{-i}` and costs `c_i = ladderCost δ 0 i`.

*Small-curvature bound on `G`.* For every `η > 0`: eventually as `μ → 0`, every `α ≥ 0` has
`payoff G (cw α μ) ≤ 1 + η`.
1. Let `i` be the implemented action (exists by A3).
2. If `i = 0`: `payoff = x_0 − α φ_μ(x_0) ≤ x_0 = 1`.
3. If `i ≥ 1`: IC against `i − 1` gives `α(φ_μ(x_i) − φ_μ(x_{i−1})) ≥ c_i − c_{i−1} > 0`.
   With `φ_μ(x_i) > φ_μ(x_{i−1})` (`curvedTransform_strictMono`):
   `payoff = x_i − α φ_μ(x_i) ≤ g_i(μ) := x_i − (c_i − c_{i−1})·φ_μ(x_i)/(φ_μ(x_i) − φ_μ(x_{i−1}))`.
4. `g_i` is continuous at `0` (`tendsto_curvedTransform_zero` ✓, and `Tendsto.div` with a nonzero
   limit `x_i − x_{i−1}`).
5. `g_i(0) = (1 − α_{i−1,i})·x_i = 1`. This is DRT's ladder identity: `ladder_step` /
   `ladder_profit_self` give `α_{i−1,i} = 1 − δ^i` and `(1 − (1 − δ^i))·δ^{-i} = 1`.
6. So `∀ᶠ μ in 𝓝 0, g_i(μ) < 1 + η`, and `Filter.eventually_all` covers the finitely many `i`.

*Rescaling.* For `k > 0` let `M := scaledModel G k hk` (main.tex Remark 3(iii)). By
`curvedTransform_mul_left` ✓:
- `curvedWage M α λ = k • curvedWage G α (kλ)` pointwise. Payments, agent utilities and profits all
  scale by `k`, so `Implements` is unchanged and `payoff M (cw α λ) = k·payoff G (cw α (kλ))`.
- Every contract `t` on `G` corresponds to `k•t` on `M`, which preserves LL and `Monotone`. Hence
  `OPT M = k·OPT G` and `MON M = k·MON G`. In particular `MON M = OPT M`.
- `IsMLRPSetting M`: the laws are unchanged; costs and rewards scale by `k > 0`, which preserves
  every order, injectivity, A2 and A3 (`k·0 = 0`).

Choose `k > 0` with `kλ` inside the eventual set for
`η := (ε/2)/max(1, n − ε)`, e.g. `μ := kλ` with `k → 0⁺`, via `tendsto` of `fun k => k * lam` on
`𝓝[>] 0`. Then:
- `CURat M λ ≤ k(1 + η)`, by `csSup_le` on the set defining `CURat` (it is nonempty);
- `CURat M λ ≥ payoff M (cw 0 λ) = k·x_0 = k > 0` (`isLUB_CURat`);
- `(n − ε)·CURat M λ ≤ (n − ε)·k(1 + η) ≤ k(n − ε/2) ≤ k·OPT G = OPT M`. If `n − ε ≤ 0` the left
  side is `≤ 0 ≤ OPT M`.

**Alternative, through Stage C claims.** By main.tex claims, `CURat (G_k) λ = k·CURat G (kλ)`
(`rem_readings_units`, `RemReadings.lean`). Also `limsup_{μ→0} CURat G μ ≤ ALG G`, from
`prop_usc` (`PropUsc.lean`, usc of `bestCurvedValue`) and `eq_payment_value` (`EqPayment.lean`,
`CURat = bestCurvedValue`). This makes the port depend on three unproved claims. The self-contained
route above is preferred.

**Direct point-mass variant.** Instead of `scaledModel`, take
`pointMassModel (k·δ^{-i}) (k·c_i)` directly (Stage B `Theorem3.pointMassModel`, with the
`FinSettings` lemmas for `IsMLRPSetting`). Then `OPT = MON = k·W_top`, by
`implements_single_pointMassModel` and `OPT_le_max_of_welfare_le`. This saves the general scaling
API, at the cost of redoing two Stage B facts.

### Dependencies

- **Stage B:**
  - `theorem3`;
  - `Theorem3.ladderModel`, `isMLRPSetting_ladderModel`, `ALG_ladderModel_eq_one`,
    `OPT_ladderModel`, `ladder_step`, `ladder_profit_self`, `ladderCost_strictMono`;
  - Prelims: `exists_implements`, `payoff_eq`, `isLUB_OPT`, `isLUB_MON`.
- **DefinitionTests:** `CURat_zero`, `isLUB_CURat`, `curvedTransform_strictMono`,
  `agentUtility_curvedWage`, `profit_curvedWage`.
- **Stage C claims:** none on the preferred route. The alternative needs `rem_readings_units`,
  `prop_usc` and `eq_payment_value`.

### Missing preliminaries

- `curvedTransform_mul_left` ✓ and `tendsto_curvedTransform_zero` ✓ (`MlrpGap.md` appendix).
- **Scaling API** (new; shared with `PortTheorem7`):
  ```lean
  theorem curvedWage_scaledModel (M : Model A O) {k : ℝ} (hk : 0 < k) (α lam : ℝ) :
      curvedWage (scaledModel M k hk.le) α lam = k • curvedWage M α (k * lam)
  theorem implements_scaledModel_iff [Fintype O] (M : Model A O) {k : ℝ} (hk : 0 < k)
      (t : O → ℝ) (a : A) :
      Implements (scaledModel M k hk.le) (k • t) a ↔ Implements M t a
  theorem payoff_scaledModel [Fintype O] (M : Model A O) {k : ℝ} (hk : 0 < k) (t : O → ℝ) :
      payoff (scaledModel M k hk.le) (k • t) = k * payoff M t
  theorem OPT_scaledModel [Fintype A] [Fintype O] (M : Model A O) {k : ℝ} (hk : 0 < k) :
      OPT (scaledModel M k hk.le) = k * OPT M
  theorem MON_scaledModel [Fintype A] [Fintype O] [Preorder O] (M : Model A O) {k : ℝ}
      (hk : 0 < k) : MON (scaledModel M k hk.le) = k * MON M
  theorem CURat_scaledModel [Fintype A] [Fintype O] (M : Model A O) {k : ℝ} (hk : 0 < k)
      (lam : ℝ) : CURat (scaledModel M k hk.le) lam = k * CURat M (k * lam)
  theorem isMLRPSetting_scaledModel [Fintype O] [LinearOrder O] {M : Model A O}
      (hM : IsMLRPSetting M) {k : ℝ} (hk : 0 < k) : IsMLRPSetting (scaledModel M k hk.le)
  ```
  All are unfoldings: payments are linear in the contract. The `sSup` lemmas use
  `Real.sSup_smul_of_nonneg`, or two `csSup_le`/`le_csSup` inequalities.
- **Ladder small-curvature bound:**
  ```lean
  theorem Theorem3.eventually_payoff_curvedWage_ladder_le {n : ℕ} (hn : 0 < n) {δ : ℝ}
      (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
      ∀ᶠ μ in 𝓝 0, ∀ α, 0 ≤ α →
        payoff (ladderModel n 0 hδ le_rfl) (curvedWage (ladderModel n 0 hδ le_rfl) α μ) ≤ 1 + η
  ```

### Difficulty

Medium (about 200 lines). Risks:
- the general scaling API (`sSup` scaling);
- the continuity bookkeeping (`eventually_all` over `Fin n`, `Tendsto.div`).

Both are routine. There is no mathematical risk.
