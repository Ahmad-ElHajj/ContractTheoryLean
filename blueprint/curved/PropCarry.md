# Blueprint: `CurvedContracts/Results/PropCarry.lean` (main.tex Prop 13, "What carries over")

Writer: bpB. Labels `R*`, `P*`, `F*`, `X*` refer to the reduction API in `Sec4Reduction.md` §2.
Scratch: `/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpB/`.

Notation: `Φ_a = expTransfer M lam a`, `c_a = M.cost a`, `R_a = expReward M a`,
`f_a(α) = α Φ_a − c_a`, `V(α) = agentValue M α lam = ⨆ a, f_a(α)`.

| claim | verdict | difficulty |
|---|---|---|
| `prop_carry_a` | TRUE | medium |
| `prop_carry_b` | TRUE | medium |
| `prop_carry_c` | TRUE | easy |
| `prop_carry_d` | TRUE (✓ proved in scratch) | easy (done) |
| `prop_carry_e` | **FALSE** (existing Lean refutation) | easy |
| `prop_carry_e_pos` | TRUE | medium |
| `prop_carry_f` | TRUE | easy |

---

## `prop_carry_a` (envelope geometry)

**Statement.** Fix `λ`. Then:
- `V_λ` is convex, piecewise linear (finitely many breakpoints) and monotone on `α ≥ 0`;
- `a` is `λ`-implementable iff its line touches `V_λ` at some `α ≥ 0`;
- `a` is `λ`-implementable iff `(Φ_a, c_a)` is on the increasing lower hull.

```lean
def prop_carry_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    ConvexOn ℝ (Set.Ici 0) (fun α => agentValue M α lam) ∧
    (∃ B : Finset ℝ, ∀ u v : ℝ, 0 ≤ u → u < v → (∀ b ∈ B, b ∉ Set.Ioo u v) →
      ∃ s d : ℝ, ∀ α ∈ Set.Icc u v, agentValue M α lam = s * α + d) ∧
    MonotoneOn (fun α => agentValue M α lam) (Set.Ici 0) ∧
    ∀ a : A,
      (lam ∈ curvatureSet M a ↔
        ∃ α : ℝ, 0 ≤ α ∧ α * expTransfer M lam a - M.cost a = agentValue M α lam) ∧
      (lam ∈ curvatureSet M a ↔
        OnLowerHullIncreasing (fun k => (expTransfer M lam k, M.cost k)) a)
```

**Expected verdict: TRUE.**
- The module docstring: not flagged.
- D_round2 (line 71): the piecewise-linear conjunct is "True", with `B` = the crossing points.
- B_round2: "True and non-trivial".
- A_round1 and D_round1 (`OnLowerHullIncreasing` row): the hull equivalence is true via Farkas, i.e. via (d).

**Proof.** `IsSetting` gives `Nonempty A` (A3) and rewards `≥ 0`, hence `Φ_b ≥ 0`
(`expTransfer_nonneg`).
1. **Convex.** Each `f_b` is affine, so convex on `Ici 0`. Apply `X1 convexOn_ciSup` ✓ (with `ι = A`).
2. **Monotone.** Each `f_b` has slope `Φ_b ≥ 0`. For `α ≤ α'`: `f_b(α) ≤ f_b(α') ≤ V(α')`, then
   `ciSup_le`.
3. **Piecewise linear.**
   - Take `B := Finset.univ.image (fun p : A × A => indiffShareCurved M lam p.1 p.2)` (classical).
     When `Φ_{p.1} = Φ_{p.2}` the junk value `0` enters `B`; that is harmless, since
     `0 ∉ Ioo u v` for `u ≥ 0`.
   - Given `u < v` with no point of `B` in `(u, v)`, let `m = (u+v)/2`. Let `a*` maximize `f_·(m)`
     (`R13`).
   - **Claim:** `g_b := f_{a*} − f_b ≥ 0` on `Icc u v`, for every `b`.
     - `g_b` is affine with slope `Φ_{a*} − Φ_b` and `g_b(m) ≥ 0`.
     - If the slope is 0, `g_b` is constant `≥ 0`.
     - Otherwise its unique zero is `z = (c_{a*} − c_b)/(Φ_{a*} − Φ_b) = indiffShareCurved M lam b a* ∈ B`.
       Hence `z ∉ (u, v)`.
     - Suppose `g_b(α) < 0` for some `α ∈ (u, v)`. Since `g_b(m) ≥ 0`, the zero `z` lies between
       `α` and `m` (closed interval, affine function). So `z ∈ (u, v)` unless `z = m`. If `z = m`
       then `m ∈ B ∩ (u, v)`. Either way this contradicts the hypothesis.
     - So `g_b ≥ 0` on `Ioo u v`. It extends to `Icc u v` by closedness: `{g_b ≥ 0}` is closed
       and `closure (Ioo u v) = Icc u v` (`closure_Ioo`).
   - Then `V = f_{a*}` on `Icc u v` (`R14`). Take `s = Φ_{a*}`, `d = −c_{a*}`.
4. **Touching.** `R7` + `R14` (`bestResponse_curvedWage_iff_eq_agentValue`).
5. **Hull.**
   - (→) is `DefinitionTests.onLowerHullIncreasing_of_mem_curvatureSet` (proved; move to Prelims).
   - (←) by contraposition with `R15` (= `prop_carry_d`): `λ ∉ Λ_a` gives a mixture `μ` with
     `E_μΦ ≥ Φ_a` and `E_μ c < c_a`.
   - The point `p := (E_μΦ, E_μ c)` lies in `convexHull ℝ (range P)`. Use `(convex_convexHull ℝ _).sum_mem`
     with weights `μ.weights`, `μ.total_of_fintype`, and `subset_convexHull`. Write the point as
     `∑ j, μ.weights j • P j.val`. `Prod.fst_sum`/`Prod.snd_sum` give the coordinates.
   - The hull hypothesis then gives `c_a ≤ E_μ c`. Contradiction.

**Dependencies:** `R7`, `R13`, `R14`, `R15` (= `prop_carry_d`, same file: prove `R15` once in
Prelims and use it in both); `X1`; DefinitionTests `onLowerHullIncreasing_of_mem_curvatureSet`,
`expTransfer_nonneg`.

**Difficulty:** medium. The only fiddly part is the piecewise-linear conjunct (affine
sign-change argument).

---

## `prop_carry_b` (breakpoints, agent side, closed intervals)

**Statement.** Let `e 0, …, e (N−1)` enumerate the `λ`-implementable actions in strictly
increasing `Φ`. Then `e q` is a best response at `α ≥ 0` iff `α_q ≤ α ≤ α_{q+1}`, where
`α_q = indiffShareCurved M lam (e (q−1)) (e q)` (and `α_0 = 0`, no upper bound for the last).

```lean
def prop_carry_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (N : ℕ) (e : ℕ → A),
      StrictMonoOn (fun q => expTransfer M lam (e q)) (Set.Iio N) →
      e '' Set.Iio N = {a | lam ∈ curvatureSet M a} →
      ∀ q < N, ∀ α : ℝ, 0 ≤ α →
        (M.BestResponse (curvedWage M α lam) (e q) ↔
          (if q = 0 then 0 else indiffShareCurved M lam (e (q - 1)) (e q)) ≤ α ∧
            (q + 1 < N → α ≤ indiffShareCurved M lam (e q) (e (q + 1))))
```

**Expected verdict: TRUE.**
- The module docstring: not flagged.
- B_round1 l.189: "Faithful, and true".
- B_round1 `carry.py`: 1499 instances, no violation.
- PORTING #14/#16: the agent-side analogue of Cor 1 is true.
- The hypotheses are not vacuous: two implementable actions with equal `Φ` are equal (`R16`).

**Proof.** Write `Φ_q := Φ_{e q}`, `c_q := c_{e q}`, `β_q := (c_q − c_{q−1})/(Φ_q − Φ_{q−1})` for
`1 ≤ q < N`. The denominators are `> 0` by strict monotonicity.

1. **(→)** If `e q` is a BR at `α`:
   - for `q ≥ 1`, `f_q(α) ≥ f_{q−1}(α)` gives `α (Φ_q − Φ_{q−1}) ≥ c_q − c_{q−1}`, i.e. `α ≥ β_q`
     (`div_le_iff₀`);
   - for `q+1 < N`, `f_q(α) ≥ f_{q+1}(α)` gives `α ≤ β_{q+1}`.
2. **Breakpoints are ordered.** Claim: `β_q ≤ β_{q+1}` for `1 ≤ q`, `q+1 < N`, and `0 ≤ β_1`.
   - Each `e q` is in `Λ` (from the image hypothesis), so it is a BR at some `α_q* ≥ 0`.
   - By step 1, `β_q ≤ α_q* ≤ β_{q+1}`.
   - For `q = 0`: `α_0* ≤ β_1`, so `β_1 ≥ 0`.
3. **Chains.** Let `β_q ≤ α ≤ β_{q+1}` (with the conventions). Then:
   - for `r > q`, `α ≤ β_{q+1} ≤ β_r`, so `f_r(α) ≤ f_{r−1}(α)`. Induction on `r` from `q+1`
     upward gives `f_r(α) ≤ f_q(α)`;
   - for `r < q`, `α ≥ β_q ≥ β_{r+1}`, so `f_r(α) ≤ f_{r+1}(α)`. Downward induction gives
     `f_r(α) ≤ f_q(α)`.

   Use `Nat.le_induction` / `Nat.decreasing_induction`, with step 2 extended by transitivity to
   `β_s ≤ β_t` for `s ≤ t`.
4. **(←)** By `R13` (`Nonempty A` from `e q`), some `b` is a BR at `α`. Since `α ≥ 0`,
   `λ ∈ Λ_b`, so `b = e r` for some `r < N` (image hypothesis). For every `b'`:
   `f_{b'}(α) ≤ f_b(α) = f_r(α) ≤ f_q(α)` by step 3.

`IsSetting` is not needed (only finiteness).

**Lean notes.** Work with `fun q => expTransfer M lam (e q)` and `Nat` indices. `q - 1` is safe
in the `q ≠ 0` branch. `indiffShareCurved` unfolds to the quotient.

**Dependencies:** `R7`, `R13`. No other claims.

**Difficulty:** medium (index bookkeeping).

---

## `prop_carry_c` (monotonicity in `α`)

**Statement.** If `0 ≤ α < α'`, `a` is a BR at `α` and `a'` a BR at `α'`, then all four quantities
are weakly larger at `a'`: `Φ`, `c`, the expected transfer `αΦ`, and the agent's utility.

```lean
def prop_carry_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      M.BestResponse (curvedWage M α lam) a → M.BestResponse (curvedWage M α' lam) a' →
        expTransfer M lam a ≤ expTransfer M lam a' ∧ M.cost a ≤ M.cost a' ∧
          α * expTransfer M lam a ≤ α' * expTransfer M lam a' ∧
          M.agentUtility (curvedWage M α lam) a ≤ M.agentUtility (curvedWage M α' lam) a'
```

**Expected verdict: TRUE.** Sources: the module docstring (not flagged); B_round1 l.189 ("Faithful, and true").

**Proof.**
1. `Φ_a ≤ Φ_{a'}`: `R9` (Stage B `expReward_le_of_bestResponse_linearWage` on `G_λ`, no hypothesis) ✓.
2. `c_a ≤ c_{a'}`: from `a` BR at `α` against `a'`, `c_{a'} − c_a ≥ α(Φ_{a'} − Φ_a) ≥ 0`
   (`α ≥ 0`, step 1).
3. `αΦ_a ≤ α'Φ_a ≤ α'Φ_{a'}`, using `Φ_a ≥ 0` (`expTransfer_nonneg`, rewards `≥ 0`) and
   `α' > 0`.
4. Utility: `αΦ_a − c_a ≤ α'Φ_a − c_a ≤ α'Φ_{a'} − c_{a'}`, using `Φ_a ≥ 0` and `a'` BR at `α'`.
   Rewrite with `R6` `agentUtility_curvedWage`.

**Dependencies:** `R6`, `R7`, `R9`; `expTransfer_nonneg`. Used by `contrast_breaks_c` (PropBreaks).

**Difficulty:** easy.

---

## `prop_carry_d` (mixture characterization; merged with the port of DRT Prop 2)

**Statement.** `a` is not `λ`-implementable iff some lottery `μ` on the other actions has
`E_μ Φ ≥ Φ_a` and `E_μ c < c_a`. No hypotheses.

```lean
open Classical in
def prop_carry_d : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam : ℝ) (a : A),
    lam ∉ curvatureSet M a ↔
      ∃ μ : StdSimplex ℝ {j : A // j ≠ a},
        expTransfer M lam a ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
          expectedUtility (fun j => M.cost j.val) μ < M.cost a
```

**Expected verdict: TRUE.**
- The module docstring: not flagged.
- PORTING #36: "Likely true (Farkas …; unconditional)".
- C_round1 l.182: "T (1-D Farkas; `≥` is the correct dual of `α ≥ 0`)".
- B_round1: verified.

**Proof:** `R15`, compiled ✓ in
`/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpB/Mixture.lean`
(`CurvedContracts.BpB.notMem_curvatureSet_iff`, same body as the claim). The verdict is:
`fun A O _ _ M lam a => notMem_curvatureSet_iff M lam a`. The proof is in `Sec4Reduction.md` §2.2
(Farkas via `Proposition3.farkas_of_rowSum_eq_zero`, rows `Option {j // j ≠ a}`, columns `Fin 2`).

**Alternative (no Farkas).** If `a` is infeasible, either:
- some `k` has `Φ_k ≥ Φ_a` and `c_k < c_a` (take `μ = δ_k`), or
- some `k` with `Φ_k < Φ_a` and some `l` with `Φ_l > Φ_a` have crossing points in the wrong
  order. The two-point mixture `q_k = D_l/(D_l − D_k)`, `q_l = −D_k/(D_l − D_k)`, with
  `D = Φ − Φ_a`, then has `E Φ = Φ_a` and `E c < c_a`.

**Dependencies:** Stage B `Proposition3.farkas_of_rowSum_eq_zero`,
`Proposition3.exists_stdSimplex_normalize`; Prelims `expectedUtility_le_of_forall_le`. Used by
`prop_carry_a`, `cor_never`, `thm_finite`.

**Difficulty:** easy (done).

---

## `prop_carry_e` (strict reading): FALSE

```lean
def prop_carry_e : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ a : A, lam ∈ curvatureSet M a →
      StrictAntiOn (fun α => expReward M a - α * expTransfer M lam a)
        {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a}) ∧
    ∃ a : A, lam ∈ curvatureSet M a ∧
      payoff M (curvedWage M (minCurvedShare M lam a) lam) = CURat M lam
```

**Expected verdict: FALSE** (first conjunct). Sources agree:
- the `-- SUSPECT` comment;
- B_round1 S2;
- D_round2 l.73;
- B_round2 l.182 ("confirmed and refuted in Lean");
- the module docstring ("probably false").

**Refutation (exists, sorry-free).** `AuditB2.not_prop_carry_e` in
`blueprint/curved/audit/lean/B_Refute2.lean`; also `D_Refute2.lean`, `E_Scratch4.lean`.
- **Witness:** `unitModel : Model Unit Unit` with law `δ_()`, cost `0`, reward `0`, and `λ = 0`.
- **Hypotheses.**
  - `IsSetting`: reward `0 ≥ 0`; A1 is vacuous on `Unit` (`Subsingleton`); A2 unique; A3 `c = 0`.
  - `λ ∈ Λ_()`: any `α`, since a single action is always a BR.
- **Failure.** `Φ ≡ 0` and `R = 0`, so `α ↦ R − αΦ ≡ 0` on `{α ≥ 0 ∧ BR} = [0, ∞)`. Then
  `0 < 1` in the set with equal values contradicts `StrictAntiOn`.

**Porting:** change `import CurvedContracts.Showcase` to
`import CurvedContracts.Results.PropCarry` + `import LinearContractTheory.Prelims`. The verdict
becomes `theorem prop_carry_e_verdict : ¬ prop_carry_e`.

**Difficulty:** easy.

---

## `prop_carry_e_pos` (companion: `0 < R_a` in the first conjunct)

```lean
def prop_carry_e_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ a : A, 0 < expReward M a → lam ∈ curvatureSet M a →
      StrictAntiOn (fun α => expReward M a - α * expTransfer M lam a)
        {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a}) ∧
    ∃ a : A, lam ∈ curvatureSet M a ∧
      payoff M (curvedWage M (minCurvedShare M lam a) lam) = CURat M lam
```

**Expected verdict: TRUE.**
- Companion table (module docstring).
- A_round2 l.78, D_round2 l.98 and B_round2 l.96: true.
- B_round1 `carry.py`: the second conjunct on 1499 instances.

**Proof.**
1. **First conjunct.** `0 < R_a` gives `Φ_a > 0` (`F2`/`expTransfer_eq_zero_iff` + `expTransfer_nonneg`).
   So `α ↦ R_a − αΦ_a` is strictly anti on all of `ℝ`. Restrict to the set.
2. **Second conjunct** ("some breakpoint is optimal").
   - `S := {a | λ ∈ Λ_a}` is nonempty: the zero-cost action `z` (A3) is a BR at `α = 0`
     (`c ≥ 0`).
   - Let `v a := payoff M (curvedWage M (minCurvedShare M lam a) lam)`. Pick `a* ∈ S`
     maximizing `v` over the finite set `S` (`Finset.exists_max_image` on `univ.filter`).
   - (≥) `CURat ≥ v a*`: `minCurvedShare_nonneg`, then `le_csSup` with `isLUB_CURat`
     (DefinitionTests).
   - (≤) `csSup_le` (the set is nonempty, `α = 0`). Fix `α ≥ 0`. By `exists_implements` (A3 +
     `limitedLiability_curvedWage`), some `b` is implemented. Then
     `payoff(α) = R_b − αΦ_b` (`payoff_eq`, `profit_curvedWage`).
   - `b` is a BR at `α`, so `λ ∈ Λ_b` and `α_b := minCurvedShare M lam b ≤ α`. Moreover `b` is
     a BR at `α_b` (`isLeast_minCurvedShare`). Hence
     `R_b − αΦ_b ≤ R_b − α_bΦ_b ≤ payoff(α_b) = v b ≤ v a*`:
     - the first step uses `Φ_b ≥ 0`;
     - the second step uses `R17` `profit_le_payoff_curvedWage`.
   - So `CURat = v a*`.

**Dependencies:** `R6`, `R17`; DefinitionTests `isLeast_minCurvedShare`, `minCurvedShare_nonneg`,
`isLUB_CURat`, `expTransfer_eq_zero_iff`, `limitedLiability_curvedWage`; Prelims
`exists_implements`, `payoff_eq`.

**Difficulty:** medium (sSup bookkeeping).

---

## `prop_carry_f` (always-implementable actions)

```lean
def prop_carry_f : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ z : A, M.cost z = 0 → (∀ k, M.cost k = 0 → expTransfer M lam k ≤ expTransfer M lam z) →
      lam ∈ curvatureSet M z) ∧
    ∀ a : A, (∀ k, expTransfer M lam k ≤ expTransfer M lam a) →
      (∀ k, expTransfer M lam k = expTransfer M lam a → M.cost a ≤ M.cost k) →
        lam ∈ curvatureSet M a
```

**Expected verdict: TRUE.** Source: the module docstring (not flagged).

**Proof.**
1. **Zero-cost action.** Take `α = 0`. Then `f_k(0) = −c_k ≤ 0 = f_z(0)` (`M.cost_nonneg`). The
   `Φ`-maximality hypothesis is not even needed.
2. **`Φ`-maximizer, cheapest among ties.** Show `∀ᶠ α in atTop, ∀ k, f_k(α) ≤ f_a(α)` using
   `Filter.eventually_all` (finite `A`). For each `k`:
   - if `Φ_k = Φ_a`: `f_a(α) − f_k(α) = c_k − c_a ≥ 0` for every `α`;
   - if `Φ_k < Φ_a`: `f_a(α) − f_k(α) = α(Φ_a − Φ_k) − (c_a − c_k)` holds for
     `α ≥ (c_a − c_k)/(Φ_a − Φ_k)` (`Filter.eventually_ge_atTop`).

   Intersect with `eventually_ge_atTop 0` and take `.exists`. Then `R7`.

**Dependencies:** `R7`. **Difficulty:** easy.
