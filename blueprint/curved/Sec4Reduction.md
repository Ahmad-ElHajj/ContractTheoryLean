# Blueprint: `CurvedContracts/Results/Sec4Reduction.lean` (main.tex §4, opening paragraph)

Writer: bpB. Scratch Lean: `/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpB/`
(`Reduction.lean`, `Mixture.lean`, `Analytic.lean`, `CauchyBinet.lean`; all compile with
`lake env lean`, no `sorry`).

This file has one claim. This blueprint also holds the **reduction API** (§2 below): "curved on `M`
= linear on `transformedModel M λ`, agent side only". It is the most reused infrastructure of
Stage C. The other §4–§5 blueprints (`PropCarry`, `PropBreaks`, `PropJoint`, `ThmDet`, `ThmTp3`,
`ThmFinite`, `CorNever`, …) refer to it by the labels `R1`–`R19`.

---

## 1. `sec4_reduction`

**Statement.** Fix `α`, `λ` and an action `a`. The curved contract `(α, λ)` on `M` is
(definitionally) the linear contract `α` on `G_λ = transformedModel M λ`. The agent's utility from
`a` is the same in both models. The principal's profit is `R_a − α Φ_a(λ)` on `M`, but
`(1 − α) Φ_a(λ)` on `G_λ`.

```lean
def sec4_reduction : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (a : A),
      curvedWage M α lam = linearWage (transformedModel M lam) α ∧
      M.agentUtility (curvedWage M α lam) a =
        (transformedModel M lam).agentUtility (linearWage (transformedModel M lam) α) a ∧
      M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a ∧
      (transformedModel M lam).profit (linearWage (transformedModel M lam) α) a =
        (1 - α) * expTransfer M lam a
```

**Expected verdict: TRUE.** Sources: the module docstring ("not flagged"). No audit report flags
it. `DefinitionTests` already proves the first conjunct (`example … := rfl`) and the third
(`profit_curvedWage`).

**Proof.**
1. `curvedWage M α lam = linearWage (transformedModel M lam) α` holds by `rfl`. Both are
   `fun j => α * curvedTransform lam (M.reward j)`.
2. `transformedModel M lam` is `{ M with reward := … }`, so its `law` and `cost` are `M`'s
   definitionally. Hence `agentUtility` agrees by `rfl`.
3. `Model.profit`, then `payment_curvedWage` (`α Φ_a(λ)`), then `expReward`.
4. `profit_linearWage` (Prelims) on `G_λ` gives `(1 − α) * expReward (transformedModel M lam) a`.
   That is `(1 − α) * expTransfer M lam a` by `rfl` (`R5`).

`IsSetting` is not used.

**Lean (✓ compiled, `Reduction.lean`, theorem `sec4`):**
```lean
theorem sec4 : sec4_reduction := by
  intro A O _ _ M _ α lam a
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Model.profit, payment_curvedWage, expReward]
  · rw [profit_linearWage]; rfl
```

**Dependencies:** `R2`, `R3`, `R5`, `R6` below; Prelims `profit_linearWage`; atlas
`payment_linearWage`.

**Difficulty:** easy. Done in scratch.

---

## 2. The reduction API (proposed file `CurvedContracts/Prelims.lean`)

**Where the API lives.** The Results files import only `CurvedContracts.Definition`.
`DefinitionTests.lean` imports `Results.PortLemma2`, so importing it from a Results file risks a
cycle. Proposal:
- create `CurvedContracts/Prelims.lean`, `public import CurvedContracts.Definition` plus
  `LinearContractTheory.Prelims`, and later
  `Mathlib.Analysis.SpecialFunctions.ExpDeriv`, `Mathlib.Data.Fin.Tuple.Sort` (needed by `P7`,
  `M1`);
- put the API there, namespace `CurvedContracts`;
- move or copy the `DefinitionTests` lemmas listed under "from DefinitionTests".

`Proposition3.farkas_of_rowSum_eq_zero` and `Proposition3.exists_stdSimplex_normalize` live in
`LinearContractTheory.Results.Proposition3`. That module is public and can be imported.

### 2.1 What transfers from `M` to `G_λ`, and what does not

The agent's problem in `G_λ` is literally the agent's problem in `M` (same law, same cost, same
contract). The principal's problem is different (`R_a − αΦ_a` versus `(1−α)Φ_a`). So:

- **`BestResponse`, `StrictlyImplements`, `Participates`, `agentUtility`** transfer by `rfl` / `Iff.rfl`.
- **`Selected`, `Implements`, `payoff`, `profit`** do **not** transfer. The principal's tie-break is
  by welfare `R − c`, not by `Φ`. Use `DefinitionTests.implements_curvedWage_iff_onUpperEnvelopeWelfare`
  (`R12`) for `Implements` on `M`. Stage B's `lemma2`, `corollary1` and
  `implements_linearWage_iff*` describe `Implements` *on `G_λ`*. That is the wrong object, and
  `port_lemma2` is false.

**Hypothesis transfer** (`IsSetting M` versus `IsSetting (transformedModel M λ)`):

| part of `IsSetting` | on `G_λ` | why |
|---|---|---|
| rewards `≥ 0` | ✓ (`R10`) | `φ_λ(y) ≥ 0` for `y ≥ 0` (`curvedTransform_nonneg`) |
| A3 (`HasZeroCostAction`) | ✓ (`Iff.rfl`) | same cost |
| A1 on `(Φ(λ), c)` | ✗ **not implied** | `concaveModel` (DefinitionTests, `IsSetting`) at `λ = log 2`: `Φ_G = 15/(4 log 2) > Φ_A = 3/log 2` but `c_G = 0 < c_A = 1/2` |
| A2 on `(Φ(λ), c)` | ✗ not implied | no claim of mine needs it |

So **no** Stage B result that assumes `IsSetting`, `NoDominatedActions` or
`UniqueWelfareMaximizer` on the model can be applied to `G_λ`.

**Exception.** Under `IsDeterministic M y`, `Φ_a(λ) = φ_λ(y_a)` (`F7`) and `φ_λ` is strictly
increasing. Then the `Φ`-order is the `R`-order, and A1 on `G` gives A1 on `G_λ`. This is
optional, and no claim needs it.

**What A1 on `G` still gives at fixed `λ` (`R16`):** costs are injective. So two
`λ`-implementable actions with the same `Φ(λ)` are equal. Each is a best response somewhere, so
`c_a ≤ c_b` and `c_b ≤ c_a`.

**Stage B results usable on `G_λ`** (all agent-side or model-free):

| Stage B result | what it needs on `G_λ` | status | used by |
|---|---|---|---|
| `bestResponse_linearWage_iff` (Prelims) | nothing | ✓ → `R7` | everywhere |
| `participates_linearWage_iff`, `agentUtility_linearWage` | nothing | ✓ | IR computations |
| `expReward_le_of_bestResponse_linearWage` (Prelims) | nothing | ✓ → `R9` | `prop_carry_c`, `prop_breaks_c_monotone`, `contrast_breaks_c` |
| `exists_onUpperEnvelope` (Prelims) | some line `≥ 0` | ✓ (A3, `α ≥ 0`) | envelope existence |
| `Lemma1.exists_onUpperEnvelope_of_le` | `Φ ≥ 0` | ✓ (`R10`, `F1`) | optional |
| `OnUpperEnvelope.eq_of_injective` | `Φ` injective | ✗ | — |
| `Lemma1.onUpperEnvelope_lt`, `lemma1` | A1 on `G_λ` | ✗ | (`port_lemma1_b` is the curved version) |
| `implements_linearWage_iff*`, `Lemma2.*`, `lemma2`, `corollary1`, `payoff_linearWage_*` | — | ✗ wrong object (principal side of `G_λ`) | — |
| `Proposition3.farkas_of_rowSum_eq_zero` | pure LP | ✓ | `R15` (`prop_carry_d`) ✓ compiled |
| `Proposition3.exists_stdSimplex_normalize` | — | ✓ | `R15` |
| atlas `weaklyImplementable_iff_no_cheaperRivalMixture` | — | used *inside* `farkas_of_rowSum_eq_zero` | it is about all LL contracts (DRT Prop 2), not the curved class |

**Stage B results usable on `M` itself** (principal side):
- `exists_implements` (A3, LL);
- `profit_le_payoff` (A3, LL), and `Implements.profit_le_payoff`;
- `payoff_eq`, `payoff_nonneg_of_forall`, `payoff_nonpos_of_forall`;
- `NoDominatedActions.cost_le_iff` / `cost_injective`;
- `bestResponse_iff_of_payment_eq_add`.

LL of the curved contract is `DefinitionTests.limitedLiability_curvedWage`.

### 2.2 Signatures

Labels are reused in the other blueprints. ✓ means compiled in scratch.

```lean
namespace CurvedContracts
variable {A O : Type*}

-- R1 ✓ (rfl)
theorem transformedModel_law (M : Model A O) (lam : ℝ) : (transformedModel M lam).law = M.law
theorem transformedModel_cost (M : Model A O) (lam : ℝ) : (transformedModel M lam).cost = M.cost
theorem transformedModel_reward (M : Model A O) (lam : ℝ) (j : O) :
    (transformedModel M lam).reward j = curvedTransform lam (M.reward j)
-- R2 ✓ (rfl)
theorem curvedWage_eq_linearWage (M : Model A O) (α lam : ℝ) :
    curvedWage M α lam = linearWage (transformedModel M lam) α

variable [Fintype O] (M : Model A O) (lam : ℝ)
-- R3 ✓ (rfl / Iff.rfl)
theorem payment_transformedModel (t : O → ℝ) (a : A) :
    (transformedModel M lam).payment t a = M.payment t a
theorem agentUtility_transformedModel (t : O → ℝ) (a : A) :
    (transformedModel M lam).agentUtility t a = M.agentUtility t a
-- R4 ✓
theorem bestResponse_transformedModel_iff {t : O → ℝ} {a : A} :
    (transformedModel M lam).BestResponse t a ↔ M.BestResponse t a
theorem participates_transformedModel_iff {u : ℝ} {t : O → ℝ} {a : A} :
    (transformedModel M lam).Participates u t a ↔ M.Participates u t a
theorem strictlyImplements_transformedModel_iff {t : O → ℝ} {a : A} :
    (transformedModel M lam).StrictlyImplements t a ↔ M.StrictlyImplements t a
-- R5 ✓ (rfl)
theorem expReward_transformedModel (a : A) :
    expReward (transformedModel M lam) a = expTransfer M lam a
-- R6 ✓ (also DefinitionTests.payment_curvedWage / agentUtility_curvedWage / profit_curvedWage)
theorem payment_curvedWage (α : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a
theorem agentUtility_curvedWage (α : ℝ) (a : A) :
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a
theorem profit_curvedWage (α : ℝ) (a : A) :
    M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a
-- R7 ✓  (:= bestResponse_linearWage_iff (M := transformedModel M lam))
theorem bestResponse_curvedWage_iff {α : ℝ} {a : A} :
    M.BestResponse (curvedWage M α lam) a ↔
      ∀ b, α * expTransfer M lam b - M.cost b ≤ α * expTransfer M lam a - M.cost a
-- R8 ✓
theorem mem_curvatureSet_iff_zero_mem_transformedModel {a : A} :
    lam ∈ curvatureSet M a ↔ (0 : ℝ) ∈ curvatureSet (transformedModel M lam) a
-- R9 ✓  (:= expReward_le_of_bestResponse_linearWage (M := transformedModel M lam))
theorem expTransfer_le_of_bestResponse_curvedWage {α α' : ℝ} (h : α < α') {a a' : A}
    (ha : M.BestResponse (curvedWage M α lam) a)
    (ha' : M.BestResponse (curvedWage M α' lam) a') :
    expTransfer M lam a ≤ expTransfer M lam a'
-- R10
theorem reward_nonneg_transformedModel (hr : ∀ j, 0 ≤ M.reward j) (j : O) :
    0 ≤ (transformedModel M lam).reward j            -- := curvedTransform_nonneg (hr j)
-- R11 (optional; documents the failure of A1 on G_λ)
theorem not_noDominatedActions_transformed_concaveModel :
    ¬ NoDominatedActions (expTransfer concaveModel (Real.log 2)) concaveModel.cost
-- R12 (move from DefinitionTests)
theorem implements_curvedWage_iff_onUpperEnvelopeWelfare (α lam : ℝ) (a : A) :
    Implements M (curvedWage M α lam) a ↔
      OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a
-- R13
theorem exists_bestResponse_curvedWage [Finite A] [Nonempty A] (α : ℝ) :
    ∃ a, M.BestResponse (curvedWage M α lam) a        -- Finset.exists_max_image
-- R14 (the indirect utility V; `agentValue M α lam = ⨆ a, (α * Φ a − c a)`)
theorem le_agentValue [Finite A] (α : ℝ) (a : A) :
    α * expTransfer M lam a - M.cost a ≤ agentValue M α lam      -- le_ciSup (Finite.bddAbove_range _)
theorem bestResponse_curvedWage_iff_eq_agentValue [Finite A] [Nonempty A] {α : ℝ} {a : A} :
    M.BestResponse (curvedWage M α lam) a ↔
      α * expTransfer M lam a - M.cost a = agentValue M α lam
-- R15 ✓ (Mixture.lean) = the body of prop_carry_d
open Classical in
theorem notMem_curvatureSet_iff [Fintype A] (a : A) :
    lam ∉ curvatureSet M a ↔
      ∃ μ : StdSimplex ℝ {j : A // j ≠ a},
        expTransfer M lam a ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
          expectedUtility (fun j => M.cost j.val) μ < M.cost a
-- R16
theorem eq_of_mem_curvatureSet_of_expTransfer_eq (hM : IsSetting M) {a b : A}
    (ha : lam ∈ curvatureSet M a) (hb : lam ∈ curvatureSet M b)
    (h : expTransfer M lam a = expTransfer M lam b) : a = b
-- R17
theorem profit_le_payoff_curvedWage [Finite A] (hM : IsSetting M) {α : ℝ} (hα : 0 ≤ α) {b : A}
    (hb : M.BestResponse (curvedWage M α lam) b) :
    expReward M b - α * expTransfer M lam b ≤ payoff M (curvedWage M α lam)
  -- profit_curvedWage ▸ profit_le_payoff hM.hasZeroCostAction (limitedLiability_curvedWage …) hb
-- R18 (ordered slopes and costs; used by ThmDet, ThmTp3, RemCurvedVsGeneral)
theorem mem_curvatureSet_iff_pairwise {n : ℕ} (M : Model (Fin n) O) (lam : ℝ)
    (hΦ : StrictMono fun i => expTransfer M lam i) (hc : StrictMono M.cost) (i : Fin n) :
    lam ∈ curvatureSet M i ↔
      ∀ k l : Fin n, k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) /
            (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)
-- R19 (same hypotheses; the implementing share is the largest lower crossing)
theorem minCurvedShare_eq_sup_of_strictMono {n : ℕ} (M : Model (Fin n) O) (lam : ℝ)
    (hΦ : StrictMono fun i => expTransfer M lam i) (hc : StrictMono M.cost) {i : Fin n}
    (hi : ∃ k, k < i) (h : lam ∈ curvatureSet M i) :
    minCurvedShare M lam i =
      ⨆ k : {k : Fin n // k < i},
        (M.cost i - M.cost k) / (expTransfer M lam i - expTransfer M lam k)
end CurvedContracts
```

**Proof notes.**

- **`R13`.** Take a maximizer of `b ↦ α Φ_b − c_b` over `Finset.univ`.

- **`R14`.** For the second lemma:
  - (→) `le_antisymm (le_agentValue …) (ciSup_le hbr)`;
  - (←) `le_agentValue` for each `b`, then rewrite.

- **`R15`** (✓, 80 lines in `Mixture.lean`).
  - (⇐) If `a` is a BR at `α`, average the BR inequalities over `μ`:
    `E_μ(αΦ − c) ≤ αΦ_a − c_a`. But `α E_μΦ ≥ αΦ_a` and `E_μ c < c_a`, a contradiction.
  - (⇒) Apply `Proposition3.farkas_of_rowSum_eq_zero` with:
    - rows `R := Option {j // j ≠ a}` and columns `Fin 2`;
    - `D none = ![-1, 1]`, `d none = 0` (this row encodes `α ≥ 0`);
    - `D (some k) = ![Φ_k − Φ_a, −(Φ_k − Φ_a)]`, `d (some k) = c_k − c_a`.

    Every row has zero sum. A Farkas solution `w ≥ 0` gives `α := w 0 − w 1 ≥ 0`, which makes
    `a` a BR. A dual certificate `y` gives `∑ y_k(Φ_k − Φ_a) = y_none ≥ 0` and
    `∑ y_k (c_k − c_a) < 0`. Hence `∑ y_k > 0`. Normalize with `exists_stdSimplex_normalize`.
  - **Lean pitfalls found:**
    - (i) do not `set Φ := expTransfer M lam`: it made `isDefEq` time out;
    - (ii) do not write `hnot ⟨α, …⟩` against `lam ∉ curvatureSet M a`. Use `apply hnot; show ∃ α, …`;
    - (iii) inside `open Classical in`, apply `expectedUtility_le_of_forall_le` by tactic
      (`apply …; intro j; exact …`). The term-mode form timed out on the `Fintype` instance of
      the subtype.

- **`R16`.**
  - `ha` gives `α` with `αΦ_b − c_b ≤ αΦ_a − c_a`; with `Φ_a = Φ_b` this is `c_a ≤ c_b`.
  - Symmetrically `c_b ≤ c_a`.
  - Then `hM.noDominatedActions.cost_injective`.

- **`R18`** (→): a BR at `α` gives
  `(c_i − c_k)/(Φ_i − Φ_k) ≤ α ≤ (c_l − c_i)/(Φ_l − Φ_i)`. Cross-multiply (all four differences
  are `> 0`) to get the `r_{kil}` form.

- **`R18`** (←):
  - Take `α := 0` if `i` has no predecessor. Otherwise take
    `α := max_{k<i} (c_i − c_k)/(Φ_i − Φ_k) ≥ 0`, with `Finset.sup'`, or `ciSup` over the
    finite nonempty subtype.
  - For `k < i` the inequality is `α ≥ ratio`.
  - For `l > i`, the maximizing `k*` and the hypothesis for `(k*, l)` give
    `α ≤ (c_l − c_i)/(Φ_l − Φ_i)`.
  - For `i = 0` and `α = 0`, the BR inequality is `−c_l ≤ −c_0`, which is `hc.monotone`.
  - It needs neither `IsSetting` nor `0 ≤ c`.

- **`R19`.** Any BR share is `≥` every lower crossing. The `α` built in `R18` (←) is a BR and
  equals the supremum. Conclude with `IsLeast.csInf_eq`.

### 2.3 Other shared preliminaries (my files; deduplicated in the final report)

**Transform `φ_λ`.** `P*` overlaps with `PropPhi` (another writer). Where a `prop_phi_*` verdict
exists, a lemma may instead be derived from it.

```lean
-- P1 ✓ (all reals; prop_phi_f restricts to 0 ≤ y)
theorem curvedTransform_add (lam y s : ℝ) :
    curvedTransform lam (y + s) = curvedTransform lam s + Real.exp (lam * s) * curvedTransform lam y
-- P2 ✓
theorem curvedTransform_neg_right (lam y : ℝ) :
    curvedTransform lam (-y) = -curvedTransform (-lam) y
-- P4 (= part of prop_phi_d)
theorem curvedTransform_strictMono_lam {y : ℝ} (hy : 0 < y) :
    StrictMono fun l => curvedTransform l y
-- P5
theorem curvedTransform_monotone_lam {y : ℝ} (hy : 0 ≤ y) : Monotone fun l => curvedTransform l y
-- P6
theorem le_curvedTransform_of_nonneg {lam : ℝ} (hl : 0 ≤ lam) (y : ℝ) : y ≤ curvedTransform lam y
theorem curvedTransform_lt_self {lam y : ℝ} (hl : lam < 0) (hy : y ≠ 0) : curvedTransform lam y < y
-- P7 ✓ (Analytic.lean)
theorem curvedTransform_eq_dslope (lam y : ℝ) :
    curvedTransform lam y = dslope (fun t => Real.exp (t * y)) 0 lam
theorem analyticAt_curvedTransform (y l₀ : ℝ) : AnalyticAt ℝ (fun l => curvedTransform l y) l₀
theorem continuous_curvedTransform_lam (y : ℝ) : Continuous fun l => curvedTransform l y
-- P8 (= prop_phi_a, for every real y; interval integral)
theorem curvedTransform_eq_integral (lam y : ℝ) :
    curvedTransform lam y = ∫ s in (0 : ℝ)..y, Real.exp (lam * s)
-- P9
theorem convexOn_exp_mul_curvedTransform {y : ℝ} (hy : 0 ≤ y) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => Real.exp p.1 * curvedTransform p.2 y)
-- P10
theorem convexOn_curvedTransform_lam {y : ℝ} (hy : 0 ≤ y) :
    ConvexOn ℝ Set.univ (fun l => curvedTransform l y)
-- P11 (= prop_phi_d limits)
theorem tendsto_curvedTransform_atBot {y : ℝ} (hy : 0 < y) :
    Tendsto (fun l => curvedTransform l y) atBot (𝓝 0)
theorem tendsto_curvedTransform_atTop {y : ℝ} (hy : 0 < y) :
    Tendsto (fun l => curvedTransform l y) atTop atTop
-- P13
theorem curvedTransform_sub_taylor_isBigO (y : ℝ) :
    (fun l => curvedTransform l y - y - l / 2 * y ^ 2) =O[𝓝 0] (fun l => l ^ 2)
-- P14 (integral Taylor remainder; for cor_equal_means_nontrivial)
theorem curvedTransform_sub_self_eq (lam : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    curvedTransform lam y - y = lam * ∫ s in (0 : ℝ)..y, (y - s) * Real.exp (lam * s)
```

**Expected transfer `Φ`.**

```lean
-- F1, F2: DefinitionTests.expTransfer_nonneg, expTransfer_eq_zero_iff (move)
theorem expTransfer_pos (hr : ∀ j, 0 ≤ M.reward j) {a : A} (hR : 0 < expReward M a) (lam : ℝ) :
    0 < expTransfer M lam a
-- F3 (= part of prop_laplace_a)
theorem expTransfer_strictMono_lam (hr : ∀ j, 0 ≤ M.reward j) {a : A} (hR : 0 < expReward M a) :
    StrictMono fun l => expTransfer M l a
-- F4
theorem expTransfer_monotone_lam (hr : ∀ j, 0 ≤ M.reward j) (a : A) :
    Monotone fun l => expTransfer M l a
-- F5
theorem expReward_le_expTransfer (hr : ∀ j, 0 ≤ M.reward j) {lam : ℝ} (hl : 0 ≤ lam) (a : A) :
    expReward M a ≤ expTransfer M lam a
theorem expTransfer_lt_expReward (hr : ∀ j, 0 ≤ M.reward j) {lam : ℝ} (hl : lam < 0) {a : A}
    (hR : 0 < expReward M a) : expTransfer M lam a < expReward M a
-- F6 ✓ (first one; Analytic.lean)
theorem analyticAt_expTransfer (a : A) (l₀ : ℝ) : AnalyticAt ℝ (fun l => expTransfer M l a) l₀
theorem continuous_expTransfer_lam (a : A) : Continuous fun l => expTransfer M l a
theorem differentiable_expTransfer_lam (a : A) : Differentiable ℝ fun l => expTransfer M l a
-- F7 (deterministic technologies)
theorem payment_comp_reward_of_isDeterministic {y : A → ℝ} (h : IsDeterministic M y)
    (f : ℝ → ℝ) (a : A) : M.payment (fun j => f (M.reward j)) a = f (y a)
theorem expTransfer_of_isDeterministic {y : A → ℝ} (h : IsDeterministic M y) (lam : ℝ) (a : A) :
    expTransfer M lam a = curvedTransform lam (y a)
theorem nonneg_of_isDeterministic {y : A → ℝ} (h : IsDeterministic M y)
    (hr : ∀ j, 0 ≤ M.reward j) (a : A) : 0 ≤ y a
```

**Generic.**

```lean
-- X1 ✓ (Reduction.lean)
theorem convexOn_ciSup {ι : Type*} [Finite ι] [Nonempty ι] {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hs : Convex ℝ s) (hf : ∀ i, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x => ⨆ i, f i x)
-- X2: DefinitionTests.isLUB_CURat, isLUB_CUR, isLeast_minCurvedShare, minCurvedPayment_eq,
--     curvatureThreshold_coe, onLowerHullIncreasing_of_mem_curvatureSet (move)
```

The order lemmas `O1`–`O7` (stochastic dominance) are in `CorNever.md` and `PropJoint.md`. The
matrix lemmas `M1`–`M4` (Cauchy–Binet, total positivity) are in `ThmTp3.md` and `TpExamples.md`.
