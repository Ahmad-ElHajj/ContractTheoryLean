# Blueprint: `CurvedContracts/Results/EqPayment.lean` (main.tex §6, eq. (3))

Writer: bpC. Scratch Lean: `/tmp/claude-1000/s/632937414102/scratchpad/curved/bp/bpC/` (`Prelims.lean`, `Shrink.lean`, `Instances.lean`, all compile with `lake env lean`).

This file is the base of §6: `eq_payment` gives main.tex's formula for `P_i(λ)`, and the lemmas proposed below (`payoff_le_curvedUtility`, `curvedUtility_le_payoff`) are used by `PropElasticity`, `CorLocal`, `ThmMlrp`, `CorCandidates`, `CorTwo`, `PropUsc` and the examples.

---

## 1. `eq_payment`

### Statement

For `λ ∈ Λ_i`, the minimal expected payment `P_i(λ)` (`minCurvedPayment`: the infimum of `α Φ_i(λ)` over the `α ≥ 0` that make `i` a best response) equals
`max (max_{k : Φ_k(λ) < Φ_i(λ)} (c_i − c_k)/(1 − ρ_{ki}(λ))) 0`. An empty maximum is Lean's `⨆ ∅ = 0`, which the outer `max · 0` absorbs.

```lean
def eq_payment : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (i : A) (lam : ℝ), lam ∈ curvatureSet M i →
      minCurvedPayment M lam i =
        max (⨆ k : {k : A // expTransfer M lam k < expTransfer M lam i},
          (M.cost i - M.cost k) / (1 - transferRatio M lam k i)) 0
```

### Expected verdict: **true**

- Module docstring: not flagged.
- Audits: B, D and E checked it numerically (B `carry.py`, 1499 instances); auditor A notes that the empty `⨆` is harmless.
- No source disagrees.

### Proof

Fix `λ ∈ Λ_i` and write `Φ_k = Φ_k(λ)`. Only `∀ j, 0 ≤ x_j` (from `IsSetting`) is used.

1. The best-response set is `S = {α ≥ 0 | ∀ k, f_k(α) ≥ 0}`, with `f_k(α) = α(Φ_i − Φ_k) − (c_i − c_k)` (`mem_curvatureSet_iff`, `agentUtility_curvedWage`).
2. `S` is nonempty (`λ ∈ Λ_i`). Its least element is `α_min = minCurvedShare M λ i` (`isLeast_minCurvedShare`), and `P_i = α_min Φ_i` (`minCurvedPayment_eq`, which needs `x ≥ 0`).
3. **Case `Φ_i = 0`.** With `x ≥ 0`, every `Φ_k ≥ 0` (`expTransfer_nonneg`), so no `k` has `Φ_k < Φ_i`. The index type is empty, so the right-hand side is `max 0 0 = 0`, and so is the left-hand side, `α_min · 0`.
4. **Case `Φ_i > 0`.** Let `g_k = (c_i − c_k)/(1 − Φ_k/Φ_i) = (c_i − c_k) Φ_i/(Φ_i − Φ_k)` for `Φ_k < Φ_i`, and `V = max (⨆ g) 0`.
   - `V ≤ α_min Φ_i`. By `max_iSup_le_iff`, it suffices that `0 ≤ α_min Φ_i` and `g_k ≤ α_min Φ_i` for each such `k`. The latter is `f_k(α_min) ≥ 0` multiplied by `Φ_i/(Φ_i − Φ_k) > 0`.
   - `α_min Φ_i ≤ V`. Set `α' = V/Φ_i ≥ 0` and show `α' ∈ S`; then `α_min ≤ α'`.
     - Pick any `α₀ ∈ S`. By the first bullet applied to `α₀`, `V ≤ α₀ Φ_i`, so `α' ≤ α₀`.
     - If `Φ_i − Φ_k ≤ 0`: `f_k` is antitone, so `f_k(α') ≥ f_k(α₀) ≥ 0`.
     - If `Φ_i − Φ_k > 0`: `α'(Φ_i − Φ_k) = V (1 − ρ_{ki}) ≥ g_k (1 − ρ_{ki}) = c_i − c_k`.

### Lean route

- Unfold `transferRatio`. Do the case split `Φ_i = 0` / `Φ_i > 0` with `(expTransfer_nonneg M hM.1 λ i).eq_or_lt`.
- Empty case: `IsEmpty {k // Φ_k < Φ_i}`, then `Real.iSup_of_isEmpty`.
- Main case: `le_antisymm`, both directions through `max_iSup_le_iff` (✓ below). For the second direction, `rw [minCurvedPayment_eq …]`, then `(isLeast_minCurvedShare M h).2 hα'`, `mul_le_mul_of_nonneg_right`, and `div_mul_cancel₀`.
- Field algebra: `field_simp` with `Φ_i ≠ 0` and `Φ_i − Φ_k ≠ 0`.

### Dependencies

- `DefinitionTests`: `mem_curvatureSet_iff`, `isLeast_minCurvedShare`, `minCurvedPayment_eq`, `expTransfer_nonneg`, `agentUtility_curvedWage`.
- Mathlib: `Real.iSup_of_isEmpty`, `ciSup_le_iff`, `Finite.bddAbove_range`, `le_ciSup`.

### Difficulty

Easy–medium. The only friction is the `⨆` over a subtype that depends on `λ`. Use `max_iSup_le_iff` rather than commuting `· * Φ_i` through `⨆`.

---

## 2. `eq_payment_value`

### Statement

For every `λ`, the best payoff with curvature `λ` (`CURat`: sup over `α ≥ 0`, ties broken for the principal) equals `U*(λ) = sup {U_a(λ) | λ ∈ Λ_a}` (`bestCurvedValue`). Moreover `CUR = ⨆_λ U*(λ)`.

```lean
def eq_payment_value : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    (∀ lam : ℝ, CURat M lam = bestCurvedValue M lam) ∧ CUR M = ⨆ lam : ℝ, bestCurvedValue M lam
```

### Expected verdict: **true**

- Module docstring: not flagged.
- Audits: D ("at an agent tie the principal picks the best `R − αΦ`"), E (argument and 400 random instances), B (1499 instances).

### Proof

Fix `λ`. Write `T(α) = curvedWage M α λ`, which is limited-liability for `α ≥ 0` (`limitedLiability_curvedWage`).

**(≤)** Let `α ≥ 0`.
- By A3 and `exists_implements`, `T(α)` implements some `a`, and `payoff = profit_a = R_a − α Φ_a` (`payoff_eq`, `profit_curvedWage`).
- `a` is a best response, so `λ ∈ Λ_a` and `α ≥ α_min(a)`.
- Since `Φ_a ≥ 0`, `profit_a ≤ R_a − α_min Φ_a = U_a(λ)` (`minCurvedPayment_eq`).
- Finally `U_a(λ) ≤ bestCurvedValue λ` by `le_csSup`; the set is finite, being contained in `Set.range (fun a => curvedUtility M λ a)`.

**(≥)** Let `λ ∈ Λ_a`.
- At `α_min(a)`, `a` is a best response (`isLeast_minCurvedShare`). By `profit_le_payoff` (A3, limited liability), `U_a(λ) = profit_a(T(α_min)) ≤ payoff(T(α_min)) ≤ CURat λ`.
- Then `csSup_le`. Its set is nonempty: some best response to `T(0) = 0` exists (`exists_selected`, `A` nonempty by A3), so some `a` has `λ ∈ Λ_a`.

Second conjunct: `CUR_eq_iSup_CURat` (`DefinitionTests`), rewritten with the first conjunct (`funext`).

### Lean route

Factor the two directions as reusable lemmas (proposed preliminaries P-EQ1, P-EQ2 below), then:

- `le_antisymm ((isLUB_CURat M λ).2 …) (csSup_le hne …)`;
- `Set.Finite.bddAbove` (finite: subset of the range over `A`).

### Dependencies

- `DefinitionTests`: `isLUB_CURat`, `CUR_eq_iSup_CURat`, `payoff_le_CUR`, `minCurvedPayment_eq`, `isLeast_minCurvedShare`, `profit_curvedWage`, `limitedLiability_curvedWage`.
- `LinearContractTheory.Prelims`: `profit_le_payoff`, `exists_implements`, `payoff_eq`.
- atlas: `Model.exists_selected`.

### Difficulty

Easy.

---

## Missing preliminaries (proposed; shared by §6 and §8)

✓ = compiled in scratch (`bp/bpC/Prelims.lean`).

- ✓ **P-MAX** `max_iSup_le_iff {ι} [Finite ι] (g : ι → ℝ) (a : ℝ) : max (⨆ k, g k) 0 ≤ a ↔ 0 ≤ a ∧ ∀ k, g k ≤ a`. Handles Lean's empty `⨆ = 0` uniformly; used by `eq_payment`, `thm_mlrp`, `cor_candidates`.
- **P-EQ1** `payoff_le_curvedUtility (hr : ∀ j, 0 ≤ M.reward j) {α λ} {a} (hα : 0 ≤ α) (h : Implements M (curvedWage M α λ) a) : λ ∈ curvatureSet M a ∧ payoff M (curvedWage M α λ) ≤ curvedUtility M λ a`.
- **P-EQ2** `curvedUtility_le_payoff (hM : IsSetting M) {λ a} (h : λ ∈ curvatureSet M a) : curvedUtility M λ a ≤ payoff M (curvedWage M (minCurvedShare M λ a) λ)`. Corollaries: `curvedUtility_le_CURat` and `curvedUtility_le_CUR`.
- **P-EQ3** `exists_mem_curvatureSet (hM : IsSetting M) (λ) : ∃ a, λ ∈ curvatureSet M a` (witness `α = 0`), and `zero_le_CURat (hM) (λ) : 0 ≤ CURat M λ` (the zero contract has payoff `R_a ≥ 0`).
- **P-EQ4** `minCurvedPayment_eq_of_isLeast (hr : ∀ j, 0 ≤ M.reward j) (h : IsLeast {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α λ) a} α₀) : minCurvedShare M λ a = α₀ ∧ minCurvedPayment M λ a = α₀ * expTransfer M λ a`. This is the workhorse of the examples (`IsLeast.csInf_eq` + `minCurvedPayment_eq`).
