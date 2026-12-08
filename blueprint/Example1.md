# Blueprint: DRT Example 1 (a non-monotone optimal contract)

Lean target: `example1` in `LinearContractTheory/Results/Example1.lean`.
Paper: DRT §1 (Example 1) and App. A.1.

## Statement

```lean
theorem example1 (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) :
    OPT M = 2597 / 880 ∧
      (∀ t, IsOptimalContract M t ↔ t = ![0, 0, 8/55, 216/55, 112/55, 0]) ∧
      (∀ a, Implements M ![0, 0, 8/55, 216/55, 112/55, 0] a ↔ a = 2) ∧
      (∀ a, M.agentUtility ![0, 0, 8/55, 216/55, 112/55, 0] a = 2/55) ∧
      ∀ t, Model.LimitedLiability t → M.BestResponse t 2 →
        (Monotone t ∨ Set.ncard {o | 0 < t o} < 3) → 112 / 55 < M.payment t 2
```

## Paper proof (DRT)

DRT give no proof; they say only that "the LP-based approach shows". App. A.1 states, also
without proof:
- all IC constraints are tight at `t*`;
- `a₃` (Lean `2`) wins the tie-break;
- no other action does as well;
- with monotonicity, or with `< 3` positive payments, `a₃` costs more than `2.04`.

## Exact data

Computed with python3 `fractions`; the script is
`/tmp/claude-1000/s/632937414102/scratchpad/bp/ex1.py`.

| action `a` | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| `R_a` | 161/80 | 7/2 | 399/80 | 407/80 |
| `c_a` | 0 | 1 | 2 | 11/5 |
| `welfare` | 161/80 | 5/2 | 239/80 | 231/80 |
| `payment t* a` | 2/55 | 57/55 | 112/55 | 123/55 |
| `profit t* a` | 1739/880 | 271/110 | **2597/880** | 2509/880 |

- **Other actions.** The best payoff for actions `0, 1, 3` is their welfare:
  `161/80, 5/2, 231/80`. All are `≤ 2541/880 < 2597/880`. No LP is needed for them:
  `profit_le_welfare` suffices.
- **LP dual certificate for action `2`.** For any `t ≥ 0` with `2` a best response,
  `payment t 2 ≥ 112/55`. Write `P_a := M.payment t a`. The multipliers on the IC constraints
  `P_2 − P_a ≥ c_2 − c_a` (for `a = 0, 1, 3`) are

  `y₀ = 9/11,  y₁ = 6/11,  y₃ = 8/11`  (all > 0),

  and the slack vector is

  `s = F₂ − ∑ y_a (F₂ − F_a) = (27/88, 45/88, 0, 0, 0, 2/11) ≥ 0`.

  So we have the identity

  `P₂ = ∑_j s_j t_j + 9/11 (P₂ − P₀) + 6/11 (P₂ − P₁) + 8/11 (P₂ − P₃)`
  `   ≥ 0 + 9/11·2 + 6/11·1 + 8/11·(−1/5) = 112/55`.
- **Uniqueness (complementary slackness).** Suppose `P₂ = 112/55`. Then every term is tight:
  - `s₀, s₁, s₅ > 0` force `t₀ = t₁ = t₅ = 0`;
  - `y_a > 0` forces all three IC constraints to be equalities;
  - the remaining 3×3 system has the unique solution `(t₂, t₃, t₄) = (8/55, 216/55, 112/55)`.

  So `P₂ = 112/55 ∧ BestResponse t 2 ∧ t ≥ 0 → t = t*`.
- **Last conjunct, without extra LPs.** `t*` is not monotone (`t*₄ = 112/55 > 0 = t*₅`) and has
  exactly 3 positive payments. So either shape constraint excludes `t = t*`, and hence
  `P₂ ≠ 112/55`, i.e. `P₂ > 112/55`.

  The auditors' sharper values (`23/9` for monotone contracts, attained at
  `(0, 0, 20/9, 124/45, 124/45, 124/45)`, and `11/5` for 2-sparse contracts, at `t₃ = 24/5`,
  `t₄ = 8/5`) were re-confirmed by vertex enumeration. The Lean statement only needs strictness,
  so they are not used.

## Proposed Lean route

**The whole proof below was checked** with `lake env lean` against the built `Definition.olean`.
It has no `sorry`, and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
The scratch file is `/tmp/claude-1000/s/632937414102/scratchpad/bp/Ex1Test.lean`.

1. **`ex1_payment`.** For every `t`, each `M.payment t a` is an explicit linear form. Prove it with
   `simp only [Model.payment, expectedUtility, Fin.sum_univ_six, hw]; norm_num`.
2. **`ex1_cert`.** The certificate above.
   - `linarith` finds the multipliers itself, from the instantiated IC hypotheses `hb 0`, `hb 1`,
     `hb 3` and `ht 0 … ht 5`.
   - For uniqueness, `funext j; fin_cases j <;> simp <;> linarith`.
3. **`ex1_R`, `ex1_U`.** Expected rewards, and agent utility `2/55` at `t*` for every action.
4. **`ex1_impl`.**
   - Every action is a best response at `t*`.
   - `profit t* b = welfare b − 2/55`, and `welfare` has a unique maximum at `2`.
   - So `Selected` forces `a = 2`. IR holds because `0 ≤ 2/55`.
5. **Main proof.**
   - `hpay`: for limited-liability `t` implementing `a`, we have `payoff ≤ 2597/880`, and equality
     forces `a = 2` and `P₂ = 112/55`. The case `a ≠ 2` uses `profit_le_welfare`; the case `a = 2`
     uses `ex1_cert`.
   - `OPT` follows from `isLUB_OPT.unique (IsGreatest.isLUB …)`, with membership from `t*`.
   - The optimal contract: `exists_implements` gives `a`, `hpay` gives `a = 2` and
     `P₂ = 112/55`, and `ex1_cert` gives `t = t*`.
   - The last conjunct is by contradiction, via uniqueness: use `hmono (4 ≤ 5)`, or
     `Set.ncard_le_ncard` with `{2,3,4} ⊆ {o | 0 < t* o}` and `Set.ncard_coe_finset`.

```lean
private theorem ex1_payment (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) (t : Fin 6 → ℝ) :
    M.payment t 0 = 3/8 * t 0 + 3/8 * t 1 + 1/4 * t 2 ∧
    M.payment t 1 = 3/8 * t 1 + 3/8 * t 2 + 1/4 * t 3 ∧
    M.payment t 2 = 3/8 * t 2 + 3/8 * t 3 + 1/4 * t 4 ∧
    M.payment t 3 = 3/8 * t 3 + 3/8 * t 4 + 1/4 * t 5 := by
  obtain ⟨-, -, hw⟩ := hM
  simp only [Model.payment, expectedUtility, Fin.sum_univ_six, hw]
  norm_num

private theorem ex1_cert (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) (t : Fin 6 → ℝ)
    (ht : Model.LimitedLiability t) (hb : M.BestResponse t 2) :
    112/55 ≤ M.payment t 2 ∧
      (M.payment t 2 = 112/55 → t = ![0, 0, 8/55, 216/55, 112/55, 0]) := by
  obtain ⟨p0, p1, p2, p3⟩ := ex1_payment M hM t
  have hc := hM.2.1
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  simp only [Model.agentUtility, hc, p0, p1, p2, p3] at h0 h1 h3
  norm_num at h0 h1 h3
  have := ht 0; have := ht 1; have := ht 2; have := ht 3; have := ht 4; have := ht 5
  refine ⟨by rw [p2]; linarith, fun heq => ?_⟩
  rw [p2] at heq
  funext j
  fin_cases j <;> simp <;> linarith

private theorem ex1_R (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) :
    expReward M 0 = 161/80 ∧ expReward M 1 = 7/2 ∧ expReward M 2 = 399/80 ∧
      expReward M 3 = 407/80 := by
  obtain ⟨p0, p1, p2, p3⟩ := ex1_payment M hM M.reward
  simp only [expReward, p0, p1, p2, p3]
  simp only [hM.1]
  norm_num

private theorem ex1_U (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) (a : Fin 4) :
    M.agentUtility ![0, 0, 8/55, 216/55, 112/55, 0] a = 2/55 := by
  obtain ⟨p0, p1, p2, p3⟩ := ex1_payment M hM ![0, 0, 8/55, 216/55, 112/55, 0]
  fin_cases a <;> simp [Model.agentUtility, p0, p1, p2, p3, hM.2.1] <;> norm_num

private theorem ex1_impl (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) (a : Fin 4) :
    Implements M ![0, 0, 8/55, 216/55, 112/55, 0] a ↔ a = 2 := by
  have hU := ex1_U M hM
  have hbr : ∀ b, M.BestResponse ![0, 0, 8/55, 216/55, 112/55, 0] b := fun b j => by
    rw [hU, hU]
  obtain ⟨R0, R1, R2, R3⟩ := ex1_R M hM
  have hP : ∀ b, M.profit ![0, 0, 8/55, 216/55, 112/55, 0] b = welfare M b - 2/55 := by
    intro b; have := hU b; simp only [Model.agentUtility] at this
    simp only [Model.profit, welfare, expReward]; linarith
  have hW : ∀ b, welfare M b ≤ welfare M 2 ∧ (welfare M b = welfare M 2 → b = 2) := by
    intro b; fin_cases b <;> simp [welfare, R0, R1, R2, R3, hM.2.1] <;> norm_num
  constructor
  · rintro ⟨⟨-, hsel⟩, -⟩
    have := hsel 2 (hbr 2); rw [hP, hP] at this
    exact (hW a).2 (le_antisymm (hW a).1 (by linarith))
  · rintro rfl
    refine ⟨⟨hbr 2, fun j _ => ?_⟩, ?_⟩
    · rw [hP, hP]; linarith [(hW j).1]
    · show (0:ℝ) ≤ _; rw [hU]; norm_num

theorem example1 (M : Model (Fin 4) (Fin 6)) (hM : IsExample1 M) :
    OPT M = 2597 / 880 ∧
      (∀ t, IsOptimalContract M t ↔ t = ![0, 0, 8/55, 216/55, 112/55, 0]) ∧
      (∀ a, Implements M ![0, 0, 8/55, 216/55, 112/55, 0] a ↔ a = 2) ∧
      (∀ a, M.agentUtility ![0, 0, 8/55, 216/55, 112/55, 0] a = 2/55) ∧
      ∀ t, Model.LimitedLiability t → M.BestResponse t 2 →
        (Monotone t ∨ Set.ncard {o | 0 < t o} < 3) → 112 / 55 < M.payment t 2 := by
  obtain ⟨R0, R1, R2, R3⟩ := ex1_R M hM
  have hc := hM.2.1
  have hz : HasZeroCostAction M.cost := ⟨0, by simp [hc]⟩
  -- payoff of any LL contract, by implemented action
  have hpay : ∀ t, Model.LimitedLiability t → ∀ a, Implements M t a →
      payoff M t ≤ 2597/880 ∧ (payoff M t = 2597/880 → a = 2 ∧ M.payment t 2 = 112/55) := by
    intro t ht a ha
    rw [payoff_eq ha]
    by_cases h2 : a = 2
    · subst h2
      have := (ex1_cert M hM t ht ha.1.1).1
      have e : M.profit t 2 = expReward M 2 - M.payment t 2 := rfl
      rw [e, R2]
      exact ⟨by linarith, fun h => ⟨rfl, by linarith⟩⟩
    · have hw := profit_le_welfare ha
      have hW : welfare M a ≤ 2541/880 := by
        fin_cases a <;> simp_all [welfare, hc] <;> norm_num
      exact ⟨by linarith, fun h => by linarith⟩
  have hstar : payoff M ![0, 0, 8/55, 216/55, 112/55, 0] = 2597/880 := by
    rw [payoff_eq ((ex1_impl M hM 2).2 rfl)]
    have := ex1_U M hM 2
    simp only [Model.agentUtility, hc] at this
    have e : M.profit ![0, 0, 8/55, 216/55, 112/55, 0] 2
        = expReward M 2 - M.payment ![0, 0, 8/55, 216/55, 112/55, 0] 2 := rfl
    rw [e, R2]; norm_num at this ⊢; linarith
  have hLL : Model.LimitedLiability ![(0:ℝ), 0, 8/55, 216/55, 112/55, 0] := by
    intro o; fin_cases o <;> simp <;> norm_num
  have hOPT : OPT M = 2597/880 := by
    refine (isLUB_OPT (M := M)).unique (IsGreatest.isLUB ⟨⟨_, hLL, hstar⟩, ?_⟩)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha⟩ := exists_implements hz ht
    exact (hpay t ht a ha).1
  refine ⟨hOPT, fun t => ⟨fun ⟨ht, hp⟩ => ?_, ?_⟩, ex1_impl M hM, ex1_U M hM, ?_⟩
  · obtain ⟨a, ha⟩ := exists_implements hz ht
    rw [hOPT] at hp
    obtain ⟨rfl, h2⟩ := (hpay t ht a ha).2 hp
    exact (ex1_cert M hM t ht ha.1.1).2 h2
  · rintro rfl; exact ⟨hLL, hstar.trans hOPT.symm⟩
  · intro t ht hb hshape
    obtain ⟨hle, heq⟩ := ex1_cert M hM t ht hb
    refine lt_of_le_of_ne hle fun h => ?_
    have := heq h.symm
    subst this
    rcases hshape with hmono | hcard
    · have := hmono (show (4 : Fin 6) ≤ 5 by decide)
      norm_num at this
    · have hsub : ((({2, 3, 4} : Finset (Fin 6)) : Set (Fin 6))) ⊆
          {o | 0 < (![0, 0, 8/55, 216/55, 112/55, 0] : Fin 6 → ℝ) o} := by
        intro o ho
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ho
        rcases ho with rfl | rfl | rfl <;> simp <;> norm_num
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_coe_finset] at this
      have h3 : ({2, 3, 4} : Finset (Fin 6)).card = 3 := by decide
      omega

```

## Depends on

- Results: none.
- Definition.lean:
  - `IsExample1`, `Implements`, `payoff`, `OPT`, `IsOptimalContract`, `welfare`, `expReward`;
  - `payoff_eq`, `exists_implements`, `profit_le_welfare`, `isLUB_OPT`.
- atlas: `Model.payment`, `agentUtility`, `profit`, `BestResponse`, `Selected`,
  `LimitedLiability`; `expectedUtility`.
- Mathlib:
  - `Fin.sum_univ_six` (the additive form of `Fin.prod_univ_six`), `fin_cases`, `linarith`;
  - `IsLUB.unique`, `IsGreatest.isLUB`;
  - `Set.ncard_le_ncard`, `Set.ncard_coe_finset`.

## Missing preliminaries

None. The local helpers (`ex1_payment`, `ex1_cert`, `ex1_R`, `ex1_U`, `ex1_impl`) are private to
the file.

## Notes and risks

- **Done in scratch.** It elaborates in a few seconds. When transplanting the code into the
  `module` file, keep the helpers `private` inside the `@[expose] public section`, or make them
  `theorem`s.
- **Robustness.** `linarith` finds the dual certificate automatically. If it ever times out,
  feed it the explicit combination:
  `9/11·(IC₀) + 6/11·(IC₁) + 8/11·(IC₃) + 27/88·t₀ + 45/88·t₁ + 2/11·t₅`.
- **Avoid `fin_cases` on goals that mention `profit`/`payoff` directly.** Index terms become
  `⟨k, _⟩` and break `rw`. The checked proof splits on `a = 2` instead.
- The statement is correct as written.
