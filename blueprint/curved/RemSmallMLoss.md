# Blueprint: `CurvedContracts/Results/RemSmallMLoss.lean` (main.tex Remark 32, last sentence, §7)

Writer: bpC.

---

## `rem_small_m_loss`

### Statement

Assume a setting with at most 3 outcomes, distinct rewards and a zero reward. Then every limited-liability contract that is monotone in the reward and pays `0` at the zero-reward outcome earns at most `CUR`.

```lean
def rem_small_m_loss : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    Fintype.card O ≤ 3 → Function.Injective M.reward → (∃ j, M.reward j = 0) →
      ∀ t : O → ℝ, Model.LimitedLiability t → IsRewardMonotone M.reward t →
        (∀ j, M.reward j = 0 → t j = 0) → payoff M t ≤ CUR M
```

### Expected verdict: **true**

- Not flagged; the docstring says "checked independently".
- B, D and E, round 2, each checked a Motzkin/Farkas sketch, with numerics: E on 33427 boundary contracts, D on 8344, B on 20000. No disagreement.

### Proof (simpler than the audits' Motzkin argument)

The audits perturb a boundary contract `t` in an "inward direction `d` with `(F_i − F_j)·d ≥ 0` for every tied rival `j`". The direction **`d = x − t`** always works:

  `(F_i − F_j)·(x − t) = (R_i − T_i) − (R_j − T_j) = π_i(t) − π_j(t) ≥ 0`,

because the principal's tie-break (`Selected`) makes `i` maximize profit among the agent's best responses. No Farkas or Motzkin step is needed.

Let `t_ε := (1 − ε)·t + ε·x` for `ε ∈ (0, 1)`.

**Step 1: shrinking keeps the implemented action, at a payoff `≥ (1 − ε)·payoff t`.** ✓ compiled (`bp/bpC/Shrink.lean`).
- The identities, valid for any contract and any `ε`:
  - `u_a(t_ε) = u_a(t) + ε π_a(t)` (✓ `agentUtility_shrink`);
  - `π_a(t_ε) = (1 − ε) π_a(t)` (✓ `profit_shrink`).
- Let `i` be implemented by `t` (`exists_implements`, A3 + limited liability). For each rival `j`:
  - if `u_j(t) < u_i(t)`, the strict inequality persists for small `ε` (continuity in `ε`);
  - if `u_j(t) = u_i(t)`, then `π_j(t) ≤ π_i(t)` (`Selected`), so `u_j(t_ε) ≤ u_i(t_ε)` for all `ε ≥ 0`.

  Hence `∀ᶠ ε in 𝓝[>] 0, BestResponse t_ε i` (✓ `eventually_bestResponse_shrink`).
- `t_ε` is limited-liability (convex combination of `t ≥ 0` and `x ≥ 0`). So `profit_le_payoff` (A3) gives `(1 − ε) π_i(t) ≤ payoff t_ε`.

**Step 2: if every `t_ε` is curved, then `payoff t ≤ CUR`** (✓ `payoff_le_CUR_of_shrink`).
- `payoff t_ε ≤ CUR` (`payoff_le_CUR`), so `(1 − ε) payoff t ≤ CUR` for all small `ε > 0`.
- Let `ε → 0⁺`: `le_of_tendsto`.

**Step 3: `t_ε` is curved for every `ε ∈ (0, 1)`.** Let `s = t_ε`. Then:
- (a) `s_j = 0` where `x_j = 0` (hypothesis on `t`);
- (b) `x_j < x_j' ⇒ s_j < s_j'` (`IsRewardMonotone` gives `t_j ≤ t_j'`, and `ε x_j < ε x_j'`);
- (c) `s_j > 0` where `x_j > 0`.

Now order `O` by reward: rewards are injective, so `letI := LinearOrder.lift' M.reward hinj`. Get `e : Fin (card O) ≃o O` (`Fintype.orderIsoFinOfCardEq O rfl`); then `x ∘ e` is `StrictMono`, and `x(e 0) = 0` (the minimum reward, since all are `≥ 0` and one is `0`). Case on `card O ∈ {1, 2, 3}`; `0` is excluded by the zero-reward outcome.
- **`card O = 1`.** The only outcome has `x = 0`, so `s = 0 = curvedWage M 0 0` (`curvedWage_zero_share`).
- **`card O = 2`.** `s(e 0) = 0` and `x(e 1) > 0`. Then `s = curvedWage M (s(e 1)/x(e 1)) 0`, which is linear (`curvedWage_zero`). This is also `prop_small_m_a`.
- **`card O = 3`.** `s ∘ e ∈ {u | u 0 = 0 ∧ 0 < u 1 ∧ u 1 < u 2}`, by (a), (c) and (b).
  - `prop_small_m_c` (`PropSmallM`), applied to `x ∘ e` (`x(e 0) = 0 < x(e 1) < x(e 2)`), gives `α ≥ 0` and `λ` with `s ∘ e = α φ_λ(x ∘ e)`.
  - Compose with `e.symm` to get `s = curvedWage M α λ`.

**Conclusion.** Step 2 with Step 3. Only `Model.LimitedLiability t` and `IsSetting` (A3, `x ≥ 0`) are used besides Step 3. E notes that `LimitedLiability` follows from the other hypotheses, which is harmless.

### Lean route

```text
theorem rem_small_m_loss_verdict : rem_small_m_loss := by
  intro A O _ _ M hM hcard hinj ⟨z, hz⟩ t hLL hmono h0
  refine payoff_le_CUR_of_shrink M hM hLL fun ε hε => ?_   -- ✓ scratch
  exact curved_of_card_le_three M hM.1 hcard hinj ⟨z, hz⟩ (shrink_props …)
```

**P-SMALL** `curved_of_card_le_three`:
- Transport through `Fintype.orderIsoFinOfCardEq` (Mathlib `Data/Finset/Sort.lean`), under the local instance `LinearOrder.lift' M.reward hinj` (Mathlib `Order/Basic.lean`).
- Split with `interval_cases (Fintype.card O)` after `Fintype.card_pos`.
- Keep the local `LinearOrder` instance scoped to this lemma, so that it does not clash with anything else.

### Dependencies

- `prop_small_m_c` (and optionally `prop_small_m_a`) (`PropSmallM`). The `⊇` direction needed rests on `prop_phi_h` (IVT on the ratio `φ_λ(x_1)/φ_λ(x_2)`, `PropPhi`'s `exists_curvedTransform_ratio`).
- ✓ P-SHRINK (scratch).
- `DefinitionTests`: `payoff_le_CUR`, `curvedWage_zero`, `curvedWage_zero_share`.
- Prelims: `exists_implements`, `profit_le_payoff`, `payoff_eq`, `payment_add`, `payment_smul`.

### Difficulty

Medium. The analytic core is done; what remains is the `Fin 3` transport bookkeeping and `prop_small_m_c`.

---

## Missing preliminaries

- ✓ **P-SHRINK** (`bp/bpC/Shrink.lean`, compiles):
  - `agentUtility_shrink (M) (t) (ε) (a) : M.agentUtility ((1 - ε) • t + ε • M.reward) a = M.agentUtility t a + ε * M.profit t a`;
  - `profit_shrink (M) (t) (ε) (a) : M.profit ((1 - ε) • t + ε • M.reward) a = (1 - ε) * M.profit t a`;
  - `eventually_bestResponse_shrink (M) (hi : Implements M t i) : ∀ᶠ ε in 𝓝[>] 0, M.BestResponse ((1 - ε) • t + ε • M.reward) i`;
  - `payoff_le_CUR_of_shrink (M) (hM : IsSetting M) (ht : Model.LimitedLiability t) (hcur : ∀ ε ∈ Set.Ioo 0 1, ∃ α λ, 0 ≤ α ∧ (1 - ε) • t + ε • M.reward = curvedWage M α λ) : payoff M t ≤ CUR M`.

  The shrink lemma is general: any contract whose shrinks toward `x` are curved earns at most `CUR`. It may also serve the `_ge3` claims (C round 2, §5(b): "`CUR ≥ MON = OPT` with a zero outcome and 3 outcomes").
- **P-SMALL** `curved_of_card_le_three (hr : ∀ j, 0 ≤ M.reward j) (hcard : Fintype.card O ≤ 3) (hinj : Function.Injective M.reward) (hz : ∃ j, M.reward j = 0) {s : O → ℝ} (h0 : ∀ j, M.reward j = 0 → s j = 0) (hpos : ∀ j, 0 < M.reward j → 0 < s j) (hlt : ∀ j j', M.reward j < M.reward j' → s j < s j') : ∃ α λ, 0 ≤ α ∧ s = curvedWage M α λ`.
