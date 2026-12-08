# Blueprint: `PortLemma4` (port of DRT Lemma 4)

Lean file: `CurvedContracts/Results/PortLemma4.lean`. Source: DRT Lemma 4; PORTING #25 (G1).
Stage B original: `lemma4` in `LinearContractTheory/Results/Lemma4.lean`.

## `port_lemma4`

### Statement

Along an enumeration `e` of `curvedImpl M λ` (ordered by increasing `Φ(λ)`), for every `k < N_λ`:
`W_{e k} ≤ ∑_{i ≤ k} (R_{e i} − α_{e(i−1), e i}(λ)·Φ_{e i}(λ))`, where for `i = 0` the share is
`c_{e 0}/Φ_{e 0}(λ)`.

```lean
def port_lemma4 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ k : ℕ, k < Ncurved M lam →
      welfare M (e k) ≤
        ∑ i ∈ Finset.range (k + 1),
          (expReward M (e i) - chainShareCurved M lam e i * expTransfer M lam (e i))
```

### Expected verdict: **false**

Sources: the `-- EXPECTED FALSE` comment (witness P at `λ = ln 2`, `k = 1`: `W_{e 1} = 11/10`,
sum `= −6/65`); PORTING #25. Auditor C did not machine-check this one, but witness P is the same as
for `port_observation6`. All sources agree.

**Mechanism.** DRT's induction adds Obs 6 at each step, and Obs 6 fails (`PortObservation6.md`).
The port is equivalent to `∑_{i<k} (R_i − α_{i,i+1}Φ_i) ≥ 0`, which fails when a lower action has a
large `Φ/R` ratio.

### Witness P (exact)

Same model as `PortObservation6.md`:
- outcomes `x = (0, 3, 4)`;
- action 0: `¾δ₀ + ¼δ₄`, cost `0`; action 1: `δ₃`, cost `19/10`;
- `L = ln 2`, `Φ = (15/(4L), 7/L)`, `R = (1, 3)`, `W = (1, 11/10)`;
- `IsSetting`: as in `PortObservation6.md` (`PM_setting`).

**`curvedImpl PM L = univ`, so `Ncurved PM L = 2`.**
- *Action 0 at `α = 0`.* Utilities `(0, −19/10)`, so 0 is the **unique** best response. Hence
  `Selected` (`Model.selected_of_strict`) and IR (`0 ≥ 0`).
- *Action 1 at `α = 1`.* `U_1 − U_0 = (7 − 15/4)/L − 19/10 = 13/(4L) − 19/10 > 0`, since
  `L < 1 < 65/38` (`Real.log_two_lt_d9`, or `Real.log_lt_sub_one_of_pos`). So 1 is the unique best
  response, and IR holds: `U_1 > U_0 = 15/(4L) > 0`.
- Hence `curvedImpl = univ` and `Ncurved = (univ : Set (Fin 2)).ncard = 2` (`Set.ncard_univ`,
  `Nat.card_eq_fintype_card`).

**The enumeration.** Let `e : ℕ → Fin 2 := fun i => if i = 0 then 0 else 1`.
- `StrictMonoOn (fun i => Φ(e i)) (Iio 2)`: only the pair `0 < 1` matters, and
  `15/(4L) < 7/L`.
- `e '' Iio 2 = {0, 1} = univ = curvedImpl`.

**The claim at `k = 1` (`1 < 2`):**
- LHS `= W_{e 1} = W_1 = 3 − 19/10 = 11/10`.
- `i = 0`: `chainShareCurved = c_0/Φ_0 = 0`, so the term is `R_0 = 1`.
- `i = 1`: `chainShareCurved = indiffShareCurved 0 1 = (19/10)/(13/(4L)) = 38L/65`, so the term is
  `3 − (38L/65)(7/L) = −71/65`.
- The sum is `1 − 71/65 = −6/65 < 11/10`, which contradicts the claim.

### Lean route

1. Reuse the model and lemmas of `C_C_RefuteP.lean` (`PM`, `pay_P`, `expR_P`, `PM_setting`) and its
   computations `T0`, `T1` of `expTransfer PM L 0/1`. A shared witness module is recommended (see
   `PortObservation6.md`).
2. Prove `curvedImpl PM L = Set.univ`:
   - `ext b; fin_cases b`;
   - provide `⟨0, ⟨le_rfl, zero_le_one⟩, _⟩` and `⟨1, ⟨zero_le_one, le_rfl⟩, _⟩`;
   - prove `Implements` with
     `⟨Model.selected_of_strict (fun j hj => …), participates…⟩`;
   - unfold utilities with `agentUtility_curvedWage` (DefinitionTests, or a one-line local copy:
     `simp [Model.agentUtility, Model.payment, curvedWage]`).
3. `Ncurved PM L = 2`: `rw [Ncurved, h, Set.ncard_univ]; simp`.
4. Build `IsCurvedImplEnum PM L e`: `StrictMonoOn` by `Set.mem_Iio` / `interval_cases`; the image by
   `ext`.
5. Specialize the claim at `PM`, `PM_setting`, `L`, `e`, `k = 1`. Rewrite
   `Finset.sum_range_succ`, `chainShareCurved`, `indiffShareCurved`, `T0` and `T1`, then use
   `field_simp; norm_num` (as in `port_observation6_false`).

### Dependencies

- Stage C claims: none. (`port_observation6`'s witness is reused, not the claim.)
- Existing Lean: `audit/lean/C_C_RefuteP.lean` (model, payments, `IsSetting`, `Φ` at `log 2`).
- atlas: `Model.selected_of_strict`.
- Mathlib: `Real.log_two_lt_d9` (or `Real.log_lt_sub_one_of_pos`), `Set.ncard_univ`.

### Missing preliminaries

- The shared P-witness module (see `PortObservation6.md`).
- A small general lemma (shared with other refutations):
  ```lean
  theorem implements_of_strict_of_zero_cost [Fintype O] {M : Model A O} {t : O → ℝ} {a z : A}
      (ht : Model.LimitedLiability t) (hz : M.cost z = 0)
      (h : ∀ j, j ≠ a → M.agentUtility t j < M.agentUtility t a) : Implements M t a :=
    ⟨M.selected_of_strict h, M.participates_of_zero_cost ht hz ((M.selected_of_strict h).1)⟩
  ```

### Difficulty

Easy-medium, about 120 lines. All numbers are rational once `L` cancels in `α·Φ_1`. The only real
fact needed is `log 2 < 65/38`.
