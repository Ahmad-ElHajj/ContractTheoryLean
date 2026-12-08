# Blueprint: `CurvedContracts/Results/CorNever.lean` (main.tex Cor 22, never-implementable actions)

Writer: bpB. Labels refer to `Sec4Reduction.md` §2. This file also defines the
**stochastic-dominance prelims `O1`–`O3`**. They are reused by `PropJoint.md` (`prop_joint_c`) and
likely by `PropOrders` (`prop_orders_a`).

| claim | verdict | difficulty |
|---|---|---|
| `cor_never` | TRUE | medium (needs `O1`) |

---

## `cor_never`

**Statement.**
- (1) Suppose a lottery `μ` over the other actions is strictly cheaper and its reward law
  first-order dominates that of `i`. Then `Λ_i = ∅`, and indeed no LL, reward-monotone contract
  makes `i` a best response.
- (2) `Λ_i = ∅` iff for every `λ` there is a mixture as in Prop 13(d).

```lean
open Classical in
def cor_never : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i : A,
    ((∃ μ : StdSimplex ℝ {j : A // j ≠ i},
        expectedUtility (fun j => M.cost j.val) μ < M.cost i ∧
          ∀ s : ℝ, survival M i s ≤ expectedUtility (fun j => survival M j.val s) μ) →
      curvatureSet M i = ∅ ∧
        ∀ t : O → ℝ, Model.LimitedLiability t → IsRewardMonotone M.reward t →
          ¬ M.BestResponse t i) ∧
    (curvatureSet M i = ∅ ↔ ∀ lam : ℝ, ∃ μ : StdSimplex ℝ {j : A // j ≠ i},
      expTransfer M lam i ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
        expectedUtility (fun j => M.cost j.val) μ < M.cost i)
```

**Expected verdict: TRUE.** Sources: the module docstring (not flagged); B_round1 l.253
("verified by hand, confirmed numerically"); PORTING #36 (the second sentence is a consequence
of the Prop 2 port).

**Proof.**
1. **Mixture law.** Let `q o := ∑_j μ_j F_j(o)`, the weights of the mixture. Then:
   - `∑_o q_o t_o = E_μ[E_j t]` (`Finset.sum_comm`, `Finset.mul_sum`);
   - `S_q(s) := ∑_{o : s < x_o} q_o = E_μ[S_j(s)]` (`Finset.sum_comm` inside the filter);
   - `∑_o q_o = 1`.
2. **(1b).** Suppose `t` is reward-monotone and `i` is a BR to `t`.
   - The hypothesis says `S_i(s) ≤ S_q(s)` for all `s`. By `O1`, `E_i t ≤ ∑_o q_o t_o = E_μ[E_j t]`.
   - BR: `E_j t − c_j ≤ E_i t − c_i` for all `j`. Average over `μ`
     (`expectedUtility_le_of_forall_le`, linearity as in `R15`):
     `E_μ[E_j t] − E_μ c ≤ E_i t − c_i`.
   - Combine: `E_i t − E_μ c ≤ E_i t − c_i`, i.e. `c_i ≤ E_μ c`. This contradicts `E_μ c < c_i`.
   - `LimitedLiability` is not needed.
3. **(1a).** Suppose `λ ∈ Λ_i`, via `α ≥ 0`. Then `curvedWage M α λ` is LL
   (`limitedLiability_curvedWage`, rewards `≥ 0`) and reward-monotone (`α ≥ 0`,
   `curvedTransform_strictMono`: `x_j ≤ x_j'` gives `φ(x_j) ≤ φ(x_j')`). Contradiction with (1b).
4. **(2).** `Set.eq_empty_iff_forall_notMem` and `R15` (`= prop_carry_d`) pointwise in `λ`. The
   `Fintype` instances agree: both statements use `open Classical in`.

**Dependencies:**
- `R15` (`prop_carry_d`, PropCarry; ✓ compiled in scratch);
- DefinitionTests `limitedLiability_curvedWage`, `curvedTransform_strictMono`;
- new lemma `O1`.

**Difficulty:** medium (mostly `O1`).

---

## Stochastic-dominance prelims (proposed for `CurvedContracts/Prelims.lean`)

Survival dominance is in **reward values**, with strict upper sets `{j | s < x_j}` (`survival`).
The contract `t` is **reward-monotone** (`IsRewardMonotone x t`: `x_j ≤ x_j' → t_j ≤ t_j'`; in
particular `t` is constant on reward ties). Stage B's
`Proposition3.sum_mul_le_of_firstOrderDominates` is for the **index** order and nonnegative
monotone `t`. With tied rewards the index tails are not survival events, so it does not apply
directly.

```lean
-- O1 (FOSD in reward survival; arbitrary-sign t, equal masses)
theorem sum_mul_le_of_survival_le {O : Type*} [Fintype O] (x : O → ℝ) {p q t : O → ℝ}
    (hmass : ∑ j, q j = ∑ j, p j)
    (hS : ∀ s : ℝ, ∑ j with s < x j, q j ≤ ∑ j with s < x j, p j)
    (ht : IsRewardMonotone x t) :
    ∑ j, q j * t j ≤ ∑ j, p j * t j
-- O2 (strict version; the contract is f ∘ x with f strictly monotone on the reward values)
theorem sum_mul_lt_of_survival_le {O : Type*} [Fintype O] (x : O → ℝ) {p q : O → ℝ}
    {f : ℝ → ℝ} (hmass : ∑ j, q j = ∑ j, p j)
    (hS : ∀ s : ℝ, ∑ j with s < x j, q j ≤ ∑ j with s < x j, p j)
    (hne : ∃ s : ℝ, ∑ j with s < x j, q j ≠ ∑ j with s < x j, p j)
    (hf : StrictMonoOn f (Set.range x)) :
    ∑ j, q j * f (x j) < ∑ j, p j * f (x j)
-- O3 (model form)
theorem expTransfer_le_of_rewardDominates {i k : A} (h : RewardDominates M i k) (lam : ℝ) :
    expTransfer M lam k ≤ expTransfer M lam i
theorem expTransfer_lt_of_rewardDominates (h : RewardDominates M i k)
    (hne : RewardLawsDiffer M i k) (lam : ℝ) : expTransfer M lam k < expTransfer M lam i
```

**Proof of `O1`: survival decomposition.**
- Analogue of Stage B `Proposition3.exists_tail_decomposition`, with strict reward indicators:
  there are `c₀ ∈ ℝ` and `z : O → ℝ` with `z ≥ 0` and
  `t_j = c₀ + ∑_k z_k · 1[x_k < x_j]` for every `j`.
- Then `∑_j p_j t_j = c₀ ∑ p + ∑_k z_k S_p(x_k)`. The same holds for `q`. Compare termwise (`hS`
  at `s = x_k`) and use `hmass`.

**Constructing the decomposition** (strong induction on `|{j | t'_j > 0}|`, mirroring
`exists_tail_decomposition`). Let `j₀` minimize `x` (`Finset.exists_min_image`), `c₀ := t_{j₀}`,
and `t' := t − c₀ ≥ 0` (reward-monotone). If `t' ≢ 0`:
- let `k₀` minimize `x` among `{t' > 0}`. Then `x_{k₀} > x_{j₀}`: equal rewards would force
  equal `t`;
- let `k₁ := argmax {x_j | x_j < x_{k₀}}`, a nonempty set since it contains `j₀`;
- then `1[x_{k₁} < x_j] = 1[x_{k₀} ≤ x_j]`: no reward value lies strictly between;
- subtract `t'_{k₀} · 1[x_{k₁} < ·]`. The result stays `≥ 0` and reward-monotone, and `k₀`
  leaves the positive set.

**Proof of `O2`: ε-trick.**
- Let `s₀` be the point with strict survival inequality. By `hS` it is `<`:
  `S_q(s₀) < S_p(s₀)`.
- `v⁻ := max {x_j | x_j ≤ s₀}` exists. Otherwise every `x_j > s₀`, and both survivals are the
  total masses, which are equal.
- `v⁺ := min {x_j | s₀ < x_j}` exists. Otherwise both survivals are `0`.
- Use `Finset.max'`/`min'` on the filtered image of `x`.
- `ε := f(v⁺) − f(v⁻) > 0` (`hf`).
- `g(y) := f(y) − ε·1[s₀ < y]` is monotone on `range x`. Values on the same side of `s₀` keep
  `f`'s order. Across `s₀`: `g(v') − g(v) ≥ f(v⁺) − ε − f(v⁻) = 0`.
- So `t' := g ∘ x` is `IsRewardMonotone` (ties `x_j = x_{j'}` give equal values, since `t'`
  factors through `x`). `O1` applies to it.
- Finally `E_p (f∘x) − E_q (f∘x) = (E_p t' − E_q t') + ε (S_p(s₀) − S_q(s₀)) > 0`.

`O2` is stated for `t = f ∘ x`, not for a `t` that is strictly increasing in `<`. A general
strictly monotone `t` need not be constant on reward ties, and `O1` needs `IsRewardMonotone`.
All uses are of the `f ∘ x` form (`φ_λ ∘ x`, `h ∘ x`).

**`O3`.** Apply `O1`/`O2` with `p = (M.law i).weights`, `q = (M.law k).weights` and
`f = curvedTransform lam` (strictly monotone: `curvedTransform_strictMono`).
`RewardDominates M i k` is exactly `hS`, and total masses are `1`. This gives `prop_orders_a`'s
first conjunct (PropOrders), and `D > 0` in `prop_joint_c`.

**Difficulty of `O1`–`O3`:** medium (about 120 lines; the decomposition induction is the bulk).
