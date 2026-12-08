# Blueprint: DRT Proposition 5 (the optimal contract with two actions)

Lean target: `proposition5` in `LinearContractTheory/Results/Proposition5.lean`.
Paper: DRT App. C, Proposition 5 (uses Lemma 6).

## Statement

```lean
open Classical in
theorem proposition5 (M : Model (Fin 2) O) (hM : IsSetting M) (h₀ : M.cost 0 = 0)
    (hopt : ∃ t, IsOptimalContract M t ∧ Implements M t 1) :
    ∃ j, (∀ j', (M.law 1).weights j' * (M.law 0).weights j ≤
        (M.law 1).weights j * (M.law 0).weights j') ∧
      IsOptimalContract M (Pi.single j (M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j))) ∧
      Implements M (Pi.single j (M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j))) 1
```

## Paper proof (DRT)

Lemma 6 gives an optimal contract with a single positive payment `p_j`. The IC constraint against
`a₁` is tight, so `p_j = c / (F_{2,j} − F_{1,j})`. The expected payment is then
`c / (1 − F_{1,j}/F_{2,j})`, which is smallest when `j` maximizes `F_{2,j}/F_{1,j}`.

## Proposed Lean route

Lemma 6 is not needed. A one-line dual certificate (preliminary **P5**) bounds the payment of every
IC contract directly. Write `F₀ = M.law 0`, `F₁ = M.law 1`, `c = M.cost 1`, and
`P_b(t) = M.payment t b`.

1. **`c > 0` and `R₁ > R₀`.** From A1 (`hM.2.1`): `R` is injective. `R₁ < R₀` would force
   `c < c₀ = 0`, which contradicts `cost_nonneg`. So `R₀ < R₁` and `0 = c₀ < c` (**P3**).
2. **Some outcome favours action 1.** Take `t` from `hopt`. IC of `t` at `1` against `0` reads
   `P₁(t) − P₀(t) ≥ c > 0`, that is `∑_k (F₁ k − F₀ k) t k > 0` with `t ≥ 0`. So some `k` has
   `F₀ k < F₁ k` (use the contrapositive of `Finset.sum_nonpos`).
3. **Choose `j`.** Let `S = {k | 0 < F₀ k + F₁ k}` and `g k = F₁ k / (F₀ k + F₁ k)`. Take `j`
   with `Finset.exists_max_image S g` (`S ∋ k` is nonempty). The cross-multiplied maximality
   `F₁ j' F₀ j ≤ F₁ j F₀ j'`:
   - for `j' ∈ S`, it follows from `g j' ≤ g j` via `div_le_div_iff₀`;
   - for `j' ∉ S`, both weights vanish and it reads `0 ≤ 0`.

   `g j ≥ g k > 1/2` gives `Δ := F₁ j − F₀ j > 0`.
4. **The contract.** Let `v = c / Δ ≥ 0` and `t* = Pi.single j v`. By **P1**,
   `P_b(t*) = F_b j · v`, and agent utilities are `U(1) = F₁ j v − c = F₀ j v = U(0) ≥ 0`. So
   both actions are best responses (a tie), and `Participates 0 t* 1` holds.
5. **Tie-break.** `Selected t* 1` needs `profit t* 0 ≤ profit t* 1`, which is
   `R₀ ≤ R₁ − c = welfare M 1`. Proof:
   - the zero contract implements `0` (only `0` has zero cost, by step 1);
   - so `R₀ = payoff M 0 ≤ OPT` (`payoff_eq`, `isLUB_OPT.1`);
   - and `OPT = payoff M t = profit t 1 ≤ welfare M 1` (`payoff_eq`, `profit_le_welfare`).
6. **Optimality.** **P5** (with `a := 1`, `b := 0`, `k := j`, using step 3's maximality) gives
   `F₀ j P₁(t) ≤ F₁ j P₀(t)`. With IC `P₀(t) ≤ P₁(t) − c` this gives
   `F₁ j c ≤ Δ P₁(t)`, so `P₁(t*) = F₁ j v ≤ P₁(t)`. Hence
   `payoff t* = profit t* 1 ≥ profit t 1 = OPT`. The upper bound `payoff t* ≤ OPT` is
   `isLUB_OPT.1`. Limited liability of `t*` is `Pi.single_nonneg`.

## Depends on

- Results: none (DRT's Lemma 6 is bypassed).
- Definition.lean: `payoff_eq`, `isLUB_OPT`, `profit_le_welfare`, `exists_implements`.
- atlas: `Model.bestResponse_iff`, `Model.payment_const`, `Model.cost_nonneg`.
- Mathlib: `Finset.exists_max_image`, `div_le_div_iff₀`, `Pi.single_apply`,
  `Finset.sum_ite_eq'`, `Pi.single_nonneg`.

## Missing preliminaries

- **P1** `payment_single [DecidableEq O] (M : Model A O) (j : O) (v : ℝ) (a : A) :
  M.payment (Pi.single j v) a = (M.law a).weights j * v`.
- **P3** `NoDominatedActions.cost_lt_iff (h : NoDominatedActions R c) : c a < c b ↔ R a < R b`
  and `NoDominatedActions.cost_injective (h) : Function.Injective c`.
- **P5** (one-constraint dual certificate):
  ```lean
  theorem weights_mul_payment_le [Fintype O] {M : Model A O} {t : O → ℝ}
      (ht : Model.LimitedLiability t) {a b : A} {k : O}
      (hk : ∀ j, (M.law a).weights j * (M.law b).weights k ≤
        (M.law a).weights k * (M.law b).weights j) :
      (M.law b).weights k * M.payment t a ≤ (M.law a).weights k * M.payment t b
  ```
  The proof multiplies `hk j` by `t j ≥ 0` and sums (`Finset.mul_sum`, `Finset.sum_le_sum`).

## Notes and risks

- `Pi.single` is elaborated with the classical `DecidableEq O` (`open Classical in`). **P1**
  should take `[DecidableEq O]` as an instance argument so that it unifies with the classical
  instance.
- The witness `j` must be chosen with care. An outcome with `F₀ j = F₁ j = 0` satisfies the
  maximality clause vacuously, but its contract is `0` (since `c / 0 = 0`), which implements
  action `0`. The choice in step 3 avoids this.
- The tie in step 4 is essential. Implementation relies on the principal-favourable tie-break and
  on `welfare 1 ≥ R₀`, which comes from the optimality of `t`.
- Difficulty: medium (short, but several small case splits).
