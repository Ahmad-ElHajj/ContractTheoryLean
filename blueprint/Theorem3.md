# Blueprint: DRT Theorem 3 (the factor n is tight, even under MLRP)

Lean target: `theorem3` in `LinearContractTheory/Results/Theorem3.lean`.
Paper: DRT §5.1 (proof of Theorem 3, (6)–(8), and the remark that the optimal contract is
monotone); App. F.1 (Lemma 8, Claim 6).

## Statement

```lean
theorem theorem3 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧
        0 < ALG M ∧ (n - ε) * ALG M ≤ OPT M ∧ MON M = OPT M
```

Recall that `IsMLRPSetting M` unfolds to
`(IsSetting M ∧ Monotone M.reward ∧ EveryOutcomeReachable M) ∧ StrictMono M.reward ∧ MLRP M`.

## Paper construction (0-indexed, parameter `q` = DRT's `ε`)

The setting has full information: action `i` leads to outcome `i` surely.

| quantity | value |
|---|---|
| reward | `x_i = R_i = (q⁻¹)^i` |
| cost | `c_i = R_i − (i+1) + q·i` |
| welfare | `R_i − c_i = 1 + i(1 − q)` |
| indifference share | `α_{i−1,i} = 1 − q^i` |
| payoff at that share | `(1 − α_{i−1,i}) R_i = 1` |

- `OPT` is the full welfare, `n − q(n−1)`, extracted by paying `c_{n−1}` on outcome `n−1`.
- Lemma 8 gives `ALG ≤ 1`.
- The optimal contract `(0, …, 0, c_{n−1})` is monotone.

## Shared helper: the DRT family (proposed file `Results/DRTFamily.lean`)

Theorems 3 and 7, and probably Corollary 6 and Theorem 6, all use these `(R, c)`. Put the
real-number facts in one place. For `q : ℝ` and `i : ℕ`:

```lean
noncomputable def drtR (q : ℝ) (i : ℕ) : ℝ := q⁻¹ ^ i
noncomputable def drtC (q : ℝ) (i : ℕ) : ℝ := q⁻¹ ^ i - (i + 1) + q * i
```

Facts, all for `0 < q < 1`:
- **(F1)** `drtR q i = q * drtR q (i+1)`, hence `R_{i+1} − R_i = (1 − q) R_{i+1}`.
- **(F2)** `c_{i+1} − c_i = (1 − q)(R_{i+1} − 1)`. This is `> 0`, because
  `R_{i+1} > 1` by `one_lt_pow₀` and `one_lt_inv₀`.
- **(F3)** `drtC q 0 = 0`, `0 ≤ drtC q i`, and `drtC q` is `StrictMono`
  (`strictMono_nat_of_lt_succ`).
- **(F4)** `drtR q i − drtC q i = 1 + i(1 − q)`, which is `StrictMono` in `i`.
- **(F5) Step identity**, the heart of Lemma 8 and of `N = n` in Theorem 7:
  `(α R_{i+1} − c_{i+1}) − (α R_i − c_i) = (1 − q)(1 − (1 − α) R_{i+1})`.
- **(F6) Linear payoff bound.** If the agent weakly prefers `i+1` to `i` at share `α`, then by F5
  `(1 − α) R_{i+1} ≤ 1`. For `i = 0`: `(1 − α) R_0 = 1 − α ≤ 1` when `α ≥ 0`.

So every linear contract `α ≥ 0` earns `≤ 1`. Only the comparison with the predecessor is used,
not DRT's full Lemma 8.

## Proposed Lean route

1. **Choose the parameter** `q := min (1/2) (ε / (2n))`. Then `0 < q ≤ 1/2` and
   `q (n − 1) ≤ ε/2 < ε`.
2. **Model.**
   - `law i := StdSimplex.single i`;
   - `reward j := drtR q j`;
   - `cost i := drtC q i`;
   - `cost_nonneg` from F3.

   By `payment_eq_of_law_eq_single` (via atlas `expectedUtility_single`):
   - `M.payment t i = t i`;
   - `expReward M i = drtR q i`.
3. **`IsMLRPSetting`.**
   - Rewards nonnegative: `pow_nonneg`.
   - A1: `R` is `StrictMono` (`pow_lt_pow_right₀`), so injective. `R_a < R_b → a < b → c_a < c_b`
     by F3 composed with `Fin.val`.
   - A2: unique welfare maximizer `Fin.last`, by F4.
   - A3: `drtC q 0 = 0`.
   - `Monotone reward` from `StrictMono.monotone`.
   - Reachable: `(single j).weights j = 1`.
   - MLRP: with `c_a < c_{a'}` (so `a < a'`) and `j < j'`, the product
     `(single a').w j * (single a).w j'` is nonzero only if `j = a'` and `j' = a`, which is
     impossible. Use `simp [Finsupp.single_apply]` and split cases.
4. **`ALG ≤ 1`.**
   - Apply `isLUB_ALG.2`.
   - For `α ≥ 0`: `exists_implements` gives an implemented `i`, so `payoff = (1 − α) R_i` by
     `payoff_eq` and `profit_linearWage`.
   - If `i = 0`, F6 applies directly.
   - Otherwise apply F6 to `ha.1.1 (i−1)`, rewritten with `agentUtility_linearWage`.
   - Fin/ℕ bookkeeping: work with `(i : ℕ)` and the predecessor `⟨i − 1, _⟩`.
5. **`1 ≤ ALG`, hence `0 < ALG`.**
   - `α = 0` strictly implements action `0`: utilities are `−c_j < 0 = −c_0` for `j ≠ 0`. Use
     atlas `selected_of_strict`; IR is `0 ≤ 0`.
   - `payoff = R_0 = 1`. Then `isLUB_ALG.1 ⟨0, le_rfl, _⟩`.
6. **`OPT` and `MON`.** Write `n = k + 1`, via `obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'`.
   Let `t* := Pi.single (Fin.last k) (drtC q k)`.
   - `t*` has limited liability and is `Monotone`: if `o ≤ o'` and `o = last` then `o' = last`.
   - Agent utility: `0` at `last`, `−c_j ≤ 0` elsewhere. So `last` is a best response with
     utility `0`, and it maximizes welfare (F4).
   - `implements_of_full_extraction` then gives `Implements M t* last` and
     `payoff t* = welfare last = n − q(n−1)`.
   - `OPT ≤ welfare last` by `OPT_le_of_welfare_le` (see `Lemma5.md`).
   - `welfare last = payoff t* ≤ MON` by `isLUB_MON.1`.
   - `MON ≤ OPT` by `MON_le_OPT`.
   - Hence `MON = OPT = n − q(n−1)`.
7. **Ratio.**
   - If `n − ε ≤ 0`: `(n − ε)·ALG ≤ 0 ≤ OPT`.
   - Otherwise `(n − ε)·ALG ≤ n − ε ≤ n − q(n−1) = OPT`, by `ALG ≤ 1` and step 1.
     `nlinarith` handles this.

## Depends on

- Results: none, beyond the helper file `DRTFamily.lean`.
- Definition.lean:
  - `exists_implements`, `payoff_eq`, `profit_linearWage`, `agentUtility_linearWage`;
  - `isLUB_ALG`, `isLUB_OPT`, `isLUB_MON`.
- atlas: `expectedUtility_single`, `selected_of_strict`.
- Mathlib:
  - `StdSimplex.single`, `StdSimplex.weights_single`, `Finsupp.single_apply`;
  - `pow_lt_pow_right₀`, `one_lt_pow₀`, `one_lt_inv₀`, `strictMono_nat_of_lt_succ`;
  - `Fin.last`, `Pi.single`, `Nat.exists_eq_succ_of_ne_zero`.

## Missing preliminaries

- `payment_eq_of_law_eq_single {a o} (h : M.law a = StdSimplex.single o) (t : O → ℝ) :
  M.payment t a = t o`. Proof: `rw [Model.payment, h, expectedUtility_single]`. It generalizes
  `expReward_eq_of_law_eq_single` in `Observation3.md`.
- `OPT_le_of_welfare_le` (see `Lemma5.md`).
- `MON_le_OPT [Preorder O] : MON M ≤ OPT M`. Proof: `isLUB_MON.2`, rintro, then `isLUB_OPT.1`.
- `implements_of_full_extraction {t a} (hbr : M.BestResponse t a)
  (h0 : M.agentUtility t a = 0) (hmax : ∀ b, welfare M b ≤ welfare M a) :
  Implements M t a ∧ payoff M t = welfare M a`.
  - Proof: for any best response `j`, `0 = U_a ≤ U_j`, so
    `profit_j = welfare_j − U_j ≤ welfare_a = profit_a`. IR is `h0.ge`.
  - It is also used by Theorem 7.
- The `DRTFamily` helper above: `drtR`, `drtC` and facts F1–F6.

## Notes and risks

- **Medium-easy.** Everything is explicit. The only friction is `Fin n` versus `ℕ` indices and
  real powers.
- **Small `n`.** `n = 1` needs no special case: one action and one outcome, `OPT = MON = 1`,
  `ALG = 1`. MLRP is vacuous; A1 and A2 are trivial.
- **`MON = OPT`.** This is the new conjunct. It only needs `t*` to be monotone, which holds
  because it pays only at the top outcome.
