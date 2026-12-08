# Blueprint: main.tex Prop 5 (curved contracts with few outcomes)

Lean file: `CurvedContracts/Results/PropSmallM.lean`. Source: main.tex §2, Proposition 5 (a)–(c)
and its last sentence, which is stated in two readings.

| Claim | Expected verdict | Source |
|---|---|---|
| `prop_small_m_a` | true | not flagged |
| `prop_small_m_b` | true | not flagged |
| `prop_small_m_c` | true | not flagged |
| `prop_small_m_strict` | true, but trivially so | docstring; D_round1 E1, E_round1 S4 |
| `prop_small_m_strict_b` | true | E_round2 (E1 fixed in round 3); B_round3, D_round3, E_round3 |

The sources agree. `prop_small_m_strict_b` gained the positivity conjunct
`(∀ j, 0 < x j → 0 < t j)` in audit round 3; the statement above is the final one.

`C = curvedContractSet x = {t | ∃ α λ, 0 ≤ α ∧ t = fun j => α * φ_λ(x j)}`. Every set equality
below is `Set.ext` + `constructor`. On `Fin 2`/`Fin 3`, function equality is
`funext` + `Fin.forall_fin_two` or `Fin.forall_fin_succ` (or `fin_cases`).

---

## `prop_small_m_a` (`m = 2`, `x = (0, x₂)`)

```lean
def prop_small_m_a : Prop :=
  ∀ x : Fin 2 → ℝ, x 0 = 0 → 0 < x 1 →
    curvedContractSet x = linearContractSet x ∧
      linearContractSet x = {t | t 0 = 0 ∧ 0 ≤ t 1} ∧
      ∀ lam : ℝ,
        {t | ∃ α : ℝ, 0 ≤ α ∧ t = fun j => α * curvedTransform lam (x j)} = curvedContractSet x
```
**True.**
1. `linear = {t₀ = 0, t₁ ≥ 0}`.
   - `⊆`: `t₀ = α·0 = 0` and `t₁ = α x₁ ≥ 0`.
   - `⊇`: `α = t₁/x₁ ≥ 0`; check `t₀ = 0 = α·0` and `t₁ = (t₁/x₁)·x₁` (`div_mul_cancel₀`).
2. `curved = linear`.
   - `⊆`: `t = αφ_λ(x)` has `t₀ = 0` (`curvedTransform_zero_right`) and `t₁ = αφ_λ(x₁) ≥ 0`, so
     use 1.
   - `⊇`: `α x = α φ_0(x)`, so take `λ = 0`.
3. For fixed `λ`:
   - `⊆` is immediate.
   - `⊇`: `t = α φ_μ(x)` is matched by `α' = α φ_μ(x₁)/φ_λ(x₁) ≥ 0`, using `φ_λ(x₁) > 0`. The
     check at index 0 is `0 = 0`, and at index 1 it is `div_mul_cancel₀`.

Difficulty: easy.

## `prop_small_m_b` (`m = 2`, `0 < x₁ < x₂`)

```lean
def prop_small_m_b : Prop :=
  ∀ x : Fin 2 → ℝ, 0 < x 0 → x 0 < x 1 →
    curvedContractSet x = {t | 0 < t 0 ∧ t 0 < t 1} ∪ {0}
```
**True.**
- `⊆`: if `α = 0`, then `t = 0`. If `α > 0`, then `t₀ = αφ(x₀) > 0`, and `t₀ < t₁` because `φ_λ`
  is strictly increasing.
- `⊇`: `t = 0` is `α = 0`. For `0 < t₀ < t₁`, let `r = t₀/t₁ ∈ (0, 1)` and
  `ρ(λ) = φ_λ(x₀)/φ_λ(x₁)`.
  1. `ρ` is continuous. It is a quotient of continuous functions (`continuous_curvedTransform_lam`)
     with a nonvanishing denominator (`curvedTransform_pos`). Use `Continuous.div`.
  2. `ρ → 1` at `−∞` and `ρ → 0` at `+∞` (`prop_phi_h`'s limit lemmas). So
     `∃ a, ρ a ≤ r` (from the `atTop` limit and `0 < r`:
     `((tendsto_order.1 h).2 r hr).exists`), and `∃ b, r ≤ ρ b` (from `atBot` and `r < 1`).
  3. `mem_range_of_exists_le_of_exists_ge` (ℝ is preconnected) gives `λ` with `ρ λ = r`.
  4. Take `α = t₁/φ_λ(x₁) > 0`. Then `α φ_λ(x₁) = t₁` and `α φ_λ(x₀) = t₁ ρ(λ) = t₀`.

Difficulty: medium (needs the limits of `prop_phi_h`; strict monotonicity of `ρ` is not needed,
only continuity and the limits).

## `prop_small_m_c` (`m = 3`, `0 = x₁ < x₂ < x₃`)

```lean
def prop_small_m_c : Prop :=
  ∀ x : Fin 3 → ℝ, x 0 = 0 → x 0 < x 1 → x 1 < x 2 →
    curvedContractSet x = {t | t 0 = 0 ∧ 0 < t 1 ∧ t 1 < t 2} ∪ {0}
```
**True.** The same argument as (b) on the pair `(x₂, x₃)` (indices 1, 2; `x 1 > 0`), plus
`t₀ = αφ(0) = 0`.

Difficulty: medium. Factor the IVT step as a lemma shared by (b) and (c):
```lean
lemma exists_curvedTransform_ratio {y y' r : ℝ} (hy : 0 < y) (hyy' : y < y') (hr0 : 0 < r)
    (hr1 : r < 1) : ∃ lam, curvedTransform lam y / curvedTransform lam y' = r
```

## `prop_small_m_strict` (literal reading)

```lean
def prop_small_m_strict : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) → curvedContractSet x ⊂ monotoneContractSet x
```
**True, and trivially so** (the docstring says the hypothesis on `m` does no work).
1. `⊆`: for `t = αφ_λ(x)`, nonnegativity is `mul_nonneg hα (curvedTransform_nonneg (hx j))`.
   Reward-monotonicity is `x_j ≤ x_j' → αφ(x_j) ≤ αφ(x_j')` (monotone `φ`,
   `mul_le_mul_of_nonneg_left`).
2. Strict, via `Set.ssubset_iff_of_subset`. The witness is `fun _ => 1`, which is in
   `monotoneContractSet` (`0 ≤ 1`; monotone because constant). It is not curved: the indices
   `i₀ = ⟨0, _⟩ ≠ i₁ = ⟨1, _⟩` exist since `m ≥ 3` (`omega`). `1 = αφ(x_{i₀}) = αφ(x_{i₁})`
   forces `α ≠ 0` and `φ(x_{i₀}) = φ(x_{i₁})`, so `x_{i₀} = x_{i₁}` (injective `φ`) and `i₀ = i₁`
   (injective `x`), a contradiction.

Difficulty: easy.

## `prop_small_m_strict_b` (contextual reading)

```lean
def prop_small_m_strict_b : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) →
      curvedContractSet x ⊂
        {t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
          ∀ j j', x j < x j' → t j < t j'} ∪ {0}
```
**True.** Let `K` denote the right-hand class.

1. `⊆`. For `α = 0`, `t = 0 ∈ {0}`. For `α > 0`, `t = αφ_λ(x)`:
   - `x_j = 0` gives `t_j = 0`;
   - `x_j > 0` gives `t_j > 0`;
   - strict monotonicity follows from `strictMono_curvedTransform` and `mul_lt_mul_of_pos_left`.
2. **Witness** of strictness: `t_j = x_j + (if j = c then 1 else 0)`, where `c` is an index of the
   largest reward (`Finite.exists_max x`; `Fin m` is nonempty since `m ≥ 3`).
   - `t ∈ K`:
     - `x_j = 0` forces `j ≠ c`, because `x_c` is the maximum of at least two distinct
       nonnegative values and so `x_c > 0`. Hence `t_j = x_j = 0`.
     - `0 < x_j` gives `0 < x_j ≤ t_j`.
     - `x_j < x_j'` forces `j ≠ c` (`x_j < x_j' ≤ x_c`), so `t_j = x_j < x_j' ≤ t_j'`.
   - `t ∉ C`, i.e. it is not curved:
     - **Index choice.** There are distinct `a, b ≠ c` with `x_a, x_b > 0`. Let
       `Z = univ.filter (x · = 0)`; then `Z.card ≤ 1` (`Finset.card_le_one`, injective `x`). The
       positive set `P = univ.filter (0 < x ·)` is `Zᶜ` (rewards are `≥ 0`), so
       `P.card ≥ m − 1 ≥ 3` when `m ≥ 4`, and `P = univ` (card 3) when `m = 3` with all rewards
       positive. Then `(P.erase c).card ≥ 2`, and `Finset.one_lt_card` gives `a ≠ b`.
     - **The contradiction.** Suppose `t = αφ_λ(x)`. At `a`, `x_a = αφ_λ(x_a) = α x_a g(λx_a)`
       with `g(u) = φ_u(1)` (`curvedTransform_eq_mul_one` ✓), so `α g(λx_a) = 1`; likewise
       `α g(λx_b) = 1`. Hence `α ≠ 0` and `g(λx_a) = g(λx_b)`. `g` is injective
       (`strictMono_curvedTransform_one.injective` ✓), so `λx_a = λx_b`, and `λ = 0` because
       `x_a ≠ x_b`. Then `g(0) = 1` gives `α = 1`, so `t_c = φ_0(x_c) = x_c`. This contradicts
       `t_c = x_c + 1`.
3. Conclude with `Set.ssubset_iff_of_subset`.

Difficulty: medium (index bookkeeping on `Fin m`, about 70 lines). Alternative: in the
`m = 3`, all-positive branch, `c, a, b` can be the indices sorted by reward. The uniform card
argument above avoids two separate proofs.

## Dependencies

- Stage C claims: `prop_phi_h`, for the ratio limits used in (b) and (c). Use its limit lemmas
  directly; see PropPhi.md, which proposes stating them as API lemmas
  `tendsto_curvedTransform_ratio_atBot` and `tendsto_curvedTransform_ratio_atTop`, or putting
  `exists_curvedTransform_ratio` in `Prelims`.
- API (PropPhi.md): `curvedTransform_pos`, `curvedTransform_nonneg`,
  `strictMono_curvedTransform`, `continuous_curvedTransform_lam`, `curvedTransform_eq_mul_one` ✓,
  `strictMono_curvedTransform_one` ✓.
- Stage B / DefinitionTests / atlas: none.
- Mathlib: `mem_range_of_exists_le_of_exists_ge`, `tendsto_order`, `Set.ssubset_iff_of_subset`,
  `Finite.exists_max`, `Finset.card_le_one`, `Finset.one_lt_card`, `Finset.filter_card_add_filter_neg_card_eq_card`.

## Missing preliminaries

- `tendsto_curvedTransform_ratio_atBot {y y'} (hy : 0 < y) (hyy' : y < y') : Tendsto (fun l => curvedTransform l y / curvedTransform l y') atBot (𝓝 1)`
  and `…_atTop … (𝓝 0)`. These are the limit halves of `prop_phi_h`; put them in `Prelims` (or
  in PropPhi as public lemmas) so PropSmallM does not import PropPhi's verdict.
- `exists_curvedTransform_ratio` (above).

## Difficulty summary

`a` easy; `b` medium; `c` medium (same as `b`); `strict` easy; `strict_b` medium.
