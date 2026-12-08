# Blueprint: main.tex Prop 6 (ex-post affordability)

Lean file: `CurvedContracts/Results/PropExpost.lean`, with the claims `prop_expost` and
`prop_expost_convex`. Source: main.tex §2, Proposition 6 and its last sentence.

Both claims are **true**: neither is flagged, PORTING has no entry, and the audits checked
the guard `∃ j, 0 < x j` (B_round1 table: `x⁺_min` and `0/0`).

Key idea, used by main.tex's proof ("chord slope of a convex or concave function"). For `y > 0`,

`φ_λ(y)/y = φ_{λy}(1) =: g(λy)`  (`curvedTransform_eq_mul_one` ✓)

and `g` is strictly increasing with `g(0) = 1` (`strictMono_curvedTransform_one` ✓).
So `y ↦ φ_λ(y)/y` is increasing for `λ > 0` and decreasing for `λ < 0`; it is `> 1` for `λ > 0`
and `< 1` for `λ < 0`.

Notation: `X = maxReward x`, `m⁺ = minPosReward x = ⨅ j : {j // 0 < x j}, x j`. Under
`∃ j, 0 < x j`:
- `X` is attained, and `x j ≤ X` for every `j` (`exists_eq_ciSup_of_finite`, `le_ciSup`);
- `X > 0`;
- `m⁺` is attained at some `j₀` with `x j₀ > 0` (`exists_eq_ciInf_of_finite` on the nonempty
  finite subtype);
- `m⁺ ≤ x j` for every `j` with `x j > 0` (`ciInf_le (Finite.bddBelow_range _) ⟨j, hj⟩`).

---

## `prop_expost`

```lean
def prop_expost : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) →
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ j, α * x j ≤ x j) ∧
    ((∃ j, 0 < x j) → ∀ α lam : ℝ, 0 ≤ α →
      (0 < lam →
        ((∀ j, α * curvedTransform lam (x j) ≤ x j) ↔
          α ≤ maxReward x / curvedTransform lam (maxReward x)) ∧
        maxReward x / curvedTransform lam (maxReward x) ≤ 1) ∧
      (lam < 0 →
        ((∀ j, α * curvedTransform lam (x j) ≤ x j) ↔
          α ≤ minPosReward x / curvedTransform lam (minPosReward x)) ∧
        1 ≤ minPosReward x / curvedTransform lam (minPosReward x)))
```
Statement. Linear contracts with `α ≤ 1` never pay more than the reward. A curved contract pays at
most the reward at every outcome iff `α ≤ X/φ_λ(X)` (which is `≤ 1`) when `λ > 0`, and iff
`α ≤ m⁺/φ_λ(m⁺)` (which is `≥ 1`) when `λ < 0`.

**Verdict: true.**

Proof.
1. Linear part: `mul_le_of_le_one_left (hx j) hα1`.
2. `λ > 0`.
   - (⇒) Apply the hypothesis at an argmax `j*`: `αφ(X) ≤ X`, and `φ(X) > 0`, so
     `α ≤ X/φ(X)` (`le_div_iff₀`).
   - (⇐) Fix `j`.
     - If `x_j = 0`, both sides are `0` (`curvedTransform_zero_right`).
     - If `x_j > 0`: `αφ(x_j) ≤ (X/φ(X))·φ(x_j)` (`mul_le_mul_of_nonneg_right`), and
       `(X/φ(X))·φ(x_j) ≤ x_j` is equivalent to `φ(x_j)/x_j ≤ φ(X)/X`, i.e.
       `g(λx_j) ≤ g(λX)`. This follows from `strictMono_curvedTransform_one.monotone` and
       `λx_j ≤ λX`. In Lean, rewrite `φ(x_j) = x_j g(λx_j)` and `φ(X) = X g(λX)`, then
       `X/(X g(λX)) = 1/g(λX)`; finish with `div_le_iff₀` / `field_simp` and `nlinarith`, or
       `mul_le_mul`.
   - Bound: `X/φ(X) = 1/g(λX) ≤ 1` because `g(λX) ≥ 1 = g(0)` (`λX > 0`).
3. `λ < 0`, symmetric, with `m⁺` in place of `X`.
   - (⇒) Apply the hypothesis at `j₀`.
   - (⇐) If `x_j = 0`, trivial. If `x_j > 0`, then `m⁺ ≤ x_j`, so `λx_j ≤ λm⁺` (`λ < 0`) and
     `g(λx_j) ≤ g(λm⁺)`. Hence `α φ(x_j) ≤ (m⁺/φ(m⁺)) x_j g(λx_j) ≤ x_j`.
   - Bound: `g(λm⁺) ≤ 1` gives `m⁺/φ(m⁺) = 1/g(λm⁺) ≥ 1`.

Difficulty: medium-easy (about 60 lines; mostly `iSup`/`iInf` bookkeeping on a finite type and a
subtype). Risk: `minPosReward` is an `iInf` over the subtype `{j // 0 < x j}`, which needs
`Nonempty` from the guard and `Finite` (`Subtype.finite`). `IsSetting` is not involved.

## `prop_expost_convex`

```lean
def prop_expost_convex : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → (∃ j, 0 < x j) →
    ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∀ α : ℝ, 1 - δ < α → maxReward x < α * curvedTransform lam (maxReward x)
```
**True.** `X > 0` and `λ > 0`, so `φ_λ(X) = X g(λX) > X > 0`. Take `δ = 1 − X/φ_λ(X) > 0`
(`div_lt_one`). If `α > 1 − δ = X/φ(X)`, then `αφ(X) > X` (`div_lt_iff₀`). There is no sign
condition on `α`; it is not needed.

Difficulty: easy.

## Dependencies

- Stage C claims: none. The API (PropPhi.md §A–B) supplies `curvedTransform_eq_mul_one` ✓,
  `strictMono_curvedTransform_one` ✓, `curvedTransform_pos`, `curvedTransform_zero_right`, and
  `le_curvedTransform` (`λ ≥ 0` gives `y ≤ φ_λ(y)`).
- Stage B / DefinitionTests / atlas: none.
- Mathlib: `exists_eq_ciSup_of_finite`, `exists_eq_ciInf_of_finite`, `le_ciSup`, `ciInf_le`,
  `Finite.bddAbove_range`, `Finite.bddBelow_range`, `le_div_iff₀`, `div_le_one`, `div_lt_iff₀`.

## Missing preliminaries

- `le_maxReward`, `exists_maxReward` (shared with PropLimits). Also
  `minPosReward_le {x} {j} (hj : 0 < x j) : minPosReward x ≤ x j` and
  `exists_minPosReward (h : ∃ j, 0 < x j) : ∃ j, 0 < x j ∧ x j = minPosReward x`.
- Optionally, `curvedTransform_div_self (hy : 0 < y) : curvedTransform lam y / y = curvedTransform (lam*y) 1`.

## Difficulty summary

`prop_expost` medium-easy; `prop_expost_convex` easy.
