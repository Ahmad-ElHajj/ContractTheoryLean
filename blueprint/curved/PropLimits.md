# Blueprint: main.tex Prop 4 (limits of the curved family)

Lean file: `CurvedContracts/Results/PropLimits.lean`. Source: main.tex §2, Proposition 4 (a)–(c)
and its last sentence. The file also has the companions `prop_limits_b_pos` and
`prop_limits_not_closed_iff`, added in fix pass 2.

| Claim | Expected verdict | Source |
|---|---|---|
| `prop_limits_a` | true | not flagged |
| `prop_limits_b` | **false** | `-- SUSPECT`; auditors B, D, E round 1 (F1), Lean refutations exist |
| `prop_limits_b_pos` | true | companion; B_round2, D_round2, E_round2 |
| `prop_limits_c` | true | not flagged |
| `prop_limits_not_closed` | **false** | `-- SUSPECT`; auditors B, D, E round 1 (F2), Lean refutations exist |
| `prop_limits_not_closed_iff` | true | companion; B_round2, D_round2, E_round2 |

The sources agree on every claim.

Notation: `x_max = maxReward x = ⨆ j, x j`. For a nonempty finite `O` it is attained
(`exists_eq_ciSup_of_finite`) and bounds every `x j` (`le_ciSup (Finite.bddAbove_range x) j`).

---

## `prop_limits_a`

```lean
def prop_limits_a : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => β * curvedTransform lam (x j)) (𝓝 0) (𝓝 (β * x j))
```
For fixed `β ≥ 0`, as `λ → 0`, the curved contract `β φ_λ(x_j)` tends to the linear contract
`β x_j`. **True.**

Proof: `λ ↦ φ_λ(y)` is continuous (`continuous_curvedTransform_lam y`, from
`hasDerivAt_curvedTransform_lam`), and `φ_0(y) = y`. So
`((continuous_curvedTransform_lam _).tendsto 0).const_mul β`, rewritten with
`curvedTransform_zero_left`. Easy.

## `prop_limits_b` (expected **false**)

```lean
def prop_limits_b : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => (β * lam * Real.exp (-(lam * maxReward x))) * curvedTransform lam (x j))
      atTop (𝓝 (if x j = maxReward x then β else 0))
```

**Refutation.** Witness: `O = Unit`, `x ≡ 0`, `β = 1`, `j = ()`.
- Hypotheses: `0 ≤ x ()` (`le_rfl`) and `0 ≤ 1`.
- `maxReward x = ⨆ _ : Unit, 0 = 0` (`simp [maxReward]`, `ciSup_const`).
- The function is `(1 * λ * e^0) * φ_λ(0) = 0` for every `λ` (`curvedTransform_zero_right`).
- The claimed limit is `if 0 = 0 then 1 else 0 = 1`. `tendsto_nhds_unique tendsto_const_nhds h`
  then gives `0 = 1`, a contradiction.

The failing conjunct is the limit at the top outcome: main.tex's proof divides out
`e^{−λ x_max} → 0`, which needs `x_max > 0`.

Existing machine-checked refutations against `CurvedContracts.Showcase` (names now in
`Definition`):
- `AuditB.not_prop_limits_b` (`blueprint/curved/audit/lean/B_Refute1.lean`, line 68);
- `AuditE.not_prop_limits_b` (`E_Scratch2.lean`, line 14);
- `not_prop_limits_b` (`D_Refute.lean`, line 9).

Port the B version as-is: replace `import CurvedContracts.Showcase` by the Result file's imports,
and keep its local `curvedTransform_zero_right` or use the API one. Verdict:
`theorem prop_limits_b_verdict : ¬ prop_limits_b`. Difficulty: easy.

## `prop_limits_b_pos`

```lean
def prop_limits_b_pos : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → 0 < maxReward x → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => (β * lam * Real.exp (-(lam * maxReward x))) * curvedTransform lam (x j))
      atTop (𝓝 (if x j = maxReward x then β else 0))
```
**True.** Let `X = x_max > 0`. For `λ > 0`, by `curvedTransform_of_ne` and `Real.exp_add`:

`βλe^{−λX}·(e^{λx_j} − 1)/λ = β(e^{−λ(X − x_j)} − e^{−λX})`.

1. `Tendsto.congr'` on `eventually_gt_atTop 0`, using the identity above (`field_simp`,
   `← Real.exp_add`, `ring_nf`).
2. `e^{−λX} → 0`: `Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hX)`
   (`fun l => exp (-(l * X))`).
3. Case `x_j = X`: `e^0 = 1`, limit `β(1 − 0) = β`.
   Case `x_j ≠ X`: `x_j < X` (`lt_of_le_of_ne (le_ciSup …)`), so `e^{−λ(X−x_j)} → 0` and the limit
   is `β(0 − 0) = 0`.

Difficulty: easy to medium (filter algebra, about 30 lines).

## `prop_limits_c`

```lean
def prop_limits_c : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 ≤ β → ∀ j,
    Tendsto (fun lam => (β * |lam|) * curvedTransform lam (x j)) atBot
      (𝓝 (if 0 < x j then β else 0))
```
**True.** For `λ < 0`, `|λ| = −λ` and `β|λ|(e^{λx} − 1)/λ = β(1 − e^{λx})`.
- If `x_j > 0`: `e^{λx_j} → 0` as `λ → −∞`
  (`Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hx)`), so the limit is `β`.
- If `x_j = 0` (`x_j ≥ 0` and not `> 0`): the function is `≡ 0` (`curvedTransform_zero_right`),
  so the limit is `0`.

Use `Tendsto.congr'` on `eventually_lt_atBot 0`. Difficulty: easy.

## `prop_limits_not_closed` (expected **false**)

```lean
def prop_limits_not_closed : Prop :=
  ∀ {O : Type} [Fintype O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 < β →
    (fun j => if x j = maxReward x then β else 0) ∉ curvedContractSet x ∧
      (fun j => if 0 < x j then β else 0) ∉ curvedContractSet x
```

**Refutation.** Witness (auditor B): `O = Unit`, `x ≡ 1`, `β = 1`.
- Hypotheses: `0 ≤ 1` and `0 < 1`.
- `maxReward x = 1`.
- The top-outcome bonus is `fun _ => if 1 = 1 then 1 else 0 = fun _ => 1`, and
  `1 = 1 * φ_0(1)`. So it is in `curvedContractSet x` with `α = 1`, `λ = 0`
  (`refine ⟨1, 0, zero_le_one, ?_⟩; funext; simp [hmax, curvedTransform]`).

The first conjunct (`∉`) fails. This is `AuditB.not_prop_limits_not_closed` (`B_Refute1.lean`,
line 77). Alternatives: `AuditE.not_prop_limits_not_closed` (`E_Scratch2.lean`, line 27) and
`not_prop_limits_not_closed` (`D_Refute.lean`, line 124). The main.tex-style witness
`O = Fin 2`, `x = (0, 1)` also works: the top bonus is `(0, 1) = 1 · x`. Difficulty: easy.

## `prop_limits_not_closed_iff`

```lean
def prop_limits_not_closed_iff : Prop :=
  ∀ {O : Type} [Fintype O] [Nonempty O] (x : O → ℝ), (∀ j, 0 ≤ x j) → ∀ β : ℝ, 0 < β →
    ((fun j => if x j = maxReward x then β else 0) ∉ curvedContractSet x ∧
        (fun j => if 0 < x j then β else 0) ∉ curvedContractSet x ↔
      ∃ j j', 0 < x j ∧ 0 < x j' ∧ x j ≠ x j')
```
**True.** Write `T` for the top bonus and `S` for the any-success bonus.

(⇐) Take `j, j'` with `0 < x j`, `0 < x j'`, `x j ≠ x j'`, and let `v < w` be the two values.
- `T ∉`: suppose `T = α φ_λ(x)`. The smaller value `v` satisfies `v < w ≤ X`, so its index `i_v`
  has `x_{i_v} ≠ X` and `T_{i_v} = 0 = α φ_λ(v)`. Since `φ_λ(v) > 0` (`curvedTransform_pos`),
  `α = 0`. But at an argmax `i*` (`exists_eq_ciSup_of_finite`, using `[Nonempty O]`),
  `T_{i*} = β = 0 · φ = 0`, contradicting `β > 0`.
- `S ∉`: `S_j = S_{j'} = β`, so `α φ_λ(x_j) = α φ_λ(x_j') = β > 0`. Then `α ≠ 0` and
  `φ_λ(x_j) = φ_λ(x_j')`, which contradicts `(strictMono_curvedTransform lam).injective`.

(⇒) Contrapositive: assume every two positive rewards are equal, and show `T ∈ C ∨ S ∈ C`.
- If no reward is positive, then `x ≡ 0` and `S = fun _ => 0 = 0 · φ_0(x)`, so `S ∈ C`
  (`α = 0`).
- Otherwise there is some `v = x_{j₀} > 0`, and every positive reward equals `v`. So every
  `x_j ∈ {0, v}`, and `X = v` (`le_antisymm (ciSup_le …) (le_ciSup … j₀)`). Then
  `T = (β/v) · x = (β/v) · φ_0(x)`, so `T ∈ C` with `α = β/v ≥ 0` and `λ = 0`: check `funext j`
  by cases `x_j = 0` and `x_j = v`.

Difficulty: medium-easy (about 50 lines, mostly case analysis).

## Dependencies

- Stage C claims: none needed. The API from PropPhi.md is used: `curvedTransform_of_ne`,
  `curvedTransform_zero_left/right`, `curvedTransform_pos`, `strictMono_curvedTransform`,
  `continuous_curvedTransform_lam`.
- Stage B / Prelims: none.
- Audit Lean: `B_Refute1.lean` (`not_prop_limits_b`, `not_prop_limits_not_closed`).
- Mathlib: `Real.tendsto_exp_neg_atTop_nhds_zero`, `Real.tendsto_exp_atBot`,
  `Filter.Tendsto.atTop_mul_const`, `Filter.Tendsto.atBot_mul_const`, `Filter.Tendsto.congr'`,
  `tendsto_nhds_unique`, `exists_eq_ciSup_of_finite`, `le_ciSup`, `Finite.bddAbove_range`,
  `ciSup_const`.

## Missing preliminaries

- `continuous_curvedTransform_lam (y) : Continuous fun l => curvedTransform l y` (PropPhi.md §B).
- `le_maxReward (x) (j) : x j ≤ maxReward x` and `exists_maxReward [Nonempty O] (x) : ∃ j, x j = maxReward x`.
  They are also used by PropExpost.

## Difficulty summary

`a` easy; `b` false, easy (port the existing refutation); `b_pos` easy to medium; `c` easy;
`not_closed` false, easy (port); `not_closed_iff` medium-easy.
