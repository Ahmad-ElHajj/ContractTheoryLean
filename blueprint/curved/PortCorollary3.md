# Blueprint: `PortCorollary3` (port of DRT Corollary 3)

Lean file: `CurvedContracts/Results/PortCorollary3.lean`. Source: DRT Cor 3; PORTING #16 (G1).
Stage B original: `corollary3` in `LinearContractTheory/Results/Corollary3.lean`, with the
helpers `Corollary3.minShare_succ` and the others listed in `blueprint/Corollary3.md`.

## `port_corollary3`

### Statement

Let `e` enumerate `curvedImpl M λ` by increasing `Φ`. Then the least implementing share is:
- for `i ≥ 1`, the indifference share with the previous action, `α_{e i}(λ) = α_{e(i−1), e i}(λ)`;
- for `i = 0`, `c_{e 0}/Φ_{e 0}(λ)`.

```lean
def port_corollary3 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (e : ℕ → A), IsCurvedImplEnum M lam e → ∀ i : ℕ, i < Ncurved M lam →
      minShareCurved M lam (e i) = chainShareCurved M lam e i
```

Notation:
- `minShareCurved M lam a = sInf {α ∈ Icc 0 1 | Implements M (cw α lam) a}`;
- `chainShareCurved M lam e i = if i = 0 then c (e 0)/Φ (e 0) else indiffShareCurved M lam (e (i−1)) (e i)`;
- `indiffShareCurved a a' = (c a' − c a)/(Φ a' − Φ a)`.

### Expected verdict: **true**

- The file docstring says true.
- PORTING #16: likely true; checked on 4000 random instances. Its argument: "the infimum is the crossing with the previous envelope action, whichever way the principal breaks the tie there".
- Auditor C, round 1: T (proof sketch; random tests: 0 failures).

All sources agree.

**Subtlety.** `minShareCurved` is an **infimum, which need not be attained**: on witness W,
action 1 is implemented on `(α*, 1]` only. The proof must therefore not assume that `e i` is
implemented at `α_{e i}`. Stage B's `Corollary1.minShare_mem`, "the infimum is attained", is
false for curved contracts. The proof below never uses attainment.

### Proof

Notation: `Φ = expTransfer M lam`, `c = M.cost`, `ms = minShareCurved M lam`. Fix the zero-cost
action `z` (A3).

**Basic facts.**
- (F1) `0 ≤ ms a`.
- (F2) If `α ∈ [0, 1]` implements `a`, then `ms a ≤ α`.
- (F3) If `a ∈ curvedImpl` and every implementing `α ∈ [0, 1]` is `≥ β`, then `β ≤ ms a`.
- (F4) If `a ∈ curvedImpl` and `ms a < β`, then some implementing `α ∈ [0, 1]` has `α < β`.
- (Mono) If `a` is a best response at `α`, `a'` is a best response at `α'`, and `α < α'`, then `Φ_a ≤ Φ_{a'}`.
- (Ex) Every `β ≥ 0` implements some action, by A3 and limited liability of `cw β λ`.

**Case `i = 0`.** We show `e 0 = z` and `ms z = 0`. Then the right side is
`c z/Φ z = 0/Φ z = 0` by `zero_div`, with no need for `Φ z ≠ 0`.
1. `z` is implemented at `α = 0`. By (Ex), some `y` is implemented at `0`. Being a best response at `0`, `y` satisfies `−c_y ≥ −c_z = 0`, so `c_y = 0` and `y = z` (`eq_of_cost_eq_zero`). Hence `z ∈ curvedImpl`, and by (F1), (F2): `ms z = 0`.
2. `Φ_z ≤ Φ_b` for every `b ∈ curvedImpl`. Say `b` is a best response at `α_b ≥ 0`. Then `α_b Φ_b − c_b ≥ α_b Φ_z − c_z`, so `α_b(Φ_b − Φ_z) ≥ c_b ≥ 0`.
   - If `α_b > 0`, then `Φ_b ≥ Φ_z`.
   - If `α_b = 0`, then `c_b ≤ 0`, so `b = z`.
3. Write `z = e k` with `k < N`. Step 2 gives `Φ_{e k} ≤ Φ_{e 0}`, so `k ≤ 0` (`StrictMonoOn.le_iff_le`), and `e 0 = z`.

**Case `i = j + 1`.** Let `a = e j`, `b = e (j+1)` and `s = (c_b − c_a)/(Φ_b − Φ_a)`. We have `Φ_a < Φ_b`.
- (BRa) If `a` is a best response at `α`, then `α ≤ s`, because `α(Φ_b − Φ_a) ≤ c_b − c_a`.
- (BRb) If `b` is a best response at `α`, then `s ≤ α`.

*`s ≤ ms b`:* by (F3) and (BRb).

*`ms b ≤ s`:*
1. It suffices to show `∀ β < ms b, β ≤ s` (`le_of_forall_lt_imp_le_of_dense`).
2. Take such a `β` and suppose `β > s`.
3. `ms a ≤ s`. Take any implementing `α_a`: `ms a ≤ α_a` by (F2), and `α_a ≤ s` by (BRa).
4. Hence `β ∈ [0, 1]`: `β > s ≥ ms a ≥ 0`, and `β < ms b ≤ α_b ≤ 1`.
5. Let `y` be implemented at `β` (Ex). Then `y ∈ curvedImpl`, say `y = e k`.
6. By (F4), using `ms a ≤ s < β`, some `α_a < β` implements `a`. Then (Mono) gives `Φ_a ≤ Φ_y`.
7. Any implementing `α_b` satisfies `α_b ≥ ms b > β`. Then (Mono) gives `Φ_y ≤ Φ_b`.
8. Hence `j ≤ k ≤ j + 1`, so `y ∈ {a, b}`.
   - If `y = a`, then (BRa) at `β` gives `β ≤ s`. Contradiction.
   - If `y = b`, then (F2) at `β ∈ [0, 1]` gives `ms b ≤ β`. Contradiction.

### Transformed-model reuse

| Stage B ingredient | On `G_λ = transformedModel M λ` | Plan |
|---|---|---|
| `expReward_le_of_bestResponse_linearWage` (no hypotheses) | transfers: `BestResponse` and `linearWage` are definitional on `G_λ` | **reused** as (Mono) ✓ |
| `exists_implements` | stated on `M` directly (LL + A3) | reused on `M` |
| `Corollary3.cost_zero`, `minShare_zero` (A1 on `(R, c)`) | A1 fails on `(Φ, c)` | adapted: step 2 of case `i = 0` uses only best responses and `c ≥ 0` |
| `Corollary1.minShare_mem` (the infimum is attained) | **false** for curved contracts (witness W) | avoided |
| `corollary1` part 1 (used in `Corollary3.minShare_succ`) | `port_corollary1` is **false** | replaced by steps 5–8 (sandwich by (Mono) and the enumeration) |
| `IsSetting G_λ` in general | A1 and A2 fail | not needed |

### Lean route (case `i ≥ 1` compiled in scratch ✓, `bp/bpD/Prelim2.lean`)

```lean
theorem expTransfer_le_of_bestResponse_curvedWage {lam α α' : ℝ} (hαα' : α < α') {a a' : A}
    (ha : M.BestResponse (curvedWage M α lam) a) (ha' : M.BestResponse (curvedWage M α' lam) a') :
    expTransfer M lam a ≤ expTransfer M lam a' :=
  expReward_le_of_bestResponse_linearWage (M := transformedModel M lam) hαα' ha ha'

theorem minShareCurved_nonneg (lam : ℝ) (a : A) : 0 ≤ minShareCurved M lam a :=
  Real.sInf_nonneg fun _ hβ => hβ.1.1
theorem minShareCurved_le {lam α : ℝ} {a : A} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ha : Implements M (curvedWage M α lam) a) : minShareCurved M lam a ≤ α :=
  csInf_le ⟨0, fun _ hβ => hβ.1.1⟩ ⟨hα, ha⟩
theorem le_minShareCurved {lam : ℝ} {a : A} (ha : a ∈ curvedImpl M lam) {β : ℝ}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, Implements M (curvedWage M α lam) a → β ≤ α) :
    β ≤ minShareCurved M lam a := by
  obtain ⟨α, hα, hαa⟩ := ha
  exact le_csInf ⟨α, hα, hαa⟩ fun γ hγ => h γ hγ.1 hγ.2
theorem exists_lt_of_minShareCurved_lt {lam : ℝ} {a : A} (ha : a ∈ curvedImpl M lam) {β : ℝ}
    (h : minShareCurved M lam a < β) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, Implements M (curvedWage M α lam) a ∧ α < β := by
  obtain ⟨α, hα, hαa⟩ := ha
  have hne : ({α ∈ Set.Icc (0 : ℝ) 1 | Implements M (curvedWage M α lam) a}).Nonempty :=
    ⟨α, hα, hαa⟩
  obtain ⟨γ, ⟨hγ, hγa⟩, hγβ⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨γ, hγ, hγa, hγβ⟩

theorem minShareCurved_succ [Finite A] (hM : IsSetting M) {lam : ℝ} {e : ℕ → A}
    (he : IsCurvedImplEnum M lam e) {j : ℕ} (hj : j + 1 < Ncurved M lam) :
    minShareCurved M lam (e (j + 1)) = indiffShareCurved M lam (e j) (e (j + 1)) := by
  set a := e j
  set b := e (j + 1)
  have hjN : j < Ncurved M lam := Nat.lt_of_succ_lt hj
  have haI : a ∈ curvedImpl M lam := he.2 ▸ ⟨j, hjN, rfl⟩
  have hbI : b ∈ curvedImpl M lam := he.2 ▸ ⟨j + 1, hj, rfl⟩
  have hΦ : expTransfer M lam a < expTransfer M lam b := he.1 hjN hj (Nat.lt_succ_self j)
  have hd : 0 < expTransfer M lam b - expTransfer M lam a := sub_pos.2 hΦ
  set s := indiffShareCurved M lam a b with hs
  have hs' : s = (M.cost b - M.cost a) / (expTransfer M lam b - expTransfer M lam a) := rfl
  have hbr_a : ∀ α, M.BestResponse (curvedWage M α lam) a → α ≤ s := fun α h => by
    have := h b
    rw [agentUtility_curvedWage, agentUtility_curvedWage] at this
    rw [hs', le_div_iff₀ hd]; linarith
  have hbr_b : ∀ α, M.BestResponse (curvedWage M α lam) b → s ≤ α := fun α h => by
    have := h a
    rw [agentUtility_curvedWage, agentUtility_curvedWage] at this
    rw [hs', div_le_iff₀ hd]; linarith
  refine le_antisymm ?_ (le_minShareCurved hbI fun α _ h => hbr_b α h.1.1)
  have hma : minShareCurved M lam a ≤ s := by
    obtain ⟨α, hα, hαa⟩ := haI
    exact (minShareCurved_le hα hαa).trans (hbr_a α hαa.1.1)
  refine le_of_forall_lt_imp_le_of_dense fun β hβ => ?_
  by_contra hsβ
  push Not at hsβ
  have hβ0 : 0 ≤ β := (minShareCurved_nonneg lam a).trans (hma.trans hsβ.le)
  have hβ1 : β ≤ 1 := by
    obtain ⟨α, hα, hαb⟩ := hbI
    exact (hβ.trans_le (minShareCurved_le hα hαb)).le.trans hα.2
  obtain ⟨y, hy⟩ := exists_implements hM.hasZeroCostAction
    (limitedLiability_curvedWage hM.1 hβ0 lam)
  have hyI : y ∈ curvedImpl M lam := ⟨β, ⟨hβ0, hβ1⟩, hy⟩
  obtain ⟨αa, -, hαa, hαaβ⟩ := exists_lt_of_minShareCurved_lt haI (hma.trans_lt hsβ)
  obtain ⟨αb, hαb, hαbI⟩ := hbI
  have hβαb : β < αb := hβ.trans_le (minShareCurved_le hαb hαbI)
  have h1 := expTransfer_le_of_bestResponse_curvedWage hαaβ hαa.1.1 hy.1.1
  have h2 := expTransfer_le_of_bestResponse_curvedWage hβαb hy.1.1 hαbI.1.1
  obtain ⟨k, hk, rfl⟩ : ∃ k < Ncurved M lam, e k = y := by
    rw [← he.2] at hyI; obtain ⟨k, hk, h⟩ := hyI; exact ⟨k, hk, h⟩
  have hk1 : j ≤ k := (he.1.le_iff_le hjN hk).1 h1
  have hk2 : k ≤ j + 1 := (he.1.le_iff_le hk hj).1 h2
  rcases (show k = j ∨ k = j + 1 by omega) with rfl | rfl
  · exact absurd (hbr_a β hy.1.1) (not_le.2 hsβ)
  · exact absurd (minShareCurved_le ⟨hβ0, hβ1⟩ hy) (not_le.2 hβ)
```

In the scratch file, `agentUtility_curvedWage` and `limitedLiability_curvedWage hr hα lam` have
implicit `M`. The DefinitionTests versions take `(M)` explicitly, and
`limitedLiability_curvedWage M lam hα hr`; adjust the arguments.

**Remaining: case `i = 0` (not compiled; about 25 lines).**
1. `obtain ⟨z, hz⟩ := hM.hasZeroCostAction`.
2. Get `y` implemented at `0` by `exists_implements`. From `hy.1.1 z` and `curvedWage M 0 lam` derive `c_y ≤ 0`, then `y = z` by `eq_of_cost_eq_zero hM.noDominatedActions`.
3. `minShareCurved z = 0` by `le_antisymm (minShareCurved_le ⟨le_rfl, zero_le_one⟩ hy) (minShareCurved_nonneg _ _)`.
4. `Φ_z ≤ Φ_b` on `curvedImpl`: case split `α_b = 0` or `α_b > 0`, then `nlinarith` or `le_of_mul_le_mul_left`.
5. `e 0 = z` via `he.2` and `he.1.le_iff_le`.
6. Finish with `simp [chainShareCurved, hz, zero_div]`.

Assembly: `rcases i with _ | j`, then `[case 0, by simpa [chainShareCurved] using minShareCurved_succ hM he hi]`.

### Dependencies

- Stage C claims: none. It does **not** depend on `port_corollary1`, which is false, nor on `port_exists_linImplEnum`.
- Stage B:
  - `expReward_le_of_bestResponse_linearWage` (on `G_λ`);
  - `exists_implements`, `eq_of_cost_eq_zero`;
  - `IsSetting.hasZeroCostAction`, `IsSetting.noDominatedActions` (Prelims and Definition).
- DefinitionTests: `agentUtility_curvedWage`, `limitedLiability_curvedWage`.
- Mathlib:
  - `le_of_forall_lt_imp_le_of_dense`, `exists_lt_of_csInf_lt`, `csInf_le`, `le_csInf`;
  - `Real.sInf_nonneg`, `le_div_iff₀`, `div_le_iff₀`, `StrictMonoOn.le_iff_le`.

### Missing preliminaries (all ✓ compiled, except as noted)

- `expTransfer_le_of_bestResponse_curvedWage` ✓. This is the transformedModel reuse. It is also useful for main.tex `prop_carry_c`.
- `minShareCurved_nonneg`, `minShareCurved_le`, `le_minShareCurved`, `exists_lt_of_minShareCurved_lt` ✓.
- `minShareCurved_succ` ✓.
- `minShareCurved_zero_of_cost` / `enum_zero_eq` (case `i = 0`; not compiled).

### Difficulty

Medium: about 100 lines, of which about 70 are compiled. Risk: low.
