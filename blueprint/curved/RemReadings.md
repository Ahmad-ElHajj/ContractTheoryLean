# Blueprint: main.tex Remark 3 (three readings of the curvature)

Lean file: `CurvedContracts/Results/RemReadings.lean`, with the claims `rem_readings_rate`,
`rem_readings_cara` and `rem_readings_units`. Source: main.tex §2, Remark 3 (i)–(iii).

All three are **true**. None is flagged in the module docstring. PORTING has no entry. The
audits note only that the second part of `rem_readings_cara` is close to a restatement of the
definitions (D_round1, E_round1 S7), which is harmless.

Shared API: see PropPhi.md, "Missing preliminaries" (`curvedTransform_eq_integral`,
`hasDerivAt_curvedTransform`, `deriv_curvedTransform`, `curvedTransform_mul`,
`agentUtility_curvedWage`, …).

---

## `rem_readings_rate`: log-linear commission rate

```lean
def rem_readings_rate : Prop :=
  ∀ w : ℝ → ℝ, Continuous w → (∀ s, 0 < w s) → ∀ α lam : ℝ, 0 < α →
    ((∀ x : ℝ, 0 ≤ x → ∫ s in (0 : ℝ)..x, w s = α * curvedTransform lam x) ↔
      ∀ s : ℝ, 0 ≤ s → Real.log (w s) = Real.log α + lam * s)
```
Statement. For a continuous, positive rate `w` and `α > 0`: the contract `x ↦ ∫_0^x w` equals the
curved contract `α φ_λ` on `[0, ∞)` iff `log w(s) = log α + λ s` for `s ≥ 0`.

**Verdict: true.**

Proof.
- (⇐) For `s ≥ 0`, `w s = exp (log (w s)) = exp (log α + λ s) = α e^{λs}`
  (`Real.exp_log`, `Real.exp_add`, `Real.exp_log hα`). For `x ≥ 0`, `uIcc 0 x ⊆ Ici 0`, so
  `intervalIntegral.integral_congr` gives `∫_0^x w = ∫_0^x α e^{λs}`. That equals
  `α ∫_0^x e^{λs}` (`intervalIntegral.integral_const_mul`), which is `α φ_λ(x)` by
  `curvedTransform_eq_integral`.
- (⇒) Let `F x = ∫_0^x w` and `G x = α φ_λ(x)`. They agree on `Ici 0`.
  1. For `s > 0`, `Ioi 0 ∈ 𝓝 s`, so `F =ᶠ[𝓝 s] G` and `Filter.EventuallyEq.deriv_eq` gives
     `deriv F s = deriv G s`. Here `deriv F s = w s` (`Continuous.deriv_integral w hw 0 s`) and
     `deriv G s = α e^{λs}` (`deriv_const_mul`, `deriv_curvedTransform`).
  2. So `w = fun s => α * exp (lam*s)` on `Ioi 0`. Both are continuous, so they also agree on
     `closure (Ioi 0) = Ici 0` (`Set.EqOn.closure`, `closure_Ioi`). This covers `s = 0`.
  3. `log (w s) = log (α e^{λs}) = log α + λ s` (`Real.log_mul hα.ne' (Real.exp_pos _).ne'`,
     `Real.log_exp`).

Lean names: `Continuous.deriv_integral`, `Filter.EventuallyEq.deriv_eq`,
`Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs)`, `Set.EqOn.closure`, `closure_Ioi`,
`intervalIntegral.integral_congr`.

Difficulty: easy to medium (about 40 lines).

## `rem_readings_cara`: CARA reading

```lean
def rem_readings_cara : Prop :=
  (∀ lam y : ℝ, 0 ≤ y →
    -(deriv (deriv (curvedTransform lam)) y / deriv (curvedTransform lam) y) = -lam) ∧
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (a : A), 0 ≤ α →
      (M.BestResponse (curvedWage M α lam) a ↔
        ∀ b, α * M.payment (fun j => curvedTransform lam (M.reward j)) b - M.cost b ≤
          α * M.payment (fun j => curvedTransform lam (M.reward j)) a - M.cost a)
```
Statement. The Arrow–Pratt coefficient of `φ_λ` is `−λ`. A best response to `(α, λ)` is an
action that maximizes `α E[φ_λ(x)] − c`.

**Verdict: true.**

Proof.
1. Rewrite `deriv_curvedTransform`. The derivative of `fun y => exp (lam*y)` at `y` is
   `lam * exp(lam*y)` (`((hasDerivAt_id' y).const_mul lam).exp.deriv`, then `ring`). Divide by
   `exp(lam*y) ≠ 0`, then apply `neg_inj`. This is `prop_phi_c` part (4); reuse that proof or the
   lemma `deriv_deriv_curvedTransform`. Proposed:
   `deriv (deriv (curvedTransform lam)) = fun y => lam * exp (lam*y)`.
2. `simp only [Model.BestResponse, agentUtility_curvedWage, expTransfer]`. `expTransfer M lam b`
   is by definition `M.payment (fun j => curvedTransform lam (M.reward j)) b`, so the two sides
   coincide (`Iff.rfl` after unfolding). `IsSetting` and `0 ≤ α` are unused.

Difficulty: easy.

## `rem_readings_units`: units and rescaling

```lean
def rem_readings_units : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (k : ℝ) (hk : 0 < k),
      (∀ (α lam : ℝ) (j : O),
        curvedWage (scaledModel M k hk.le) α (lam / k) j = k * curvedWage M α lam j) ∧
      (∀ (α lam : ℝ) (a : A),
        (scaledModel M k hk.le).BestResponse (curvedWage (scaledModel M k hk.le) α (lam / k)) a ↔
          M.BestResponse (curvedWage M α lam) a) ∧
      (∀ (α lam : ℝ) (a : A),
        Implements (scaledModel M k hk.le) (curvedWage (scaledModel M k hk.le) α (lam / k)) a ↔
          Implements M (curvedWage M α lam) a) ∧
      (∀ lam : ℝ, CURat (scaledModel M k hk.le) (lam / k) = k * CURat M lam) ∧
      ∀ lam : ℝ,
        (CURat M lam = CUR M ↔ CURat (scaledModel M k hk.le) (lam / k) = CUR (scaledModel M k hk.le))
```
Statement. Rescale rewards and costs by `k > 0`. Then the contract `(α, λ/k)` on `G_k` pays `k`
times what `(α, λ)` pays on `G`. It has the same best responses and implements the same actions.
The value at curvature `λ/k` is `k` times the value at `λ`, and `λ` is optimal for `G` iff `λ/k`
is optimal for `G_k`.

**Verdict: true.**

Let `G = M`, `G' = scaledModel M k hk.le`, `t = curvedWage M α lam` and
`t' = curvedWage G' α (lam/k)`.

1. `t' j = α φ_{λ/k}(k x_j) = α k φ_{k·(λ/k)}(x_j) = k α φ_λ(x_j)`. Use `curvedTransform_mul`
   (`(lam/k)`, `x_j`, `hk.ne'`) and `mul_div_cancel₀ lam hk.ne'`. ✓ (lemma compiled.)
2. `G'.payment t' a = k * M.payment t a`, because the law is the same and `t' = k • t`
   (`payment_smul`, Prelims). `G'.cost a = k * M.cost a`, and
   `expReward G' a = k * expReward M a` (DefinitionTests `expReward_scaledModel`). So
   `G'.agentUtility t' b = k * M.agentUtility t b`. `BestResponse` is a family of inequalities
   between agent utilities, preserved by multiplying by `k > 0` (`mul_le_mul_left hk`).
3. `Implements = Selected ∧ Participates 0`. `Selected` is a best response plus the principal's
   tie-break on `profit`, and `G'.profit t' b = k * M.profit t b`. `Participates 0` is
   `0 ≤ agentUtility`, also scaled by `k`. Proposed local helper (the scaling analogue of Prelims'
   `implements_congr`):
   ```lean
   theorem implements_scale {M M' : Model A O} {t t' : O → ℝ} {k : ℝ} (hk : 0 < k)
       (hc : ∀ a, M'.cost a = k * M.cost a) (hR : ∀ a, expReward M' a = k * expReward M a)
       (hp : ∀ a, M'.payment t' a = k * M.payment t a) (a : A) :
       Implements M' t' a ↔ Implements M t a
   theorem payoff_scale … : payoff M' t' = k * payoff M t
   ```
   For `payoff_scale`, use `by_cases ∃ a, Implements M t a`. In the positive case, apply
   `payoff_eq` on both sides and `profit' = k·profit`. In the negative case both payoffs are
   `0` (`payoff_of_forall_not`), and `k·0 = 0`. Both lemmas are in `LinearContractTheory`
   (Definition.lean).
4. `CURat G' (λ/k) = sSup {payoff G' (curvedWage G' α (λ/k)) | α ≥ 0}
   = sSup (k • {payoff M (curvedWage M α λ) | α ≥ 0})`, by set extensionality using
   `payoff_scale`. That equals `k • CURat M λ` by `Real.sSup_smul_of_nonneg hk.le`. The lemma
   holds for every set (including empty or unbounded junk), so no `BddAbove` side conditions
   arise.
5. First, `CUR G' = k * CUR M`. Reparametrize `μ = λ/k`: the map `λ ↦ λ/k` is a bijection of ℝ,
   with inverse `μ ↦ kμ`. This gives `{payoff G' (curvedWage G' α μ) | α ≥ 0, μ} =
   k • {payoff M (curvedWage M α λ) | α ≥ 0, λ}`. For the `⊆` direction, take `λ := k * μ` and
   rewrite `μ = (k*μ)/k` (`mul_div_cancel_left₀`). Then `Real.sSup_smul_of_nonneg`. Finally
   `CURat M λ = CUR M ↔ k * CURat M λ = k * CUR M` (`mul_right_inj' hk.ne'`), and rewrite with 4
   and the formula for `CUR G'`.

Difficulty: medium (set bookkeeping). Risk: the `{f α | (α) (_ : 0 ≤ α)}` set-builder needs
`Set.ext` + `constructor` + `rintro ⟨α, hα, rfl⟩`. The `smul` set is
`Set.smul_set` (`k • S = (k • ·) '' S`). `IsSetting` is unused.

## Dependencies

- Stage C claims: `prop_phi_a` (the API `curvedTransform_eq_integral`), `prop_phi_c` part (4),
  `prop_phi_g` (`curvedTransform_mul`). Use the API lemmas, not the verdicts, to avoid
  Result→Result imports.
- Stage B: Definition.lean `payoff_eq`, `payoff_of_forall_not`. Prelims `payment_smul`,
  `implements_congr` (template for `implements_scale`).
- DefinitionTests: `expReward_scaledModel`, `agentUtility_curvedWage`, `payment_curvedWage` (to
  move).
- Mathlib: `Continuous.deriv_integral`, `Filter.EventuallyEq.deriv_eq`, `Set.EqOn.closure`,
  `closure_Ioi`, `Real.log_mul`, `Real.log_exp`, `Real.exp_log`, `Real.sSup_smul_of_nonneg`,
  `intervalIntegral.integral_congr`.

## Missing preliminaries

- `deriv_deriv_curvedTransform (lam) : deriv (deriv (curvedTransform lam)) = fun y => lam * exp (lam*y)`.
  Shared with PropPhi (c).
- `implements_scale` and `payoff_scale` (above). Local, unless a port needs them.

## Difficulty summary

`rate` easy to medium; `cara` easy; `units` medium.
