# Blueprint: `CurvedContracts/Results/PropJoint.lean` (main.tex Prop 15, joint structure in `(α, λ)`)

Writer: bpB. Labels `R*`, `P*`, `F*`, `X*` refer to `Sec4Reduction.md` §2. `O1`–`O3` are defined in
`CorNever.md`.

| claim | verdict | difficulty |
|---|---|---|
| `prop_joint_a` | TRUE | medium–hard (needs the integral form `P8`) |
| `prop_joint_b` | TRUE | medium |
| `prop_joint_c` | TRUE | medium, given `prop_orders_a`; hard otherwise |

`V(α, λ) = agentValue M α lam = ⨆ a, (α Φ_a(λ) − c_a)`. `IsSetting` gives `Nonempty A` (A3) and
rewards `≥ 0`.

---

## `prop_joint_a`

**Statement.** `V` is:
- monotone and convex in `α ≥ 0`;
- monotone and convex in `λ`, for each `α ≥ 0`;
- jointly convex in `(log α, λ)`, i.e. `(u, λ) ↦ V(e^u, λ)` is convex on `ℝ²`.

```lean
def prop_joint_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    (∀ lam : ℝ, MonotoneOn (fun α => agentValue M α lam) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun α => agentValue M α lam)) ∧
    (∀ α : ℝ, 0 ≤ α → Monotone (fun lam => agentValue M α lam) ∧
      ConvexOn ℝ Set.univ (fun lam => agentValue M α lam)) ∧
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => agentValue M (Real.exp p.1) p.2)
```

**Expected verdict: TRUE.** Sources: the module docstring (not flagged); no audit flags it.

**Proof.**
1. **In `α`.** Same as `prop_carry_a` conjuncts 1 and 3. Share one lemma `agentValue_convex_monotone_alpha`.
2. **Monotone in `λ`** (for `α ≥ 0`). `λ ↦ Φ_a(λ)` is monotone (`F4`: nonnegative combination of
   the monotone `λ ↦ φ_λ(x_j)`, `x_j ≥ 0`; `P5`). Multiply by `α ≥ 0`, subtract `c_a`, take
   `ciSup` (`le_ciSup`/`ciSup_le`).
3. **Convex in `λ`.**
   - `α = 0`: `V(0, ·)` is constant.
   - `α > 0`: `α Φ_a(λ) = ∑_j α p_j φ_λ(x_j)` is a nonnegative combination of the convex functions
     `λ ↦ φ_λ(x_j)` (`P10`). Use `ConvexOn.add`, `ConvexOn.smul`, `Finset` induction or
     `ConvexOn.sum`.
   - Subtracting the constant keeps convexity. Then `X1 convexOn_ciSup` ✓.
4. **Joint convexity.** `V(e^u, λ) = ⨆_a (∑_j p_{aj} e^u φ_λ(x_j) − c_a)`. Each map
   `(u, λ) ↦ e^u φ_λ(x_j)` is convex on `ℝ × ℝ` (`P9`). Nonnegative combinations, minus a
   constant, then a finite sup (`X1` stated for `ℝ × ℝ`: same proof, generalize `X1` to any
   real vector space `E`).

**`P9` (key lemma).**

```lean
theorem convexOn_exp_mul_curvedTransform {y : ℝ} (hy : 0 ≤ y) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => Real.exp p.1 * curvedTransform p.2 y)
```

Proof via the integral form `P8` (`= prop_phi_a`, PropPhi):
- `e^u φ_λ(y) = ∫_0^y e^{u + λ s} ds`. Use `intervalIntegral.integral_const_mul` and `Real.exp_add`.
- For `p, q` and weights `a + b = 1`, the integrand at `a•p + b•q` is
  `exp(a(u₁+λ₁s) + b(u₂+λ₂s)) ≤ a·exp(u₁+λ₁s) + b·exp(u₂+λ₂s)` (`convexOn_exp.2`).
- Integrate with `intervalIntegral.integral_mono_on` (`0 ≤ y`; continuous integrands, so
  `Continuous.intervalIntegrable`).
- Split by `intervalIntegral.integral_add` and `integral_const_mul`.

`P10` is the same argument with `u = 0`, or `P9` restricted to the line `{0} × ℝ`.

Why integrals: joint convexity of `e^u φ_λ(y)` is equivalent to log-convexity of `λ ↦ φ_λ(y)`.
I see no short elementary proof; the integral route is two short steps.

**`P8`** (`prop_phi_a`, for all real `y`):
- for `λ ≠ 0`: `integral_comp_mul_left` + `integral_exp`, or `intervalIntegral.integral_eq_sub_of_hasDerivAt`
  with antiderivative `s ↦ e^{λs}/λ`;
- for `λ = 0`: `∫ 1 = y`.

**Dependencies:**
- `P5`, `P8`, `P9`, `P10`, `F4`, `X1` (all proposed in `Sec4Reduction.md` §2.3; `X1` ✓);
- `prop_phi_a` (PropPhi) if `P8` is taken from there;
- `prop_carry_a` (convex/monotone in `α`) or a shared helper.

**Difficulty:** medium–hard (parametric integral convexity, finite-sup convexity on `ℝ × ℝ`).

---

## `prop_joint_b` (envelope theorem)

```lean
def prop_joint_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (i : A), 0 ≤ α → M.StrictlyImplements (curvedWage M α lam) i →
      HasDerivAt (fun l => agentValue M α l) (α * deriv (fun l => expTransfer M l i) lam) lam ∧
        HasDerivAt (fun β => agentValue M β lam) (expTransfer M lam i) α
```

**Expected verdict: TRUE.** Source: the module docstring.

**Proof.** `StrictlyImplements` gives, for all `j ≠ i`, `g_j(α, λ) > 0`, where
`g_j(β, l) := (βΦ_i(l) − c_i) − (βΦ_j(l) − c_j)` (`R6`).
1. **Locality in `λ`.**
   - `l ↦ g_j(α, l)` is continuous (`F6` `continuous_expTransfer_lam`).
   - So `∀ᶠ l in 𝓝 lam, ∀ j, j ≠ i → 0 < g_j(α, l)` (`Filter.eventually_all`, `ContinuousAt.eventually_lt`).
   - On that neighbourhood `V(α, l) = αΦ_i(l) − c_i` (`R14`: `i` is the maximizer).
2. **Derivative in `λ`.**
   - `Φ_i` is differentiable (`F6` via analyticity: `P7` ✓ + `AnalyticAt.differentiableAt`).
   - So `HasDerivAt (fun l => α * Φ_i l − c_i) (α * deriv Φ_i lam) lam`, from
     `(hd.hasDerivAt).const_mul α |>.sub_const`.
   - Transfer with `HasDerivAt.congr_of_eventuallyEq`.
3. **Locality and derivative in `β`.**
   - `β ↦ g_j(β, λ)` is affine, hence continuous. The same `eventually` argument gives
     `V(β, λ) = βΦ_i − c_i` near `α`, on both sides, including `β < 0` if `α = 0`.
   - `HasDerivAt (fun β => β * Φ_i − c_i) Φ_i α` (`hasDerivAt_id`, `mul_const`, `sub_const`).

`0 ≤ α` and `IsSetting` are not needed beyond `Nonempty A` (implied by `i`).

**Dependencies:** `R6`, `R14`, `P7` ✓, `F6` ✓ (`analyticAt_expTransfer`, compiled in
`Analytic.lean`; this file must `import Mathlib.Analysis.SpecialFunctions.ExpDeriv`).

**Difficulty:** medium.

---

## `prop_joint_c` (indifference curve)

```lean
def prop_joint_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i k : A,
    (∀ lam : ℝ, expTransfer M lam i ≠ expTransfer M lam k →
      indiffShareCurved M lam k i * expTransfer M lam i - M.cost i =
        indiffShareCurved M lam k i * expTransfer M lam k - M.cost k) ∧
    (RewardDominates M i k → RewardLawsDiffer M i k → M.cost k < M.cost i →
      StrictAnti (fun lam => indiffShareCurved M lam k i) ∧
        ConcaveOn ℝ Set.univ (fun lam => Real.log (indiffShareCurved M lam k i)))
```

**Expected verdict: TRUE.**
- The module docstring.
- D_round2 l.74 and B_round2 l.176: true, via `D = Φ_i − Φ_k = ∫ e^{λs}(S_i − S_k)`, with
  `D > 0` and `D' > 0`.
- B_round1 S8: `RewardLawsDiffer` is harmless.
- A_round2 l.92: the `log` is genuine, since `D > 0`.

**Proof.** `indiffShareCurved M lam k i = (c_i − c_k)/(Φ_i − Φ_k)` by unfolding.
1. **Indifference.** `D ≠ 0`; unfold and `field_simp; ring`. Cf. `port_observation3`
   (PortObservation3), the same identity.
2. **`D(λ) := Φ_i(λ) − Φ_k(λ) > 0` for every `λ`.** Apply `O2` (strict FOSD, `CorNever.md`) to:
   - `p = law i`, `q = law k`;
   - `f = curvedTransform λ`, strictly monotone (`curvedTransform_strictMono`).

   `RewardDominates` gives survival dominance, and `RewardLawsDiffer` gives a strict point.
3. **`D` strictly increasing.** For `λ₁ < λ₂`, `D(λ₂) − D(λ₁) = E_i h − E_k h` with
   `h(x) = φ_{λ₂}(x) − φ_{λ₁}(x)`. Then `O2` applies to `h ∘ x`, which is strictly
   reward-monotone on `x ≥ 0`. For `0 ≤ y < y'`:
   - `h(y') − h(y) = e^{λ₂ y} φ_{λ₂}(y' − y) − e^{λ₁ y} φ_{λ₁}(y' − y)` (`P1` with `s = y`);
   - this is `> 0` because `e^{λ₂ y} ≥ e^{λ₁ y} > 0` (`y ≥ 0`) and `φ_{λ₂}(d) > φ_{λ₁}(d) > 0`
     (`P4`, `curvedTransform_pos`; `d > 0`).

   So `O2` needs only `StrictMonoOn h (Set.range x)`; `range x ⊆ Ici 0`. `O2` is stated for
   contracts of the form `f ∘ x` (see `CorNever.md`).
4. **`StrictAnti`.** `(c_i − c_k)/D` with `c_i − c_k > 0` and `D > 0` strictly increasing:
   `div_lt_div_of_pos_left`.
5. **Log-concavity.** `log((c_i − c_k)/D) = log(c_i − c_k) − log D` (`Real.log_div`, both
   nonzero). `log D` is convex: this is `prop_orders_a`'s fourth conjunct (PropOrders, other writer).
   - Under `RewardDominates` it states `ConvexOn ℝ univ (fun l => log (Φ_i l − Φ_k l))`.
   - With `D > 0` this is a genuine log-convexity.
   - Then `(hconv.neg).add_const` as a `ConcaveOn`: `ConvexOn.neg : ConcaveOn` and
     `ConcaveOn.add_const`.

**If `prop_orders_a` is not available** (proposed prelim `O7`, hard): log-convexity of
`D(λ) = ∫_0^∞ e^{λs}(S_i(s) − S_k(s)) ds`, a Laplace transform of a nonnegative function. This
uses `prop_laplace` (PropLaplace) for the representation, then Hölder
`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = 1/θ`, `q = 1/(1−θ)`:
`D(θλ₁ + (1−θ)λ₂) ≤ D(λ₁)^θ D(λ₂)^{1−θ}`.

```lean
-- O7
theorem convexOn_log_expTransfer_sub (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (hd : RewardDominates M i k) (hne : RewardLawsDiffer M i k) :
    ConvexOn ℝ Set.univ (fun l => Real.log (expTransfer M l i - expTransfer M l k))
```

**Dependencies:**
- `P1` ✓, `P4`;
- `O2` (`CorNever.md`);
- `prop_orders_a` (PropOrders), or `O7`;
- `port_observation3` (optional) for the first conjunct.

**Difficulty:** medium if `prop_orders_a` is proved; hard otherwise.
