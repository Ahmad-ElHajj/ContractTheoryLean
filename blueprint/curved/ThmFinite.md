# Blueprint: `CurvedContracts/Results/ThmFinite.lean` (main.tex Thm 16, structure of `Λ_a`)

> **Status (final): proved.** This blueprint predates the proof; see the Lean file and `CURVED_FINDINGS.md` §4.

Writer: bpB. Labels refer to `Sec4Reduction.md` §2.

| claim | verdict | difficulty |
|---|---|---|
| `thm_finite` | TRUE | **DEFERRED** (Descartes' rule for exponential sums, with multiplicity) |

---

## `thm_finite`

**Statement.** For every action `a`, `Λ_a` is a union of at most `(m − 2)·C(n, 2) + 1` intervals
(`OrdConnected` sets, possibly empty). `m − 2` is truncated subtraction in `ℕ`.

```lean
def thm_finite : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    ∃ I : Fin ((Fintype.card O - 2) * (Fintype.card A).choose 2 + 1) → Set ℝ,
      (∀ q, (I q).OrdConnected) ∧ curvatureSet M a = ⋃ q, I q
```

**Expected verdict: TRUE.**
- The module docstring.
- B_round1 l.15 and l.242: 400 random instances, no violation; the main.tex proof is "sound
  given the zero bound".
- E_round1 l.245: "True, including isolated points: `Z` zeros give at most `Z + 1`
  components".
- D_round1 l.201–203: correct as written; `m ≤ 2` gives 1.
- The orchestrator's brief marks it **deferred**.

**Proof (main.tex, made precise).** Fix `a` and write `Φ_b = Φ_b(λ)`, `c_b`.
1. **Sign-determined membership.** By `R7`, `λ ∈ Λ_a` iff some `α ≥ 0` satisfies
   `α(Φ_a − Φ_k) ≥ c_a − c_k` for all `k`. That holds iff all three conditions hold:
   - (i) `c_k ≥ c_a` whenever `Φ_k = Φ_a`;
   - (ii) for `k` with `Φ_k > Φ_a`, `c_k ≥ c_a` (the constraint `α ≤ (c_k − c_a)/(Φ_k − Φ_a)` must
     allow some `α ≥ 0`);
   - (iii) for every `k` with `Φ_k < Φ_a` and `l` with `Φ_l > Φ_a`:
     `(c_a − c_k)(Φ_l − Φ_a) ≤ (c_l − c_a)(Φ_a − Φ_k)`, i.e. `h_{kl}(λ) ≤ 0`, where
     `h_{kl} := (c_a − c_k)(Φ_l − Φ_a) − (c_l − c_a)(Φ_a − Φ_k)`.

   So whether `λ ∈ Λ_a` depends only on the sign vector of:
   - the `n − 1` functions `Φ_a − Φ_k` (`k ≠ a`);
   - the `C(n−1, 2)` functions `h_{kl}` (`{k, l} ⊆ A ∖ {a}`, unordered, up to sign).

   That makes `C(n, 2)` functions in total. Each is a combination `G = ∑_b γ_b Φ_b` with
   `∑_b γ_b = 0`.
2. **Zero bound.** For such `G`:
   - `λ G(λ) = ∑_b γ_b (M_b(λ) − 1) = ∑_v d_v e^{λ v}` (`expTransfer_eq_mgf`). This is an
     exponential sum over the distinct reward values `v` (at most `m` of them), with `∑_v d_v = 0`.
   - Either `G ≡ 0`, or `G` has at most `m − 2` real zeros **counted with multiplicity**. The
     generalized Descartes rule gives `λ G` at most `r − 1` zeros with multiplicity; `λ = 0` is one
     of them, and dividing by `λ` removes exactly one.
   - Counting **distinct** zeros is not enough: if `0` is a double zero of `λG`, then `G(0) = 0`
     and a distinct-zero count gives `m − 1`.
   - Since `G` is analytic (`F6`), "zeros with multiplicity" means `∑ analyticOrderAt`.
3. **Cells.** Let `Z` be the union of the zero sets of the non-identically-zero functions, so
   `|Z| ≤ (m − 2)·C(n, 2) =: K`.
   - Sort `Z = {z_1 < … < z_N}`, `N ≤ K`. The real line splits into `2N + 1` pieces:
     `(−∞, z_1), {z_1}, (z_1, z_2), …, {z_N}, (z_N, ∞)`.
   - On each open piece every sign is constant: by the IVT, a sign change would need a zero. So
     membership in `Λ_a` is constant there.
   - `Λ_a` is a union of some of these pieces. Its maximal runs of consecutive pieces are
     `OrdConnected`, and there are at most `N + 1 ≤ K + 1` of them (a selection of an alternating
     sequence of `2N + 1` pieces has at most `N + 1` runs).
   - Index the runs by `Fin (K + 1)` and pad with `∅` (`Set.ordConnected_empty`).
4. **`m ≤ 2`.** Here `K = 0`. With one reward value all `Φ_b` are equal (`Λ_a = ℝ` or `∅`).
   With two values every `G` is `γ(φ_λ(v₂) − φ_λ(v₁))`, so its sign is constant. Either way
   `Λ_a` is one interval. The general argument covers this, since `m − 2 = 0` zeros.

**Lean route (deferred).**
- **The zero bound (shared with `prop_orders_c`, PropOrders, also deferred).**
  ```lean
  -- D1 (deferred): generalized Descartes for exponential sums, with multiplicity
  theorem expSum_sum_analyticOrderAt_le {r : ℕ} (v : Fin r → ℝ) (hv : Function.Injective v)
      (d : Fin r → ℝ) (hd : d ≠ 0) (Z : Finset ℝ) :
      ∑ l ∈ Z, analyticOrderAt (fun t => ∑ q, d q * Real.exp (t * v q)) l + 1 ≤ (r : ℕ∞)
  -- D2 (deferred): the λ-divided version for combinations of transfers
  theorem sum_analyticOrderAt_expTransfer_comb_le [Fintype A] (M : Model A O) (γ : A → ℝ)
      (hγ : ∑ b, γ b = 0) (hne : (fun l => ∑ b, γ b * expTransfer M l b) ≠ 0) (Z : Finset ℝ) :
      ∑ l ∈ Z, analyticOrderAt (fun l => ∑ b, γ b * expTransfer M l b) l + 2 ≤
        (Fintype.card O : ℕ∞)
  ```
  - `D1` is proved by induction on `r` with Rolle (`exists_hasDerivAt_eq_zero`) on
    `e^{−v₀ t}·g(t)`, tracking orders. Between consecutive zeros, Rolle gives a zero of the
    derivative. A zero of order `k ≥ 1` of `g` is a zero of order `k − 1` of `g'`
    (`analyticOrderAt_deriv`-type lemma, possibly missing in Mathlib).
  - `prop_orders_c` is `D2` for `γ = δ_i − δ_k`. If PropOrders proves it in the general `γ`
    form, `thm_finite` reuses it.
- **Cells:** the zero set is finite (`D2` with `Z` the zero set). Sort it
  (`Finset.orderEmbOfFin`) and define the `2N + 1` pieces. The constancy on open pieces uses
  `IsPreconnected.eq_one_or_eq_neg_one_of_sq_eq` or the IVT (`intermediate_value_Icc`) on each `G`.
- **Run counting:** a pure combinatorial lemma about subsets of an alternating sequence. It may
  be easier to define `I q` directly as the `q`-th maximal `OrdConnected` component, via
  `connectedComponentIn`. Simpler alternative: prove `Λ_a` is a finite union of
  `OrdConnected` sets whose number of "gaps" is at most the number of boundary points `≤ |Z|`.

**Dependencies:**
- `R7`, `R15` (`prop_carry_d`), `F6` ✓ (`analyticAt_expTransfer`);
- DefinitionTests `expTransfer_eq_mgf`;
- **deferred** `D1`/`D2`, shared with `prop_orders_c`.

**Difficulty:** deferred (hard: Descartes with multiplicities and the cell combinatorics).
