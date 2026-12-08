# Paper proof of `mlrp_gap_upper` (auditor E, round 3)

**Claim** (`CurvedContracts/Showcase.lean`, `mlrp_gap_upper`). Let `M : Model (Fin n) (Fin m)` with `IsMLRPSetting M` and `2 ≤ n`. Then `OPT M ≤ (n − 1) · CUR M`.

**Status.** I wrote the argument out in full and found no gap. It is a paper proof; nothing below is formalized. The point the coordinator flagged (pieces of the restricted envelope where `top` is what the agent actually chooses) is handled in section 2.4; it is where A1 is used.

## 0. Setting and notation

Everything is read off the Lean definitions.

- Actions `A = Fin n`, outcomes `O = Fin m` with their order. `F_a` is the law of action `a`, `x_j` the rewards, `c_a` the costs, `R_a = F_a · x` the expected rewards.
- `Model` carries `cost_nonneg`, so `c_a ≥ 0`.
- `IsMLRPSetting M` unfolds to:
  - `x_j ≥ 0`;
  - **A1**: `R` is injective, and `R_a < R_b → c_a < c_b`;
  - A2 (unique welfare maximizer; not used below);
  - **A3**: some action `z` has `c_z = 0`;
  - `EveryOutcomeReachable`: every outcome has positive probability under some action;
  - `StrictMono M.reward`: `x` is strictly increasing in the outcome index;
  - **MLRP**: if `c_b < c_a` then `F_{a,j} · F_{b,j'} ≤ F_{a,j'} · F_{b,j}` for all `j < j'`.
- For a contract `t : O → ℝ`: the agent's utility is `u_a(t) = F_a · t − c_a`, and the principal's profit is `π_a(t) = R_a − F_a · t`.
- `BR(t)` is the set of maximizers of `u_·(t)`. Action `a` is *implemented* by `t` (`Implements`) iff `a ∈ BR(t)`, `π_a(t) ≥ π_b(t)` for all `b ∈ BR(t)`, and `u_a(t) ≥ 0`.
- `payoff t = sSup {π_a(t) | a implemented by t}`.
- `ALG`, `CUR`, `OPT` are the suprema of `payoff` over linear contracts `αx` (`α ≥ 0`), curved contracts `αφ_λ(x)` (`α ≥ 0`, `λ ∈ ℝ`), and limited-liability contracts (`t ≥ 0`).
- `welfare a = R_a − c_a`.

## 1. Preliminaries

**P1 (costs and rewards are ordered alike).** Costs are injective, and `c_a < c_b ⟹ R_a < R_b`.

*Proof.* If `a ≠ b` then `R_a ≠ R_b`; say `R_a < R_b`; then `c_a < c_b` by A1. So distinct actions have distinct costs, and the cheaper one has the smaller `R`. ∎

Let **`top`** be the action of highest cost. By P1 it is unique and `R_top > R_b` for every `b ≠ top`. Since `n ≥ 2` and costs are injective and nonnegative, `c_top > 0`. So `z ≠ top`, and `z` is the only zero-cost action.

**P2 (payoff of a limited-liability contract).** Let `t ≥ 0`. Then some action is implemented, and `payoff t = max_{b ∈ BR(t)} π_b(t)`. In particular `payoff t ≥ π_b(t)` for every `b ∈ BR(t)`, and `payoff t ≤ max_a R_a`.

*Proof.* `BR(t)` is finite and nonempty; let `a` maximize `π` on it. Then `u_a(t) = max_b u_b(t) ≥ u_z(t) = F_z · t ≥ 0`, so `a` is implemented. Every implemented action maximizes `π` on `BR(t)`, so the set under the `sSup` is the single value `π_a(t)`. Finally `π_a(t) ≤ R_a` because `F_a · t ≥ 0`. ∎

Linear and curved contracts with `α ≥ 0` are limited-liability contracts, because `x ≥ 0` and `φ_λ(y) ≥ 0` for `y ≥ 0`.

**P3 (the suprema).** The three sets are nonempty and bounded above by `max_a R_a` (P2). Hence:

- `payoff t ≤ ALG` for linear `t`; `payoff t ≤ CUR` for curved `t`.
- `ALG ≤ CUR`, since `αx = αφ_0(x)`.
- `ALG ≥ 0`: the zero contract has `BR = {z}` and payoff `R_z ≥ 0`.

## 2. Step 1: every `a ≠ top` has `welfare a ≤ (n − 1) · ALG`

This step uses only rewards `≥ 0`, A1, A3, `c ≥ 0` and `n ≥ 2`. No MLRP is needed.

### 2.1 The restricted envelope

Let `A' = A ∖ {top}`; it has `n − 1 ≥ 1` elements and contains `z`. For `α ∈ [0, 1]` and `b ∈ A` write `u_b(α) = αR_b − c_b` (the agent's utility under the linear contract `α`). Define

- `V₋(α) = max_{b ∈ A'} u_b(α)`, the envelope **without** `top`;
- `E(α) ⊆ A'`, the set of maximizers;
- `j(α)`, the element of `E(α)` with the largest `R` (unique, as `R` is injective).

`V₋` is continuous. `V₋(0) = max_{b ∈ A'} (−c_b) = 0`, because `c ≥ 0` and `c_z = 0`. For `a ≠ top`, `welfare a = u_a(1) ≤ V₋(1)`. So it suffices to prove `V₋(1) ≤ (n − 1) · ALG`.

**Lemma A (single crossing).** If `α < α'`, `b ∈ E(α)` and `b' ∈ E(α')`, then `R_b ≤ R_{b'}`.

*Proof.* Add `u_b(α) ≥ u_{b'}(α)` and `u_{b'}(α') ≥ u_b(α')`; the costs cancel and `(α' − α)(R_{b'} − R_b) ≥ 0`. ∎

### 2.2 Pieces

Let `j_1, …, j_K` be the distinct values of `j` on `[0, 1]`, numbered so that `R_{j_1} < ⋯ < R_{j_K}`. They are distinct elements of `A'`, so **`K ≤ n − 1`**. Let `I_q = {α ∈ [0, 1] : j(α) = j_q}`. The `I_q` are nonempty and partition `[0, 1]`.

**(a)** If `q < q'`, `α ∈ I_q`, `α' ∈ I_{q'}`, then `α < α'`.
Otherwise `α > α'`, and Lemma A gives `R_{j_{q'}} ≤ R_{j_q}`, contradicting the numbering.

Define `β_q = inf I_q` for `q = 1, …, K`, and `β_{K+1} = 1`. All `β_q` lie in `[0, 1]`.

**(b)** `β_1 = 0`, and `sup I_q = β_{q+1}` for `q = 1, …, K`.

- `0` lies in some `I_q`. If `q > 1`, a point of `I_1` would be `< 0` by (a). So `0 ∈ I_1` and `β_1 = 0`. In the same way `1 ∈ I_K`, so `sup I_K = 1 = β_{K+1}`.
- Let `q < K` and `σ = sup I_q`. By (a), `σ ≤ β_{q+1}`. Suppose `σ < β_{q+1}` and pick `α ∈ (σ, β_{q+1})`; it lies in some `I_p`.
  - `p ≠ q` because `α > sup I_q`; `p ≠ q + 1` because `α < inf I_{q+1}`.
  - If `p < q`, (a) puts `α` below every point of `I_q`, but `α > σ`.
  - If `p > q + 1`, (a) puts every point of `I_{q+1}` below `α`, but `α < β_{q+1}`.
  
  All four cases are impossible, so `σ = β_{q+1}`.

**Lemma B.** For `q = 1, …, K`: `u_{j_q}(β_q) = V₋(β_q)` and `u_{j_q}(β_{q+1}) = V₋(β_{q+1})`.

*Proof.* The set `S_q = {α ∈ [0, 1] : u_{j_q}(α) = V₋(α)}` is closed and contains `I_q`. By (b), `β_q = inf I_q` and `β_{q+1} = sup I_q` are in the closure of `I_q`. ∎

Lemma B does not say that `j(β_q) = j_q`; it only says that `j_q` is *a* maximizer over `A'` at `β_q`. That is all that is used.

### 2.3 Telescoping

By (b) and Lemma B,

    V₋(1) = V₋(1) − V₋(0)
          = Σ_{q=1..K} [V₋(β_{q+1}) − V₋(β_q)]
          = Σ_{q=1..K} [u_{j_q}(β_{q+1}) − u_{j_q}(β_q)]
          = Σ_{q=1..K} R_{j_q} · (β_{q+1} − β_q).

Since `β_{q+1} ≤ 1` and `R ≥ 0`:

    V₋(1) ≤ Σ_{q=1..K} (1 − β_q) · R_{j_q}.

### 2.4 The per-piece bound, with `top` present

**Claim.** For every `q = 1, …, K`: `(1 − β_q) · R_{j_q} ≤ payoff(β_q x) ≤ ALG`, where the payoff is that of the linear contract `β_q` in the **full** setting `M`, with `top` available.

The piece `q` is defined on the envelope without `top`, so `j_q` need not be what the agent chooses in `M` at `β_q`. The claim is about the principal's payoff from the contract `β_q`, not about which action is chosen. There are two cases.

- **Case (i): `u_top(β_q) ≤ V₋(β_q)`.** By Lemma B, `u_{j_q}(β_q) = V₋(β_q)`, which is then the maximum over all of `A`. So `j_q ∈ BR(β_q x)` in `M`, and P2 gives `payoff(β_q x) ≥ π_{j_q} = (1 − β_q) R_{j_q}`.
- **Case (ii): `u_top(β_q) > V₋(β_q)`.** Then `top` is strictly better for the agent than every other action, so `BR(β_q x) = {top}`, and P2 gives `payoff(β_q x) = (1 − β_q) R_top`. Now `R_top ≥ R_{j_q}` (P1: `top` has the largest expected reward) and `1 − β_q ≥ 0` (`β_q ∈ [0, 1]`). So `payoff(β_q x) ≥ (1 − β_q) R_{j_q}`.

In both cases the contract `β_q x` is linear with `β_q ≥ 0`, so its payoff is at most `ALG` (P3). ∎

Case (ii) is exactly the situation the coordinator asked about. The bound survives because, at a fixed share `α ≤ 1`, a linear contract earns `(1 − α) R` from the chosen action, and the agent's switch to `top` only raises `R`. Two hypotheses carry this: A1 (the costliest action has the largest expected reward) and `α ≤ 1` (pieces are taken on `[0, 1]` only).

### 2.5 Conclusion of step 1

    welfare a ≤ V₋(1) ≤ Σ_{q=1..K} (1 − β_q) R_{j_q} ≤ K · ALG ≤ (n − 1) · ALG,

using `K ≤ n − 1` and `ALG ≥ 0`. ∎

## 3. Step 2: `CUR ≥ R_top − T_∞`

Let `ω` be the last outcome and

    T_∞ = max_{b ≠ top} (c_top − c_b) · F_{top,ω} / (F_{top,ω} − F_{b,ω}).

The facts Q1–Q3 make this well defined.

**Q1.** `m ≥ 2`, and `x_ω > x_j ≥ 0` for every `j ≠ ω`; in particular `x_ω > 0`.

*Proof.* With a single outcome all laws coincide and all `R_a` are equal, contradicting A1 for `n ≥ 2`. The rest is `StrictMono M.reward` and `x ≥ 0`. ∎

**Q2.** `F_{top,ω} > 0`.

*Proof.* By `EveryOutcomeReachable` some `a` has `F_{a,ω} > 0`. If `a ≠ top`, MLRP for `c_a < c_top` gives `F_{top,j} F_{a,ω} ≤ F_{top,ω} F_{a,j}` for `j < ω`. If `F_{top,ω} = 0`, then `F_{top,j} = 0` for all `j < ω`, so `F_top` sums to `0`. ∎

**Q3.** `F_{b,ω} < F_{top,ω}` for every `b ≠ top`.

*Proof.* MLRP for `c_b < c_top`: `F_{top,j} F_{b,ω} ≤ F_{top,ω} F_{b,j}` for `j < ω`. Suppose `F_{b,ω} ≥ F_{top,ω}`. Then `F_{top,j} F_{top,ω} ≤ F_{top,ω} F_{b,j}`, so `F_{top,j} ≤ F_{b,j}` for `j < ω` (Q2), and also at `j = ω`. Both laws sum to `1`, so `F_b = F_top` and `R_b = R_top`, contradicting A1. ∎

**Q4 (asymptotics).** For `λ > 0` put `ψ_a(λ) = λ e^{−λ x_ω} Φ_a(λ)`. Then

    ψ_a(λ) = Σ_j F_{a,j} (e^{−λ(x_ω − x_j)} − e^{−λ x_ω}) ≥ 0,   and   ψ_a(λ) → F_{a,ω} as λ → ∞.

*Proof.* `Φ_a(λ) = Σ_j F_{a,j}(e^{λ x_j} − 1)/λ`. Each summand of `ψ_a` is `F_{a,j} e^{−λ x_ω}(e^{λ x_j} − 1) ≥ 0`. The limit follows from Q1: `x_ω − x_j > 0` for `j ≠ ω`, and `x_ω > 0`. ∎

**Construction.** By Q3 and Q4 there is `λ_0` such that `ψ_top(λ) − ψ_b(λ) > 0` for all `b ≠ top` and all `λ ≥ λ_0`. For such `λ` define

    s(λ) = max_{b ≠ top} (c_top − c_b) / (ψ_top(λ) − ψ_b(λ)) > 0,     α(λ) = s(λ) · λ e^{−λ x_ω} > 0.

Under the curved contract `(α(λ), λ)` the agent's utility from `a` is `α(λ) Φ_a(λ) − c_a = s(λ) ψ_a(λ) − c_a`. By the choice of `s(λ)`, `s(λ)(ψ_top(λ) − ψ_b(λ)) ≥ c_top − c_b` for every `b ≠ top`, so `top` is a best response. By P2 and P3,

    CUR ≥ payoff(α(λ), λ) ≥ π_top = R_top − s(λ) ψ_top(λ).

As `λ → ∞`, `s(λ) ψ_top(λ) = max_b (c_top − c_b) ψ_top(λ)/(ψ_top(λ) − ψ_b(λ)) → T_∞` (finitely many `b`; the limits of the denominators are positive by Q3). Hence `CUR ≥ R_top − T_∞`. ∎

`StrictMono M.reward` enters through Q1 and Q4: the top reward must be attained at one outcome only. With tied top rewards the step fails (see section 6).

## 4. Step 3: a limited-liability contract with `top` a best response pays `top` at least `T_∞`

Let `t ≥ 0` with `top ∈ BR(t)`, and let `b ≠ top`. The best-response condition is `(F_top − F_b) · t ≥ c_top − c_b`.

For every outcome `j`:

    F_{top,j} − F_{b,j} ≤ (1 − F_{b,ω}/F_{top,ω}) · F_{top,j}.

This is equivalent to `F_{b,ω} F_{top,j} ≤ F_{top,ω} F_{b,j}`, which is MLRP for `j < ω` and an equality for `j = ω`. Multiply by `t_j ≥ 0` and sum:

    c_top − c_b ≤ (F_top − F_b) · t ≤ (1 − F_{b,ω}/F_{top,ω}) · (F_top · t).

The factor `1 − F_{b,ω}/F_{top,ω}` is positive (Q2, Q3), so `F_top · t ≥ (c_top − c_b) F_{top,ω}/(F_{top,ω} − F_{b,ω})`. Taking the maximum over `b` gives `F_top · t ≥ T_∞`. ∎

*Remark.* The bonus `s* e_ω` with `s* = max_b (c_top − c_b)/(F_{top,ω} − F_{b,ω})` makes `top` a best response and pays it exactly `T_∞`. So `T_∞` is the minimum payment of `top` (DRT Lemma 7), and steps 2 and 3 together are the content of `port_lemma7_a_strict`.

## 5. Step 4: conclusion

Let `t ≥ 0`. By P2 some action `a` is implemented and `payoff t = π_a(t)`.

- **`a ≠ top`.** Participation gives `F_a · t ≥ c_a`, so `π_a(t) ≤ R_a − c_a = welfare a ≤ (n − 1) · ALG ≤ (n − 1) · CUR` (step 1, P3).
- **`a = top`.** Then `top ∈ BR(t)`, so `π_top(t) = R_top − F_top · t ≤ R_top − T_∞ ≤ CUR ≤ (n − 1) · CUR` (steps 3 and 2; `n ≥ 2` and `CUR ≥ 0`).

So every limited-liability contract has payoff at most `(n − 1) · CUR`, and therefore `OPT ≤ (n − 1) · CUR`. ∎

The proof gives the slightly sharper `OPT ≤ max((n − 1) · ALG, R_top − T_∞)`.

## 6. Where each hypothesis is used

| Hypothesis | Used in | Needed? |
|---|---|---|
| `x ≥ 0` | P2, P3, 2.3, Q4 | yes |
| `c ≥ 0`, A3 | `V₋(0) = 0`, `z ≠ top`, participation in P2 | yes |
| A1 | P1; the definition of `j` (`R` injective); case (ii) of 2.4 (`R_top` is the largest); Q1, Q3 | yes for this proof |
| A2 | nowhere | no |
| `EveryOutcomeReachable` | Q2 | yes for this proof |
| `StrictMono M.reward` | Q1, Q4 (step 2) | **yes**: see below |
| MLRP | Q2, Q3, step 3 | yes for this proof |
| `2 ≤ n` | `z ≠ top`; last line of step 4 | yes: with `n = 1`, `OPT = R_z` can be positive |

`StrictMono M.reward` cannot be dropped. My round-1 witness with tied top rewards is `x = (0, 1, 1)`, `F_1 = (1/2, 1/4, 1/4)`, `F_2 = (0, 1/4, 3/4)`, `c = (0, 1/5)`. It satisfies `IsOrderedSetting` and MLRP, and has `CUR = 3/5 < 7/10 = OPT`, which violates the bound at `n = 2`. (The file's witness T, in the comment at `port_proposition6_a`, is of the same kind.)

## 7. Checks

All scripts are in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/`.

| Script | What it checks | Result |
|---|---|---|
| `r3_step1.py` (exact rational arithmetic) | Step 1 on 60240 settings (random with `n ≤ 6` and four cost styles, plus DRT's Theorem 6 family with `n ≤ 7`): the telescoping identity of 2.3, the per-piece bound of 2.4 on every piece, and `welfare ≤ K·ALG ≤ (n−1)·ALG` | 110725 pieces, 0 failures. In 11717 pieces `top` is strictly above the restricted envelope at `β_q` (case (ii)), in 493 it ties. The bound is attained (ratio exactly 1). |
| `r3_drt6.py` | The full bound on DRT's Theorem 6 family (MLRP, 4 outcomes, `n = 3, 4, 5`) | holds in all 18 instances. With a grid lower bound for `CUR`, `OPT/((n−1)·CUR)` is at most 0.985 at `ε = 0.03`; DRT's analysis of this family (`CUR ≤ MON ≈ 1`) shows the factor `n − 1` is nearly attained there |
| `r2_mlrp.py`, `r2_mlrp2.py`, `r2_adv.py`, `r2_dich.py` (round 2) | `T_∞` against an exact LP for the minimum payment; convergence in step 2; the full bound on random and adversarially searched MLRP settings | no violation |
| `Scratch6.lean` | `mlrp_gap_upper → ¬ port_theorem3_a_ge3 ∧ ¬ port_theorem7_a_ge3 ∧ ¬ port_theorem3_a ∧ ¬ port_theorem7_a` | kernel-checked, standard axioms |

## 8. Notes for a formalization

- **Step 1 is not a black-box use of Stage B's `theorem2_welfare`.** Applying it to the model without `top` has two obstacles. That sub-model can violate A2 (two remaining actions may tie for the best welfare), although the argument never uses A2. And one still needs `ALG(M without top) ≤ ALG(M)`, which is the case analysis of 2.4. Re-running the envelope argument directly, as above, avoids both.
- Lemma B only needs "`j_q` is a maximizer at `β_q` and at `β_{q+1}`"; no half-open interval structure is required.
- Step 2 needs one limit, `λ e^{−λ x_ω} Φ_a(λ) → F_{a,ω}`, which is the computation behind `prop_extreme_top_pos`. It needs no monotonicity of `Φ` in `λ` and no first-order dominance.
- Step 3 is three lines of algebra from the cross-multiplied MLRP.
