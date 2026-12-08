# Auditor B, round 3 (narrow confirmation)

## Summary

- **E1 is resolved exactly as I proposed.**
- **Nothing else in the main.tex section changed.**
- **`mlrp_gap_upper` is well-encoded and true.** I verified its proof outline and could not break
  it numerically.

**Verdict: SATISFIED.**

New scratch files are in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/B/`:
- `gap.py`: exact `OPT` (min-pay linear programs solved by vertex enumeration) and lower bounds on
  `CUR` (float grid plus high-precision extreme curvatures).
- `gapfast.py`: a vectorized lower bound on `CUR` over a λ-grid.
- `gap_random2.py`: the random MLRP test.
- `gap_adv.py`: the adversarial hill-climbing search.
- `step1.py`: a check of step (1) of the proof.

The current `CurvedContracts/Showcase.lean` is identical to `Showcase.round3.lean`.

## 1. E1 (`prop_small_m_strict_b`)

**Resolved as proposed.**
- The class is now
  `{t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0}`.
- With this class, Prop 5(a), (b) and (c) are exactly the cases of equality. The claim is still
  true and no longer trivially witnessed. For example, at `x = (1, 2, 3)` the contract
  `(1, 1.5, 3)` is in the class but is not curved.
- The new docstring paragraph is correct: it explains the `(−1, 0, 1)` witness and the Prop 5(b)
  equality.

**S (optional).** Two places still say only "strictly monotone in the reward and pay `0` at
reward `0`":
- the module-docstring bullet "Two readings of Prop 5's last sentence" (lines 171–173);
- the first sentence of the claim's own docstring.

Each could add "and positive at every positive reward".

## 2. No other main.tex statement changed

I compared, declaration by declaration, the statement bodies before the ports marker in
`Showcase.round2.lean` and `Showcase.round3.lean` (with `defdiff.py`):
- removed: none;
- added: none;
- changed: only `prop_small_m_strict_b`.

`rem_small_m_loss` changed in its docstring only (it is now marked as checked), and the docstring
is accurate: it matches my round-2 Motzkin check. All other hunks of the diff are module-docstring
text, or are in the ports section, which is outside my scope.

## 3. `mlrp_gap_upper` (line 3145; ports section, new claim)

### Encoding: correct

- **Actions and outcomes.** `Model (Fin n) (Fin m)`, so `n` is the number of actions, as in DRT's
  Theorems 3, 6 and 7.
- **Setting.** `IsMLRPSetting` is exactly DRT-Lean's MLRP setting:
  - `IsOrderedSetting`: A1–A3, `Monotone reward`, every outcome reachable;
  - `StrictMono M.reward`;
  - DRT's cost-ordered `MLRP`.
- **Values.** `OPT` is DRT's. `CUR` is main.tex's (`α ≥ 0`, no cap, payoff tie-broken for the
  principal).
- **`2 ≤ n` is needed.** With one action, `OPT = CUR = R`, and `0·CUR < R` when `R > 0`.
- **Every-outcome-reachable is not needed but harmless.** The proof only uses that the top
  *reachable* outcome has positive probability under the costliest action.
- **No junk values.** There is no division, and `CUR` and `OPT` are genuine suprema under A3.
- **Fit with Thm 6.** `port_theorem6` states MLRP settings with `n` actions and
  `OPT ≥ (n − 1 − ε)·CUR`, so the bound is tight.

### Truth: true. Auditor E's outline checks out

Let `top` be the costliest action. It is unique, since A1 makes costs strictly increasing in `R`,
and when `n ≥ 2` it is not the zero-cost action.

1. **Every `a ≠ top` has `welfare(a) ≤ (n − 1)·ALG`.**
   - Remove `top`. Because `top` has the largest `R`, it can only be the *last* segment of the
     linear envelope. So the breakpoints `α_q` of the remaining actions do not change, and the
     reduced model's best linear payoff `ALG'` is at most `ALG`. (A linear payoff is decreasing in
     `α` on each segment; the reduced model only extends `e_{N−1}`'s segment past `α_N`.)
   - DRT's telescoping argument at `α = 1`, which does not need A2, gives
     `welfare(a) ≤ V'(1) = R_{e_1} + Σ_{q≤K} (1 − α_q)(R_{e_q} − R_{e_{q−1}}) ≤ K·ALG'`, with
     `K ≤ n − 1`.
   - **Numerics** (`step1.py`, 19999 random settings satisfying `IsSetting`, MLRP not needed):
     `max_{a≠top} welfare(a)/((n − 1)·ALG) = 1.0` exactly. Equality occurs at `n = 2`.
2. **`CUR ≥ R_top − minpay(top)`.**
   - Under cost-ordered MLRP, `top` strictly FOSD-dominates every other action, because A1 makes
     the laws differ. So `Φ_top(λ)` is the largest `Φ` at every `λ`, and `Λ_top = ℝ`.
   - The top outcome has `F_{top,m} > 0`: take an action reaching it, apply MLRP to it and `top`,
     and use the fact that `F_top` is a law.
   - `minpay(top)` is the top-outcome bonus, value `max_k (c_top − c_k)/(1 − F_{k,m}/F_{top,m})`.
     Dual certificate: put `μ = F_{top,m}/(F_{top,m} − F_{k*,m})` on the maximizing `k*`. It is
     dual-feasible exactly by the MLRP inequality `F_{top,j}·F_{k*,m} ≤ F_{top,m}·F_{k*,j}`.
   - As `λ → ∞`, `ρ_{k,top}(λ) → F_{k,m}/F_{top,m}`, so `U_top(λ) → R_top − minpay(top)`.
     Since `CUR ≥ U_top(λ)` for every `λ`, the bound follows.
3. **Conclusion.** `OPT = max_a (R_a − minpay_a)`.
   - If the maximizer is not `top`: `OPT ≤ welfare(a) ≤ (n − 1)·ALG ≤ (n − 1)·CUR`.
   - If it is `top`: `OPT ≤ CUR ≤ (n − 1)·CUR`, because `CUR ≥ 0` and `n ≥ 2`.

### Numerical attempts to break it: none succeeded

Throughout, `OPT` is exact: per-action min-pay linear programs, solved by vertex enumeration.
`CUR` is a rigorous lower bound: realized payoffs at shares just above each action's least share,
where that action is the unique best response. The grid has 1401 values of λ up to `|λ|·x_max =
700`. Where needed, I added Decimal evaluations (120 digits) at `|λ| = s/gap` for
`s ∈ {30, …, 3000}`, where `gap` is the smallest reward gap.

- **Random MLRP settings** (`gap_random2.py`).
  - Setup: 1500 settings, `n = 2…4`, `m = 2…4`, TP₂ laws in cost order, A1–A3 enforced.
  - Result: **no violation**; the largest `OPT/((n−1)·CUR_lb)` is `1.000000001`.
  - The maximum is attained at `n = 2`, where `CUR = OPT` holds by Cor 28 and is only approached
    as `λ → ∞`. The first float-only pass showed seven "violations", all at `n = 2` with rewards
    packed so closely that the grid could not reach that limit. The extreme-λ evaluation closed
    all seven.
- **Adversarial hill-climbing** (`gap_adv.py`).
  - Setup: maximize `OPT/CUR` over the parameters (likelihood-ratio increments, base weights,
    reward gaps, cost fractions); `n ∈ {3, 4}`, `m ∈ {3, 4, 5}`, 6 restarts × 250 steps each.
  - Result: best `OPT/CUR` is **1.942 at `n = 3`** (bound 2) and **1.953 at `n = 4`** (bound 3).
    No violation.

## Verdict: **SATISFIED**

There are no E findings:
- Round-2 E1 is resolved as proposed.
- No other main.tex statement changed.
- `mlrp_gap_upper` is well-encoded, has a sound proof outline, and survived both numerical
  attacks.

There is one optional S: mention positivity in the two shorter descriptions of
`prop_small_m_strict_b`'s class.
