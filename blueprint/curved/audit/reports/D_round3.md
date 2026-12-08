# Auditor D, round 3: narrow confirmation

**Integrity.** `round2_to_round3.diff` is exactly the diff between `Showcase.round2.lean` (unchanged since my round-2
audit: same size and timestamp) and the current `CurvedContracts/Showcase.lean`, and `Showcase.round3.lean` is
byte-identical to the project file. The file has 172 `_verdict` theorems (171 + 1).

**Independence.** I did not read other auditors' reports, PORTING.md, or the phase directories.

**Work files** (in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/D/`):
- `gap.py`: exact `OPT` by LP vertex enumeration, and `CUR` over a curvature grid that goes up to `λ = 5·10⁶`;
- `gap2.py`, `gap3.py`, `gap4.py`: random tests;
- `adv.py`: an adversarial hill-climbing search.

## 1. E2 is resolved

`prop_small_m_strict_b`'s class is now
`{t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧ ∀ j j', x j < x j' → t j < t j'} ∪ {0}`.
This is exactly the fix I proposed.

- **Equality cases.** Prop 5(a)–(c) are now exactly the cases of equality:
  - (a) gives `{t_1 = 0 < t_2} ∪ {0}`;
  - (b) gives `{0 < t_1 < t_2} ∪ {0}`;
  - (c) gives `{t_1 = 0 < t_2 < t_3} ∪ {0}`.
- **No trivial witness.** The negative or zero-start witnesses no longer belong to the class.
- **Still true.** Curved contracts are in the class: with `α > 0` they are 0 at reward 0, positive at positive rewards,
  and strictly increasing. The strict inclusion is the dimension statement: dimension 2 against `m − #zeros ≥ 3`.
- **Docstring.** The new docstring is accurate.

## 2. The diff contains nothing else

Only two code-level changes:
- the class of `prop_small_m_strict_b`;
- the new `mlrp_gap_upper` with its verdict.

Everything else is docstrings or comments:
- the envelope tie-break note;
- the companion table rows and counts;
- the `rem_small_m_loss` sketch note, which is now marked as checked, matching my round-2 suggestion;
- the `port_lemma2` and `port_lemma2_welfare` docstrings;
- the EXPECTED FALSE comments and docstrings on `port_theorem3_a`, `port_theorem7_a` and the two `_ge3` variants.

No other statement or definition changed.

## 3. `mlrp_gap_upper` (line ~3145)

### Encoding: faithful

`∀ {n m} (M : Model (Fin n) (Fin m)), IsMLRPSetting M → 2 ≤ n → OPT M ≤ ((n : ℝ) − 1) * CUR M`.

- `n` is the number of actions.
- `IsMLRPSetting` supplies everything the proof needs:
  - A1–A3;
  - DRT's cost-ordered MLRP;
  - `EveryOutcomeReachable`;
  - **`StrictMono M.reward`**, which is essential: with tied top rewards (witness T of round 1), curved contracts
    cannot single out one top outcome.
- `2 ≤ n` is needed, as the docstring says.
- Junk and vacuity: `m ≥ 1` is forced by the existence of laws. `m = 1` with `n ≥ 2` contradicts A1, so that case is
  vacuous and harmless. `OPT` and `CUR` are genuine suprema.

### Truth: TRUE

I checked the outline independently, step by step. It holds. One wording in step 1 is ambiguous, and its weaker
reading would not suffice (see the suggestion at the end). Write `T` for the costliest action; by A1 it is unique and
has the highest `R`.

**Step 1: `W_a ≤ (n − 1)·ALG` for every `a ≠ T`.** This uses the full setting, not the setting with `T` removed.
Let `N = |I_N|`.
- If `N ≤ n − 1`, DRT Thm 2 (welfare version, Stage B `theorem2_welfare`) gives `W_a ≤ N·ALG ≤ (n − 1)·ALG` for every
  `a`.
- If `N = n`, every action is linearly implementable. Enumerating by `R` gives `T = e_{n−1}`, so `a = e_k` with
  `k ≤ n − 2`. DRT Lemma 4 then gives `W_{e_k} ≤ Σ_{i ≤ k} (1 − α_{i−1,i}) R_{e_i}`. Each term is the payoff of the
  linear contract `α_i` (Cor 3, with the tie going to the higher `R`), so it is `≤ ALG`. Hence
  `W_a ≤ (k + 1)·ALG ≤ (n − 1)·ALG`.
- Caution: "the envelope without top", read as "apply Thm 2 to the setting with `T` deleted", would give the weaker
  `(n − 1)·ALG'`. Removing an action can raise the best linear payoff, so `ALG' ≥ ALG` is possible, and that reading
  does not prove the step. The full-setting argument above is the correct one.

**Step 2: `R_T − minpay(T) ≤ CUR`.**
- **Top-outcome probabilities.** MLR against each cheaper `k` (all `k ≠ T`, since costs are injective) gives
  `F_{T,j} F_{k,m} ≤ F_{T,m} F_{k,j}` for `j < m`. Summing over `j` gives `F_{k,m} ≤ F_{T,m}`. Equality would force
  `F_k = F_T`, so `R_k = R_T`, which contradicts A1. Reachability gives `F_{T,m} > 0`.
- **Limit of the curved payment.** With `x_m` the unique largest reward (`StrictMono`, and `x_m > 0`), for large `λ`
  we have `Φ_T > Φ_k` for all `k`, and `ρ_{kT}(λ) → F_{k,m}/F_{T,m} < 1`. So `T ∈ Λ_T` and
  `P_T(λ) → max_k (c_T − c_k)/(1 − F_{k,m}/F_{T,m})`, which is the top-only min-pay.
- **Top-only min-pay is the min-pay.** `T` is weakly implementable (by a large top bonus), so DRT Lemma 7 (Stage B)
  says the min-pay over all LL contracts is attained by a top-only contract.
- **Conclusion.** At the curved contract `(α_min(λ), λ)`, the principal's tie-break earns at least
  `R_T − P_T(λ) → R_T − minpay(T)`.

**Step 3.** Every LL contract implements some action, by A3.
- If it implements `a ≠ T`, its payoff is at most `W_a ≤ (n − 1)·ALG ≤ (n − 1)·CUR`.
- If it implements `T`, its payoff is at most `R_T − minpay(T) ≤ CUR ≤ (n − 1)·CUR`, using `n ≥ 2` and `CUR ≥ 0`.

Taking the supremum gives `OPT ≤ (n − 1)·CUR`. Step 1 does not use MLRP; step 2 uses MLRP, strictly increasing
rewards and reachability.

### Numerics: no violation

| Test | Result |
|---|---|
| Random MLRP settings (`gap2.py`), 2168 instances with `n = 3..5`, `m = 2..5`, rows built with increasing likelihood ratios (zero-mass prefixes allowed) | 0 violations; largest `OPT/CUR` was 1.01, 1.09 and 1.03 for `n = 3, 4, 5` |
| Step 1 directly (`gap3.py`), 1212 instances | 0 cases with `W_a > (n − 1)·ALG` for `a ≠ T` |
| Step 2 directly (`gap3.py`, `gap4.py`) | `P_T(λ) → minpay(T)`; the two apparent gaps at `λ = 5000` close at `λ = 5·10⁴` (reward gaps of order `10⁻³`) |
| Adversarial hill-climbing (`adv.py`), maximizing `OPT/CUR` | best `n = 3`: 1.01 (`m = 3`), 1.30 (`m = 4`), 1.53 (`m = 5`), against the bound 2; best `n = 4`: 1.46 (`m = 4`), 1.43 (`m = 3`), against the bound 3; no violation |

### Consequences: correct

- The `_ge3` variants (`IsMLRPSetting`, `3 ≤ n`, `ε = 1/2`) would need `(n − 1/2)·CUR ≤ OPT ≤ (n − 1)·CUR` with
  `CUR > 0`, which is impossible. So EXPECTED FALSE is right.
- With `port_theorem6` (`CUR ≤ MON` plus DRT Thm 6), the bound `n − 1` is tight over MLRP settings. The two claims are
  consistent.

### Suggestion (S, docstring)

In the outline, replace "by DRT's Thm 2 argument on the envelope without top" with the exact derivation:

> Thm 2 (welfare) when `N ≤ n − 1`; Lemma 4 on the prefix `e_0, …, e_k` of the **full** setting's `I_N` when `N = n`.

This avoids the reduced-setting reading. Under that reading, `ALG` of the setting without `T` can exceed `ALG`, and
the step would not go through. Also, the table entry "true (likely)" can become "true", since the argument above is
complete given Stage B's DRT results.

## Verdict

**SATISFIED.** There are no E findings: E2 is resolved, the diff contains nothing else, and `mlrp_gap_upper` is
faithfully encoded and true, with a complete proof and no numerical counterexample. One optional docstring suggestion
remains, about the wording of step 1.
