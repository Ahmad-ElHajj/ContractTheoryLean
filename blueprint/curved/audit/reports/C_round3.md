# Auditor C — round 3 (port fidelity; narrow confirmation)

Inputs: `round2_to_round3.diff` (184 lines) and `CurvedContracts/Showcase.lean`, which is byte-identical
to `curved/Showcase.round3.lean`. I did not edit any project file. Scratch is in `audit/C3/`.

## 1. Relabelling, comments and docstrings; no port statement changed

* **Code-only diff.** With comments and docstrings stripped, the diff has exactly two code changes:
  * `prop_small_m_strict_b` gained the hypothesis `(∀ j, 0 < x j → 0 < t j)`. This is a main.tex claim, outside my scope.
  * The new `def mlrp_gap_upper` and its `sorry` verdict were added.

  **No `port_*` statement and no `_ge3` statement changed.**
* **`_ge3` "EXPECTED FALSE" comments.** The logic is correct. Suppose `OPT ≤ (n−1)·CUR` and `0 < CUR`. Then `(n−ε)·CUR ≤ OPT` gives `n − ε ≤ n − 1`, so `ε ≥ 1`. At `n = 3`, `ε = 1/2` the `_ge3` claim therefore fails. The `n` in the claim is the action count (`Fin n`), which is the same `n` as in `mlrp_gap_upper`.
  * The comment on `port_theorem3_a` / `port_theorem7_a` ("also fails at every n ≥ 2 by `mlrp_gap_upper`") is correct. At n = 1, `(1−ε)·CUR ≤ OPT` is true: one action means `CUR = OPT = R`. So the originals are refuted from n = 2, and n = 2 was already refuted in round 1.
* **Companions table.** The table and the count (172) agree with the declarations. In the `_ge3` docstrings, "expected false too, by `mlrp_gap_upper`" is right. With §3 below, it can become "false (given `mlrp_gap_upper`)".
* **S1–S3 from round 2 are applied correctly.** The `port_lemma2_welfare` bullet ("holds for every α and every model, reduces to DRT's Lemma 2 at λ = 0") matches what I proved in round 2 (`C2/lean/Lemma2Welfare.lean`, `Lemma2Reduce.lean`).
* **My round-2 verdict is superseded.** In round 2 I called the `_ge3` claims OPEN. That is superseded: auditor E is right, and they are false (see §3).

## 2. Encoding of `mlrp_gap_upper`

```lean
def mlrp_gap_upper : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsMLRPSetting M → 2 ≤ n →
    OPT M ≤ ((n : ℝ) - 1) * CUR M
```

The encoding is faithful to the intended mathematical statement.

* **`IsMLRPSetting`** supplies everything the proof needs:
  * A1: injective `R`, and a higher `R` costs strictly more;
  * A2 and A3;
  * nonnegative rewards;
  * every outcome reachable;
  * `StrictMono reward`;
  * MLRP, for pairs with `c_a < c_{a'}`.

  The proof uses A1, A3, reachability, `StrictMono` and MLRP. A2 is used only through the Stage B lemmas.
* **`2 ≤ n` is necessary.** For n = 1, A3 forces `c = 0`, so `OPT = R` while `(n−1)·CUR = 0`. The docstring's "`OPT = R − c` can be positive" is correct (`c = 0`); writing "`OPT = R`" would be slightly clearer.
* **Degenerate cases.**
  * `n = 0` is vacuous (A3 needs an action).
  * `m ≤ 1` with `n ≥ 2` is vacuous: A1 needs distinct expected rewards, so at least two outcomes.
* **No junk-value risk.**
  * `OPT` and `CUR` are `sSup`s of sets bounded above by `max_a R_a`, and each set contains the zero contract.
  * Every curved contract `α φ_λ(x)` with `α ≥ 0` and `x ≥ 0` is limited-liability, so `ALG ≤ CUR ≤ OPT` and `0 ≤ CUR`.
  * The inequality is therefore not satisfied or violated by a junk 0.

## 3. Truth of `mlrp_gap_upper`: TRUE (my own proof, checked step by step)

Notation:
* `top` is the action with the largest `R`. Under A1 it is also the strictly costliest, `c_b < c_top` for all `b ≠ top`.
* `ℓ` is the last outcome, the unique largest reward (by `StrictMono`).
* `z` is the zero-cost action (A3). It is unique by A1.
* `n ≥ 2` gives `c_top > 0`.

### Step (1): `welfare a ≤ (n−1)·ALG` for every `a ≠ top`. Correct.

E's justification is "Thm 2 on the envelope without top". It can be made to work, but it is not the cleanest route. Here is a direct case split using Stage B results. Each is proved in `LinearContractTheory/Results/`; none of those 44 files contains `sorry`.

* **Case `N ≤ n − 1`.** `theorem2_welfare` gives `welfare a ≤ N·ALG ≤ (n−1)·ALG`, using `ALG ≥ 0`.
* **Case `N = n`.** Every action is linearly implementable, so the enumeration `e` lists all actions by increasing `R`, and `top = e (n−1)`. Write `a ≠ top` as `a = e k` with `k ≤ n−2`.
  * `lemma4` gives `welfare (e k) ≤ Σ_{i≤k} (1 − α_{i−1,i}) R_{e i}`.
  * Each summand is the principal's payoff from the linear contract `α_i = minShare (e i) = chainShare e i` (`corollary3`). By `corollary1` that contract implements `e i`, with `α_i ∈ [0,1]`. So each summand is `≤ ALG`.
  * Hence `welfare a ≤ (k+1)·ALG ≤ (n−1)·ALG`.

E's route, deleting `top` to get `M'`, needs two extra facts:

* **(i) `ALG(M') ≤ ALG(M)`. True, pointwise in α.** Let `α*` be the first α at which `top` is an agent best response.
  * For `α < α*`, the best-response sets in `M` and `M'` agree.
  * For `α > α*`, `top` is the unique best response in `M`, because it has the strictly largest slope `R`. Then `(1−α)·R_b ≤ (1−α)·R_top`.
  * At `α = α*`, `M'`'s best-response set is `M`'s set minus `top`. The principal's tie-break then gives `M` at least as much.
* **(ii) Thm 2 must apply to `M'`.** A1 and A3 survive the deletion, but **A2 can fail** in `M'`: two remaining actions can tie for welfare once `top` is gone. Stage B's `theorem2_welfare` assumes `IsSetting`, which includes A2. E's route therefore needs either an A2-free Thm 2 (DRT remark that A2 is inessential), or a perturbation argument.

The case split above avoids both issues. **S1:** cite it in the docstring instead.

Numerical check (`C3/step1.py`, exact rationals):
* 24,906 + 3,319 random `IsSetting` instances. The maximum of `welfare a / ((n−1)·ALG)` over `a ≠ top` is `1.0` (equality cases only), with 0 violations.
* `ALG(M − top) > ALG(M)` occurred 0 times.

### Step (2): `CUR ≥ R_top − minpay(top)`. Correct.

The claim needs three ingredients:

* **(a) `F_{top,ℓ} > F_{b,ℓ}` for every `b ≠ top`.**
  * If `F_{top,ℓ} = 0`, then MLRP for the pair (b, top), which applies because `c_b < c_top`, gives `F_{top,j}·F_{b,ℓ} ≤ 0` for all `j < ℓ`. Since `F_top` has mass somewhere below `ℓ`, this forces `F_{b,ℓ} = 0` for every `b`. That contradicts reachability.
  * Summing the MLRP inequalities `F_{top,j}·F_{b,ℓ} ≤ F_{top,ℓ}·F_{b,j}` over `j < ℓ` gives `F_{b,ℓ} ≤ F_{top,ℓ}`.
  * Equality would force `F_b = F_top`, hence `R_b = R_top`, which contradicts A1 (injectivity).
* **(b) Minimal payment for `top` is a bonus on `ℓ`.** Let `r_b = F_{b,ℓ}/F_{top,ℓ} < 1`.
  * MLRP gives `F_{b,j}/F_{top,j} ≥ r_b` wherever `F_{top,j} > 0`. So for every `t ≥ 0`, `Σ_j (F_{top,j} − F_{b,j})·t_j ≤ (1 − r_b)·E_top[t]`.
  * Hence any contract implementing `top` pays `E_top[t] ≥ P* := max_{b≠top} (c_top − c_b)/(1 − r_b)`.
  * The bonus `t_ℓ = P*/F_{top,ℓ}` meets every incentive constraint with equality or better.
  * IR holds: the `b = z` term gives `P* ≥ c_top`.
  * So `minpay(top) = P*`. This is a one-line dual certificate and needs no LP machinery.
* **(c) Curved contracts approach it.**
  * As `λ → ∞`, `ε_j(λ) = φ_λ(x_j)/φ_λ(x_ℓ) → 1[j = ℓ]`, using `StrictMono`: `ℓ` is the unique maximum.
  * So `S_b(λ) = F_b·ε(λ) → F_{b,ℓ}`, and for large λ, `S_top(λ) > S_b(λ)` for every `b`.
  * Take `g_λ = max(max_b (c_top − c_b)/(S_top − S_b), c_top/S_top)`. Then `top` is an agent best response and IR holds, and the payment is `g_λ·S_top(λ) → P*`.
  * The principal's tie-break can only raise the payoff.
  * So `CUR ≥ R_top − P*`.

  Numerical check (`C3/step2_check.py`) on 3,000 random MLRP settings (n, m ∈ 2..5, some with sparse supports):
  * the LP minimum payment for `top` equals `P*` to within 6·10⁻¹⁰ (relative);
  * the curved payment `g_λ·S_top(λ)` at λ = 2000 is within 1.5·10⁻¹³ of `P*`.

  This is the same argument as `port_lemma7_a_strict`. Both `StrictMono` and reachability are genuinely used, and both are inside `IsMLRPSetting`.

### Step (3): combination. Correct.

* Under A3 every limited-liability `t` implements some `a` (`Definition.lean:433`).
* IR, which follows from best response against `z` and `t ≥ 0`, gives `E_a[t] ≥ c_a`.
* If `a ≠ top`: `payoff ≤ welfare a ≤ (n−1)·ALG ≤ (n−1)·CUR`.
* If `a = top`: `payoff ≤ R_top − P* ≤ CUR ≤ (n−1)·CUR`, using `CUR ≥ 0` and `n − 1 ≥ 1`.
* Then `csSup_le` concludes. Attainment of `OPT` is not needed.

**Verdict: `mlrp_gap_upper` is TRUE.**
* The proof reduces to Stage B's `theorem2_welfare`, `lemma4`, `corollary1` and `corollary3` (all proved), the elementary MLRP dual bound, and the λ → ∞ limit of `port_lemma7_a_strict`.
* Together with `port_theorem6` (`(n−1−ε)·CUR ≤ OPT` on MLRP settings), the worst case of `OPT/CUR` over MLRP settings is exactly `n − 1`.
* Consequently `port_theorem3_a_ge3` and `port_theorem7_a_ge3` are **false**, not open.

## 4. Numerical attack (aiming for `OPT/CUR > n − 1`)

All checks use the float engine `C2/core2.py`:
* `OPT` is computed by LP vertex enumeration.
* `CUR` is computed with stable large-λ normalization, over λ ∈ [−10³, 10⁷].

A coarse λ grid can only underestimate `CUR`, so it can only produce false alarms. Every alarm was re-checked on a fine grid of 3,800 λ values.

**DRT Thm 6 calibration (`C3/thm6_calib.py`).** OPT/CUR approaches n − 1 from below:

| n | OPT/CUR, ε decreasing |
|---|---|
| 3 | 1.898, 1.9495, 1.98 |
| 4 | 2.7955, 2.8988, 2.9599 |
| 5 | 3.6922, 3.8479, 3.9398 |

* At ε = 0.05, step (1) is the binding bound (0.975, 0.967 and 0.963 of its limit).
* `OPT/((n−1)·CUR)` is 0.975, 0.966 and 0.962.

**Adversarial hill-climb (`C3/attack.py`, log `C3/attack.log`).** The search maximizes `OPT/((n−1)·CUR)` over valid MLRP settings (A1–A3, `StrictMono`, reachability, MLRP checked at every step). Runs used n ∈ {3, 4, 5}, m ∈ {3, 4, 5}, Thm 6 seeds and random seeds, 4000 steps per run.

| n | best ratio, Thm 6 seeds | best ratio, random seeds |
|---|---|---|
| 3 | 0.9724 | 0.844 |
| 4 | 0.9720 | 0.576 |
| 5 | 0.9357 | 0.338 (both n = 5, m = 5 runs hit the 600 s timeout with no output: the vertex-enumeration LP is too slow there) |

* **No genuine alarm.** Four runs printed "VIOLATION? inf". I re-checked each instance (`C3/inf_check.py`). In every one, **all non-null actions have negative welfare**, so `OPT = 0 = CUR`: a 0/0 artifact of the ratio function, not a violation. The bound `0 ≤ 0` holds.
  * These alarms stopped three Thm 6 runs early. I re-ran them with the 0/0 case handled (`C3/attack2.py`, log `C3/attack2.log`): the bests were 0.9720 and 0.9225 (n = 4) and 0.9357 (n = 5), with 0 alarms. Handling the 0/0 case did not raise any best.
* **Seeding gap.** The m = 5 Thm 6 seeds were rejected as invalid: the padding outcomes were unreachable. The m = 5 range was covered by random seeds only.
* **Cross-check with E.** E's adversarial best of 1.83–1.88 at n = 3 corresponds to a normalized 0.92–0.94, consistent with my 0.97. No search found a ratio above `n − 1`.

## Suggestions (S)

* **S1.** In the `mlrp_gap_upper` docstring, replace step (1)'s "Thm 2 on the envelope without `top`" with the case split of §3 (`theorem2_welfare` if `N ≤ n−1`; `lemma4` + `corollary1` + `corollary3` if `N = n`). Alternatively, note that the deletion route needs `ALG(M − top) ≤ ALG(M)` and a Thm 2 without A2, since A2 can fail in `M − top`.
* **S2.** In step (2), name the ingredients: (a) `F_{top,ℓ} > F_{b,ℓ}` from MLRP, A1 and reachability; (b) the one-line dual bound; (c) `StrictMono` for the λ → ∞ limit.
* **S3.** In the companions table, change the `mlrp_gap_upper` verdict from "true (likely)" to "true". Change the `_ge3` docstrings from "expected false" to "false (given `mlrp_gap_upper`)".
* **S4 (cosmetic).** In the docstring, write "with one action, `OPT = R > 0` is possible (A3 forces `c = 0`)".

No E-def, E-stmt or E-junk findings. Nothing is classed F.

**SATISFIED**
