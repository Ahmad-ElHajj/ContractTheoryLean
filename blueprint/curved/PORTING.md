# Porting table: DRT (Stage B) → curved contracts (Stage C)

Stage C step C0. This table covers every theorem of `LinearContractTheory/Showcase.lean` (49, Showcase order). For each one it gives the curved-contract port or ports, the role mapping, an **expected** verdict and the overlap with `main.tex`. The Stage C Showcase writer states the ports from this table; auditor C checks them against it.

**Status.** This is a planning document, not a proof. The verdicts are expectations. Every "likely false" comes with a witness instance (§4); each instance was checked numerically (numpy, scripts in `/tmp/claude-1000/s/632937414102/scratchpad/porting/`, a temporary location) and, where stated, by hand in exact arithmetic. The witnesses still need machine-checked refutations.

---

## 0. Conventions

- **λ** is written `lam` in Lean. A **fixed-λ port** is the original statement with `∀ lam` in front and the linear objects replaced by their curvature-`lam` analogues. A **sup port** replaces the linear class by the whole curved class (all `α ≥ 0`, all `lam`).
- **Hypotheses are the originals, verbatim** (`IsSetting`, `IsMLRPSetting`, `IsOrderedSetting`, `IsCostRangeSetting`, `IsAmbiguous`, …). A hypothesis is ported only if it mentions a linear-contract object; every such case is flagged in the row.
- **Verdict vocabulary:** *likely true*, *likely false* (with a witness from §4), *unclear* (no strong expectation), *open problem* (a research question; main.tex lists it or its analogue as open).
- **Suggested Lean names:** `port_<stageBName>` for a single port, `port_<stageBName>_a` / `_b` for two, each with a `…_verdict` theorem.
- **Role tags.** `[slope]`: R is the agent's expected payment per unit of α, so it becomes Φ. `[rev]`: R is the principal's revenue, so it stays R.
- **Abbreviations** (M, `lam`, `α` implicit where clear):

| Text | Lean |
|---|---|
| `cw α λ` | `curvedWage M α lam` |
| `acw α₀ α₁ λ` | `affineCurvedWage M α₀ α₁ lam` |
| `Φ a λ` | `expTransfer M lam a` |
| `R a`, `W a`, `c a` | `expReward M a`, `welfare M a`, `M.cost a` |
| `Impl λ`, `N λ` | `curvedImpl M lam`, `Ncurved M lam` |
| `ms λ a`, `is λ a a'`, `cs λ e i` | `minShareCurved M lam a`, `indiffShareCurved M lam a a'`, `chainShareCurved M lam e i` |
| `Enum λ e` | `IsCurvedImplEnum M lam e` |
| `Env λ α a` | `OnUpperEnvelope (fun b => expTransfer M lam b) M.cost α a` |
| `Λ a`, `P a λ` | `curvatureSet M a`, `minCurvedPayment M lam a` |
| `CURλ`, `CUR`, `Ncur` | `CURat M lam`, `CUR M`, `NcurvedAny M` |

---

## 1. Curved analogues of the DRT objects

### 1.1 Objects taken from main.tex (already in the Showcase brief)

| Name | Definition | At λ = 0 | Mirrors |
|---|---|---|---|
| `curvedTransform lam y` = φ_λ(y) | `if lam = 0 then y else (exp (lam*y) − 1)/lam` | `y` (by `if_pos rfl`) | — |
| `curvedWage M α lam` | `fun j => α * φ_λ(x_j)` | `linearWage M α` (pointwise) | `linearWage` |
| `expTransfer M lam a` = Φ_a(λ) | `M.payment (fun j => φ_λ(x_j)) a` | `expReward M a` | `expReward`, **in its `[slope]` role only** |
| `curvatureSet M a` = Λ_a | `{lam ∣ ∃ α ≥ 0, M.BestResponse (cw α lam) a}`: agent side, no tie-break, no IR, no cap on α | `0 ∈ Λ_a` iff `a` is a best response to some linear `α ≥ 0`. This is a superset of `linImpl` (no cap, no tie-break). | atlas `WeaklyImplementable`, restricted to the class |
| `minCurvedPayment M lam a` = P_a(λ) | `sInf {α·Φ a λ ∣ α ≥ 0, M.BestResponse (cw α lam) a}` (main.tex's formula is a *claim*) | min linear payment for `a` | `IsMinPay`, within the class |
| `CURat M lam` | `sSup {payoff M (cw α lam) ∣ α ≥ 0}` | `ALG M` | `ALG` |
| `CUR M` | `sSup {payoff M (cw α lam) ∣ α ≥ 0, lam : ℝ}` | `ALG M ≤ CUR M` | `ALG` (class = all curved) |

Facts the Showcase/DefinitionTests should pin down (prelims, not claims):
- `M.payment (cw α λ) a = α·Φ a λ`; `agentUtility = α·Φ a λ − c a`; `profit = R a − α·Φ a λ`.
- `cw α λ` has limited liability for `α ≥ 0` (rewards ≥ 0). It is monotone when `Monotone M.reward`.
- `ALG ≤ CUR ≤ MON ≤ OPT` under `IsOrderedSetting`.
- `CURat M lam = U*(λ)` (main.tex §6) under `IsSetting`.
- `curvedImpl M 0 = linImpl M`, `CURat M 0 = ALG M`.

### 1.2 New objects needed only by the ports (fixed `lam`)

| Name | Definition | At λ = 0 | Mirrors | Used by |
|---|---|---|---|---|
| `curvedImpl M lam : Set A` | `{a ∣ ∃ α ∈ Icc 0 1, Implements M (cw α lam) a}` | `linImpl M` | `linImpl` | §3 ports, Thm 2/7 |
| `Ncurved M lam : ℕ` (N_λ) | `(curvedImpl M lam).ncard` | `N M` | `N` | Cor 1–3, Lemma 4–5, Thm 2, Thm 7 |
| `minShareCurved M lam a` | `sInf {α ∈ Icc 0 1 ∣ Implements M (cw α lam) a}` | `minShare M a` | `minShare` | Cor 1, Cor 3 |
| `indiffShareCurved M lam a a'` | `(c a' − c a) / (Φ a' λ − Φ a λ)` `[slope]` | `indiffShare M a a'` | `indiffShare` | Obs 3, Obs 3 ex., Obs 6 |
| `IsCurvedImplEnum M lam e` | `StrictMonoOn (fun i => Φ (e i) λ) (Iio (N λ)) ∧ e '' Iio (N λ) = curvedImpl M lam` | `IsLinImplEnum M e` | `IsLinImplEnum` | §3, §5 ports |
| `chainShareCurved M lam e i` | `if i = 0 then c (e 0) / Φ (e 0) λ else is λ (e (i−1)) (e i)` | `chainShare M e i` | `chainShare` | Cor 3, Lemma 4 |
| `NcurvedAny M : ℕ` (Ncur) | `(⋃ lam, curvedImpl M lam).ncard` | (≥ `N M`, since `curvedImpl M 0 = linImpl M`) | `N` for the whole curved class | Thm 2(b), Thm 2w(b), Thm 7(a) |
| `affineCurvedWage M α₀ α₁ lam` | `fun j => α₀ + α₁ * φ_λ(x_j)` | `affineWage M α₀ α₁` | `affineWage` (DRT §2, §4) | Obs 5, Lemma 3, Cor 5 |
| *(no new def)* envelope with slopes Φ | `OnUpperEnvelope (fun a => Φ a λ) M.cost α a` (reuse the DRT predicate) | `OnUpperEnvelope (expReward M) M.cost α a` | `OnUpperEnvelope` | Lemma 1, Lemma 2 |

### 1.3 Robust optimality (DRT §4) objects

The DRT ambiguity set ("the principal knows only R_a") uses R in both roles: it is the principal's revenue `[rev]`, and the one statistic that linear contracts depend on `[slope]`. Two readings follow. **Reading B is primary.**

- **Reading B (role-respecting; main.tex Open question 4).** The principal knows `R_a` `[rev]` and `T_a := Φ_a(λ)` `[slope]` for one fixed `lam`. The new objects are in `namespace AmbiguousSetting`; `T : A → ℝ` is Φ̂.
  - `S.curvedContract α lam := fun j => α * φ_λ(S.reward j)`, and `S.affineCurvedContract α₀ α₁ lam`. These are definitionally `cw` / `acw` of every `S.toModel F`.
  - `S.CompatibleAt lam T F := S.Compatible F ∧ ∀ a, expectedUtility (fun j => φ_λ(S.reward j)) (F a) = T a`.
  - `S.worstCaseAt lam T t := sInf {payoff (S.toModel F) t ∣ F, S.CompatibleAt lam T F}`.
  - `S.IsAmbiguousAt lam T := S.IsAmbiguous ∧ ∃ F, S.CompatibleAt lam T F`. `IsAmbiguous` is kept verbatim, including `3 ≤ card O`, even though two moment constraints pin F down when m = 3.
  - `S.IsOptimalCurvedAt lam T α := 0 ≤ α ∧ ∀ F, S.CompatibleAt lam T F → ∀ β ≥ 0, payoff_F (curvedContract β lam) ≤ payoff_F (curvedContract α lam)`.
  - At `lam = 0` with `T = S.expReward`, `CompatibleAt ↔ Compatible`, so `worstCaseAt = worstCase` and `IsOptimalCurvedAt = IsOptimalLinear`.
- **Reading A (literal).** DRT's `AmbiguousSetting`, `Compatible` and `worstCase` are unchanged; the contract is curved at a fixed `lam`. It needs one extra definition:
  - `S.IsOptimalCurved lam α := 0 ≤ α ∧ ∀ F, S.Compatible F → ∀ β ≥ 0, payoff_F (curvedContract β lam) ≤ payoff_F (curvedContract α lam)`. At `lam = 0` this is `IsOptimalLinear`.

### 1.4 Modelling decisions (the orchestrator should confirm them)

1. **The two roles of R.** Every substitution below is tagged `[slope]` or `[rev]`:
   - **Becomes Φ (`[slope]`):** α·R in payments; line slopes; `indiffShare`; the sort key of the enumeration; `c/R` in `chainShare`.
   - **Stays R (`[rev]`):** revenue terms (`(1−α)R_a` becomes `R_a − α·Φ_a`, never `(1−α)·Φ_a`); welfare `R − c`; the assumptions A1–A4; the bucket hypotheses `R_a ∈ [1, H)` and `K`.
2. **The α ∈ [0,1] cap is kept** in `curvedImpl`, `minShareCurved` and every port whose original has `α ∈ Icc 0 1`. Reasons:
   - it gives exact reduction at λ = 0;
   - with `α ≥ 0` instead, `curvedImpl M 0 ≠ linImpl M`, and the Cor 2(b) port fails *already at λ = 0* (actions reachable only with α > 1 have lower welfare).

   main.tex uses `α ≥ 0` (its Λ_a and P_a do). The orchestrator may prefer `α ≥ 0`; the rows note where that would change a verdict.
3. **Tie-breaking.** The ports use DRT-Lean's `Implements`/`payoff` (ties to the principal). Among tied best responses the principal maximizes `R − α·Φ`. That equals maximizing **welfare** `R − c` (the agent's utility is constant on the tie). It is *not* "highest Φ" or "highest R". This is the source of three refutations (Obs 2, Lemma 2, Cor 1).
4. **A1 on G versus A1 on G_λ.** The ports keep A1 on G (`(R, c)`). They do *not* assume A1 on G_λ = (c, F, φ_λ∘x), i.e. Φ injective and ordered with c.
   - A1 on G still gives **c injective**, and that suffices for the envelope-geometry ports (Lemma 1(b), Cor 3, the enumeration).
   - Under A1 on G, `Φ`-order, `c`-order and `R`-order coincide on every set of tied or envelope actions. So "highest Φ" and "highest R" give the same `Env λ`.

---

## 2. Index (Showcase order)

| # | Lean name | DRT | Group | Ports → expected verdict |
|---|---|---|---|---|
| 1 | `proposition1` | Prop 1 | G2 | none |
| 2 | `proposition1_converse_fails` | Prop 1 (ii) | G2 | none |
| 3 | `exists_implements_of_limitedLiability` | §2 | G2 | 1 → true |
| 4 | `optimalContract_exists` | §2 LP | G2 | (a) true, (b) **false** |
| 5 | `optimalContract_exists_sparse` | §2, A.3 | G2 | none |
| 6 | `observation1` | Obs 1 | G1 | true |
| 7 | `linearShare_le_one_wlog` | §3 | G1 | (a) **false**, (b) **false** |
| 8 | `observation2` | Obs 2 | G1 | **false** |
| 9 | `observation3` | Obs 3 | G3 | true |
| 10 | `observation3_example` | App. D.1 | G1 | **false** |
| 11 | `exists_linImplEnum` | §3 | G1 | true |
| 12 | `lemma1` | Lemma 1 | G1 | (a) **false**, (b) true |
| 13 | `lemma2` | Lemma 2 | G1 | **false** |
| 14 | `corollary1` | Cor 1 | G1 | **false** |
| 15 | `corollary2` | Cor 2 | G1 | (a) **false**, (b) true |
| 16 | `corollary3` | Cor 3 | G1 | true |
| 17 | `corollary4` | Cor 4 | G1 | (a) true, (b) **false** |
| 18 | `observation4` | Obs 4 | G2 | none |
| 19 | `observation5` | Obs 5 | G1 | true |
| 20 | `lemma3` | Lemma 3 | G1 | (B) **false**, (A) true |
| 21 | `corollary5` | Cor 5 | G1 | (B) true, (A) true |
| 22 | `optimalLinear_exists` | §4 | G1 | (B) true, (A) **false** |
| 23 | `theorem1` | Thm 1 | G1 | (B) **false**, (A) **false** |
| 24 | `observation6` | Obs 6 | G1 | **false** |
| 25 | `lemma4` | Lemma 4 | G1 | **false** |
| 26 | `lemma5` | Lemma 5 | G1 | **false** |
| 27 | `theorem2` | Thm 2 | G1 | (a) **false**, (b) true |
| 28 | `theorem2_welfare` | Thm 2 (welfare) | G1 | (a) **false**, (b) true |
| 29 | `theorem3` | Thm 3 | G1 | (a) **false**, (b) true |
| 30 | `theorem7` | Thm 7 | G1 | (a) **false**, (b) true |
| 31 | `theorem4` | Thm 4 | G1 | (a) **false**, (b) true |
| 32 | `corollary6` | Cor 6 | G1 | (a) open, (b) unclear |
| 33 | `theorem5` | Thm 5 | G1 | (a) **false**, (b) true |
| 34 | `corollary7` | Cor 7 | G1 | (a) open, (b) unclear |
| 35 | `theorem6` | Thm 6 | G3 | true |
| 36 | `proposition2` | Prop 2 | G3 | true |
| 37 | `proposition3` | Prop 3 | G2 | **false** |
| 38 | `lemma6` | Lemma 6 | G2 | none |
| 39–42 | `example3`–`example6` | Ex 3–6 | G2 | none |
| 43 | `proposition5` | Prop 5 | G2 | (a) **false**, (b) **false** |
| 44 | `lemma7` | Lemma 7 | G2 | (a) **false**, (b) **false** |
| 45 | `proposition6` | Prop 6 | G2 | (a) **false**, (b) **false** |
| 46 | `proposition7` | Prop 7 | G2 | (a) true, (b) **false** |
| 47 | `proposition8` | Prop 8 | G2 | (a) **false**, (b) **false** |
| 48 | `example1` | Ex 1 | G2 | true |
| 49 | `example2` | Ex 2 | G1 | true |

"true" in this table means *likely true*, and "**false**" means *likely false*.

**Reclassifications against the task list:**
- `observation4` (any contract t) and `example1` (OPT, MON and sparsity only) never mention linear contracts, so they are G2.
- `observation3` is G3: it coincides with main.tex Prop joint (c).
- `lemma3` is G1, ported to affine-curved contracts.

---

## 3. Rows

### (G1) Linear-contract claims, ported

#### #6 `observation1` (DRT Obs 1)
- **Original.** Under the linear contract α, the agent gets `αR_a − c_a` and the principal `(1−α)R_a`.
- **Port.** `∀ lam α a, M.agentUtility (cw α λ) a = α·Φ a λ − c a ∧ M.profit (cw α λ) a = R a − α·Φ a λ`.
- **Roles.** Agent payment `[slope]`. Principal: `(1−α)R = R − α·R`, where the first R is `[rev]` and the second `[slope]`.
- **Verdict.** Likely true (unfolding; `payment` is linear in the contract).
- **Overlap.** main.tex §1 Definition (U_A, U_P). It is a definition there, not a claim. Keep the port.

#### #7 `linearShare_le_one_wlog` (DRT §3, "α ≤ 1 is w.l.o.g.")
- **Original.** `IsSetting M →` ALG equals the sup over α ∈ [0,1], and is attained in [0,1].
- **Port (a), fixed λ.** `IsSetting M → ∀ lam, CURλ = sSup {payoff M (cw α λ) ∣ α ∈ Icc 0 1} ∧ ∃ α ∈ Icc 0 1, payoff M (cw α λ) = CURλ`.
- **Port (b), sup.** `IsSetting M → CUR = sSup {payoff M (cw α λ) ∣ α ∈ Icc 0 1, lam : ℝ} ∧ ∃ α ∈ Icc 0 1, ∃ lam, payoff M (cw α λ) = CUR`.
- **Roles.** DRT's reason "`(1−α)R_a < 0` for α > 1" becomes `R_a − αΦ_a(λ) < 0 ⟺ α > R_a/Φ_a(λ)` (`[rev]` / `[slope]`). The threshold is ≥ 1 when λ ≤ 0.
- **Verdict.**
  - (a) Likely false. Witness **CC** at λ = −3 ln 2: `CURλ = 254/191`, attained only at α = 24576 ln 2/12033 ≈ 1.416, while α ≤ 1 gives 1. (a) holds for every λ ≥ 0.
  - (b) Likely false. On **CC**, `CUR = 4/3` (λ → −∞, α → ∞), while the capped supremum is ≈ 1.3188, attained at α = 1, λ ≈ −1.374.
- **Overlap.** main.tex Prop breaks (b) (positive for λ ≥ 0, failure for λ < 0) and Example concave (α > 1). Keep both; ¬(a) follows from Example concave.

#### #8 `observation2` (DRT Obs 2)
- **Original.** `IsSetting M`, `0 ≤ α`: a linear contract implements at most one action.
- **Port.** `IsSetting M → ∀ lam, 0 ≤ α → Implements M (cw α λ) a → Implements M (cw α λ) b → a = b`.
- **Roles.** None beyond the contract.
- **Verdict.** Likely false. Witness **W′** at λ = ln 2 and α = 2 ln 2/13 ≤ 1: actions 0 and 1 have agent utility 2/13 each and principal profit 11/13 each, so both are implemented.
  - Mechanism: DRT's proof uses `(1−α)R_a = (1−α)R_b ⇒ R_a = R_b`. Here equal profits plus equal agent utilities only give `W_a = W_b`.
- **Overlap.** None (new finding).

#### #10 `observation3_example` (DRT App. D.1)
- **Original.** `IsObservation3Example M → linImpl M = {0,2} ∧ Implements M (linearWage M (indiffShare M 1 2)) 0`.
- **Port.** `IsObservation3Example M → ∀ lam, curvedImpl M lam = {0,2} ∧ Implements M (cw (is λ 1 2) λ) 0`.
- **Roles.** `indiffShare` `[slope]`.
- **Verdict.** Likely false; witness **O3** at λ = −ln 2. Both conjuncts fail:
  - `curvedImpl = {0}`: action 2 needs α ≥ 128 ln 2/31 ≈ 2.86 > 1.
  - At `is λ 1 2 = 64 ln 2/7` the agent's utilities are (32/7, 7, 7), and action 2 is implemented.

  Numerically both conjuncts hold exactly for λ > λ̄ = ln u* ≈ −0.1644, where u* is the root in (0,1) of u⁴+u³+u²−u−1. This is the Thm det threshold below which the middle action enters Λ.
- **Overlap.** main.tex Thm det (Λ_mid = (−∞, λ̄]) and Remark "curved vs general implementability". Keep.

#### #11 `exists_linImplEnum` (DRT §3)
- **Port.** `IsSetting M → ∀ lam, ∃ e, IsCurvedImplEnum M lam e`.
- **Roles.** Sort key `[slope]` (Φ).
- **Verdict.** Likely true. Two implementable actions with equal Φ have equal cost, so they are equal by the cost injectivity from A1. On `curvedImpl`, Φ-order = c-order = R-order, so an R-sorted reading gives the same enumerations.
- **Overlap.** main.tex Prop carry (b) ("in order of increasing slope"). Keep.

#### #12 `lemma1` (DRT Lemma 1)
- **Original.** `IsSetting`, `0 ≤ α < α' ≤ 1`, `OnUpperEnvelope R c α a`. Conclusion: some `a'` is on the envelope at α', and every such `a'` satisfies `a' = a ∨ (R a < R a' ∧ c a < c a' ∧ W a ≤ W a')`.
- **Port (a).** `IsSetting M → ∀ lam, 0 ≤ α → α < α' → α' ≤ 1 → Env λ α a → (∃ a', Env λ α' a') ∧ ∀ a', Env λ α' a' → a' = a ∨ (Φ a λ < Φ a' λ ∧ c a < c a' ∧ W a ≤ W a')`.
- **Port (b).** As (a), with last conjunct `Φ a λ − c a ≤ Φ a' λ − c a'`.
- **Roles.** Lines and tie-break `[slope]`. First conjunct `[slope]` (the R-version also holds under A1). Welfare: `[rev]` in (a); the G_λ welfare in (b).
- **Verdict.**
  - (a) Likely false. Witness **W** (λ = ln 2): at α = 0 the envelope action is 0, at α' = 1/2 it is 1, and `W = 1 > 1/2`.
  - (b) Likely true. Envelope convexity gives `Φ a ≤ Φ a'`, and equality forces `a = a'` by cost injectivity. Then `c a' − c a ≤ α'(Φ a' − Φ a) ≤ Φ a' − Φ a`, using α' ≤ 1. (b) fails without the cap.
- **Overlap.** Prop carry (c) (Φ and c of the chosen action are nondecreasing in α; it matches the first two conjuncts). Prop breaks (c) (non-monotone R and welfare, under A2+A3 only). The plan's contrast claim (R nondecreasing in α under A1–A3) is the R-version of the first conjunct. Keep all.

#### #13 `lemma2` (DRT Lemma 2)
- **Port.** `IsSetting M → ∀ lam, α ∈ Icc 0 1 → (Implements M (cw α λ) a ↔ Env λ α a)`.
- **Roles.** Envelope `[slope]`; the tie clause "highest Φ" equals "highest R" among tied actions (A1).
- **Verdict.** Likely false. Witness **W** at α* = 3 ln 2/13: actions 0 and 1 tie for the agent (utility 3/13), and the principal prefers 0 (10/13 > 7/26), so 0 is implemented. But `Env` selects 1 (higher Φ).
  - Mechanism: §1.4 item 3. The equivalence holds at every α except the finitely many breakpoints.
- **Overlap.** Prop carry (a): the agent-side statement (λ-implementable ⟺ touches the envelope; no tie-break). It is likely true. Keep both.

#### #14 `corollary1` (DRT Cor 1)
- **Port.** `IsSetting M → ∀ lam, Enum λ e → i < N λ → α ∈ Icc 0 1 → (i+1 < N λ → (Implements M (cw α λ) (e i) ↔ ms λ (e i) ≤ α ∧ α < ms λ (e (i+1)))) ∧ (i+1 = N λ → (Implements M (cw α λ) (e i) ↔ ms λ (e i) ≤ α))`.
- **Verdict.** Likely false. Witness **W**, i = 0, α = α*: action 0 is implemented at α*, but `α* < ms λ 1 = α*` is false. When welfare drops at a breakpoint, the half-open intervals flip to (α_i, α_{i+1}].
- **Overlap.** Prop carry (b) (closed intervals, agent side; likely true). Keep both.

#### #15 `corollary2` (DRT Cor 2)
- **Port (a).** `IsSetting M → ∀ lam, Enum λ e → i+1 < N λ → W (e i) ≤ W (e (i+1))`.
- **Port (b).** As (a), with `Φ (e i) λ − c (e i) ≤ Φ (e (i+1)) λ − c (e (i+1))`.
- **Roles.** Welfare `[rev]` in (a), G_λ welfare in (b).
- **Verdict.** (a) Likely false: witness **W**, with `e = (0, 1)` and welfare 1 then 1/2. (b) Likely true, from Lemma 1(b). Without the α cap, (b) is false even at λ = 0.
- **Overlap.** Prop breaks (c); the contrast claim (R, not W, is monotone under A1). Keep.

#### #16 `corollary3` (DRT Cor 3)
- **Port.** `IsSetting M → ∀ lam, Enum λ e → i < N λ → ms λ (e i) = cs λ e i`.
- **Roles.** `[slope]` throughout.
- **Verdict.** Likely true. `e 0` is the unique zero-cost action, so both sides are 0 (`0/0 = 0` covers Φ = 0). For i ≥ 1, the infimum of the implementation set is the crossing with the previous envelope action, whichever way the principal breaks the tie there. It was checked on 4000 random instances.
- **Overlap.** Prop carry (b), the breakpoint formula. The index sets differ: carry (b) uses agent-side implementability, no cap and no tie-break. Keep both.

#### #17 `corollary4` (DRT Cor 4)
- **Original.** Two settings, both `IsSetting`, with a bijection `b` preserving R and c, and `α ∈ Icc 0 1`. Then implementation and payoff agree.
- **Port (a), both roles.** `∀ lam`, the original hypotheses plus `hΦ : ∀ a, expTransfer M' lam (b a) = Φ a λ`. Conclusion: `(∀ a, Implements M (cw α λ) a ↔ Implements M' (curvedWage M' α lam) (b a)) ∧ payoff M (cw α λ) = payoff M' (curvedWage M' α lam)`.
- **Port (b), literal.** The same without `hΦ`.
- **Roles.** The hypothesis "same R" carries both roles. (a) preserves R `[rev]` and Φ `[slope]`; (b) preserves only R.
- **Verdict.** (a) Likely true (Stage B `implements_congr`/`payoff_congr`). (b) Likely false; witness **C4** at λ = ln 2 and α = ln 2/5. DRT itself says: "This property is special to linear contracts."
- **Overlap.** main.tex Remark "information requirements" (excluded as informal) and Prop noise. Keep.

#### #19 `observation5` (DRT Obs 5)
- **Port.** `IsSetting M → 0 ≤ α₀ → 0 ≤ α₁ → ∀ lam, payoff M (acw α₀ α₁ λ) ≤ payoff M (cw α₁ λ)`.
- **Verdict.** Likely true. Adding the constant α₀ shifts every agent utility and every principal profit by the same amount, so implementation is unchanged and the payoff drops by α₀.
- **Overlap.** None. Keep.

#### #20 `lemma3` (DRT Lemma 3)
- **Port (B).** `∀ lam T, S.IsAmbiguousAt lam T → Model.LimitedLiability t → ∃ F, S.CompatibleAt lam T F ∧ ∃ α₀ α₁, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineCurvedContract α₀ α₁ lam)`.
- **Port (A).** `∀ lam, S.IsAmbiguous → LL t → ∃ F, S.Compatible F ∧ ∃ α₀ α₁ ≥ 0, payoff_F t ≤ payoff_F (S.affineCurvedContract α₀ α₁ lam)`.
- **Hypothesis ported.** `IsAmbiguous` becomes `IsAmbiguousAt` in (B) (§1.3).
- **Verdict.**
  - (B) Likely false. Take witness **S** as an ambiguous setting with T = Φ(ln 2); m = 3, so the compatible F is unique. With t = `linearWage 1/7`, t earns 48/7, while every affine-curved contract earns ≤ `CURλ` = 1.
  - (A) Likely true. Take F′: every law on {x = 0, x_max}. Then `Φ_a = R_a·φ(x_m)/x_m`, and t pays `t₁ + (t_m − t₁)R_a/x_m`, which is exactly the payment of `acw t₁ ((t_m−t₁)/φ_λ(x_m))`. If `t_m < t₁`, use DRT's Claim 1 with `acw 0 0`.
- **Overlap.** main.tex Open question 4 (excluded). Keep.

#### #21 `corollary5` (DRT Cor 5)
- **Port (B).** `∀ lam T, S.IsAmbiguousAt lam T → 0 ≤ α₀ → 0 ≤ α₁ → ∃ α ≥ 0, S.worstCaseAt lam T (S.affineCurvedContract α₀ α₁ lam) ≤ S.worstCaseAt lam T (S.curvedContract α lam)`.
- **Port (A).** The same, with `IsAmbiguous` and `worstCase`.
- **Verdict.** Both likely true: take α = α₁ and apply Obs 5 for each F.
- **Overlap.** None.

#### #22 `optimalLinear_exists` (DRT §4)
- **Port (B).** `∀ lam T, S.IsAmbiguousAt lam T → ∃ α, S.IsOptimalCurvedAt lam T α`.
- **Port (A).** `∀ lam, S.IsAmbiguous → ∃ α, S.IsOptimalCurved lam α`.
- **Verdict.**
  - (B) Likely true. Over the compatible F, the payoff depends only on (R, T, c) (`payoff_congr`), and `CURλ` is attained.
  - (A) Likely false. Witness **RA** at λ = 1: the optimal α ranges over ≈ [0.127, 0.204] as F varies. DRT's well-definedness argument (via Cor 4) is exactly what fails.
- **Overlap.** None.

#### #23 `theorem1` (DRT Thm 1)
- **Port (B).** `∀ lam T, S.IsAmbiguousAt lam T → S.IsOptimalCurvedAt lam T α → ∀ t, LL t → S.worstCaseAt lam T t ≤ S.worstCaseAt lam T (S.curvedContract α lam)`.
- **Port (A).** `∀ lam, S.IsAmbiguous → ∃ α ≥ 0, ∀ t, LL t → S.worstCase t ≤ S.worstCase (S.curvedContract α lam)`.
  - **Note:** (A) uses the ∃-form. `IsOptimalCurved` can be unsatisfiable (see #22), so the implication form would be vacuously true there.
- **Verdict.**
  - (B) Likely false. Witness **S**: `worstCaseAt (linear 1/7) = 48/7 > 1 ≥ worstCaseAt (curved α)` for every α.
  - (A) Likely false. Witness **RA**: `max_α min_F payoff ≈ 0.525 < 3/4`, the worst case of linear 1/2.
    - Mechanism, at the only candidate α (the rescaled α* under F′): the adversary moves the target action to a less spread law (λ > 0), or the tied rival to a less spread law (λ < 0), and the IC tie breaks against the principal.
- **Overlap.** Open question 4 (excluded). The (B) witness is a gaps (c)-type instance. Keep.

#### #24 `observation6` (DRT Obs 6)
- **Original.** `IsSetting`, `R a' < R a`, `W a' ≤ W a` ⟹ `W a − W a' ≤ (1 − indiffShare a' a)·R a`.
- **Port.** `IsSetting M → ∀ lam, Φ a' λ < Φ a λ → W a' ≤ W a → W a − W a' ≤ R a − is λ a' a · Φ a λ`.
- **Roles.** `hR` `[slope]` (it is what makes `is` well defined). In the RHS, `(1−α)R_a = R_a − α·R_a`, so `[rev] − α·[slope]`. `W` is `[rev]`.
- **Verdict.** Likely false. Witness **P** at λ = ln 2: the LHS is 1/10 and the RHS is 3 − 266/65 = −71/65. The port is equivalent to `is λ a' a · Φ a' λ ≤ R a'` (the principal's profit at a' is ≥ 0), which fails when a' has a larger Φ/R ratio than a.
- **Overlap.** Prop breaks (b) (`U_P ≥ 0 ⟺ α ≤ R/Φ`). Keep.

#### #25 `lemma4` (DRT Lemma 4)
- **Port.** `IsSetting M → ∀ lam, Enum λ e → k < N λ → W (e k) ≤ ∑ i ∈ range (k+1), (R (e i) − cs λ e i · Φ (e i) λ)`.
- **Roles.** As in Obs 6.
- **Verdict.** Likely false. Witness **P**, k = 1: `W(e 1) = 11/10`, while the sum is `1 + (−71/65) = −6/65`. The port is equivalent to `∑_{i<k} (R_i − α_{i+1}Φ_i) ≥ 0`.
- **Overlap.** The Thm gaps proof (`W ≤ n·LIN`) uses the linear Lemma 4. Keep.

#### #26 `lemma5` (DRT Lemma 5)
- **Port.** `IsSetting M → ∀ lam, Enum λ e → (∀ a, W a ≤ W (e (N λ − 1))) ∧ OPT M ≤ W (e (N λ − 1))`.
- **Verdict.** Likely false. Witness **S**: `curvedImpl = {0}`, so the top welfare is 1, while `W 1 = 7` and `OPT = 7`.
  - Mechanism: at α = 1 the agent maximizes Φ − c, not R − c.
  - The first conjunct with Φ − c in place of W holds (DRT on G_λ), but the OPT conjunct has no G_λ analogue, so that reading is not proposed.
- **Overlap.** Prop carry (f): as α → ∞ the chosen action is the cheapest max-Φ action. Keep.

#### #27 `theorem2` (DRT Thm 2)
- **Port (a), fixed.** `IsSetting M → ∀ lam, OPT M ≤ N λ · CURλ ∧ N λ ≤ card A`.
- **Port (b), sup.** `IsSetting M → OPT M ≤ Ncur · CUR ∧ Ncur ≤ card A`.
- **Verdict.**
  - (a) Likely false. Witness **S**: `OPT = 7`, `N λ = 1`, `CURλ = 1`.
  - (b) Likely true (trivial): `N ≤ Ncur` because `curvedImpl M 0 = linImpl M`, `ALG ≤ CUR`, and DRT Thm 2 applies.
- **Overlap.** Thm gaps main chain (`OPT ≤ W ≤ n·LIN`, `LIN ≤ CUR`). Gaps (c) implies ¬(a). Keep.

#### #28 `theorem2_welfare`
- **Port (a).** `IsSetting M → ∀ lam a, W a ≤ N λ · CURλ`.
- **Port (b).** `IsSetting M → ∀ a, W a ≤ Ncur · CUR`.
- **Verdict.** (a) Likely false, witness **S** (7 > 1). (b) Likely true (trivial).
- **Overlap.** Gaps "W ≤ n·LIN". Keep.

#### #29 `theorem3` (DRT Thm 3)
- **Port (a), sup.** `∀ n > 0, ∀ ε > 0, ∃ M : Model (Fin n) (Fin n), IsMLRPSetting M ∧ 0 < CUR M ∧ (n − ε)·CUR M ≤ OPT M ∧ MON M = OPT M`.
- **Port (b), fixed.** `∀ lam, ∀ n > 0, ∀ ε > 0, ∃ M : Model (Fin n) (Fin n), IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n − ε)·CURat M lam ≤ OPT M ∧ MON M = OPT M`.
- **Verdict.**
  - (a) Likely false at n = 2, ε = 1/2. By main.tex Cor two, `CUR = OPT` on every two-action `IsMLRPSetting`, so `0 < CUR ∧ (3/2)·CUR ≤ OPT` is impossible. This was checked on 3000 random two-action MLRP instances (with stable large λ): `CUR/OPT = 1.000`.
    - The refutation needs Cor two, or at least `OPT < (3/2)·CUR` for n = 2.
    - For each fixed n ≥ 3, the analogous question is open (main.tex Q1).
  - (b) Likely true. Scale DRT's Thm 3 instance G to G_k = (kc, F, kx). Then `CURat G_k λ = k·CURat G (kλ)` (main.tex Remark readings (iii)), and `limsup_{μ→0} CURat G μ ≤ ALG G` (main.tex Prop usc). Scaling preserves MLRP and `MON = OPT`.
- **Overlap.**
  - Thm gaps (a): Thm 3's own ladder is where `CUR ≈ n·LIN`.
  - Gaps (b) and Q1.
  - Cor two (refutes (a)).
  - Remark readings (iii) and Prop usc (route for (b)).

  Keep.

#### #30 `theorem7` (DRT Thm 7, App. F.2)
- **Port (a).** `∀ n > 0, ∀ ε > 0, ∃ M : Model (Fin n) (Fin 3), IsMLRPSetting M ∧ 0 < CUR M ∧ (n−ε)·CUR M ≤ OPT M ∧ Ncur M = n`. The conjunct `N M = n` (linear) is ported to `Ncur`.
- **Port (b).** `∀ lam n ε, … 0 < CURat M lam ∧ (n−ε)·CURat M lam ≤ OPT M ∧ Ncurved M lam = n`.
- **Verdict.**
  - (a) Likely false at n = 2 (Cor two, as in #29). Open for fixed n ≥ 3.
  - (b) Likely true. Use scaling plus usc as in #29. `Ncurved = n` survives small effective λ, because each action of DRT's instance is implemented on an open α-interval inside (0,1), so strict best responses persist.
- **Overlap.** As #29. Keep.

#### #31 `theorem4` (DRT Thm 4)
- **Port (a).** `IsSetting M → (∀ a, R a ∈ Ico 1 H) → ∀ lam, (∀ a, W a ≤ 2K·CURλ) ∧ OPT ≤ 2K·CURλ ∧ K ≤ ⌈log₂ H⌉₊`, where `K = rewardBuckets M` is unchanged `[rev]`.
- **Port (b).** The same with `CUR`.
- **Verdict.** (a) Likely false: witness **S** with H = 16 has K = 2 and `W 1 = 7 > 4·CURλ = 4`. (b) Likely true (trivial, `ALG ≤ CUR`).
- **Overlap.** Gaps (c). Keep.

#### #32 `corollary6` (DRT Cor 6)
- **Port (a).** `∀ H > 1, n = ⌈log₂ H⌉₊ → ∃ M : Model (Fin n) (Fin n), IsMLRPSetting M ∧ (∀ a, R a ∈ Ico 1 H) ∧ 0 < CUR M ∧ (n/2)·CUR M ≤ OPT M`.
- **Port (b).** `∀ lam`, the same with `CURat M lam`.
- **Verdict.**
  - (a) **Open problem.** For n ≤ 2 it is trivial (n/2 ≤ 1 and `CUR ≤ OPT`). For n ≥ 3 one needs an MLRP family with n outcomes, rewards in [1, H), and OPT ≥ (n/2)·CUR. None is known: DRT's Thm 6 MON family has 4 outcomes and its own reward range.
  - (b) **Unclear.** Scaling is unavailable because R must stay in [1, H). DRT's instance works when |λ|·x_max is small (by usc); large |λ| needs a new construction.
- **Overlap.** Q1; gaps (b). Keep.

#### #33 `theorem5` (DRT Thm 5)
- **Port (a).** `IsCostRangeSetting M C → ∀ lam, (∀ a, W a ≤ 4L·CURλ) ∧ OPT ≤ 4L·CURλ ∧ L ≤ ⌈log₂ C⌉₊`, with `L = costBuckets M` unchanged.
- **Port (b).** The same with `CUR`.
- **Verdict.** (a) Likely false: witness **S′** has L = 2, `CURλ = 1` and `W 1 = 10 > 8`. (b) Likely true (trivial).
- **Overlap.** Gaps (c). Keep.

#### #34 `corollary7` (DRT Cor 7)
- **Port (a).** `∀ C, 1 < C → 3 ≤ log₂(2C) → n = ⌊log₂(2C)⌋₊ → ∃ M : Model (Fin n) (Fin n), IsCostRangeSetting M C ∧ StrictMono M.reward ∧ EveryOutcomeReachable M ∧ MLRP M ∧ 0 < CUR M ∧ ((n−1)/2)·CUR M ≤ OPT M`.
- **Port (b).** `∀ lam`, the same with `CURat M lam`.
- **Verdict.** (a) **Open problem**: n = 3 is trivial; n ≥ 4 is open. (b) **Unclear**, as for #32.
- **Overlap.** As #32.

#### #49 `example2` (DRT Ex 2)
- **Original.** `(0, 4/3)` implements a₂ with payoff 5/3 = OPT; ALG = 1; α = 0 implements a₁ and α = 2/3 implements a₂, each with payoff 1.
- **Port.** With `α_λ := (4/3)/(φ_λ(3) − φ_λ(1))` (= `is λ 0 1`; `α_0 = 2/3`) and `U(λ) := 5/3 − (4/3)/(exp(2λ) + exp λ)`:
  `IsExample2 M → Implements M ![0,4/3] 1 ∧ payoff M ![0,4/3] = 5/3 ∧ OPT M = 5/3 ∧ CUR M = 5/3 ∧ (∀ α ≥ 0, ∀ lam, payoff M (cw α λ) < 5/3) ∧ (∀ lam, CURat M lam = max 1 (U λ)) ∧ (∀ lam, Implements M (cw 0 λ) 0 ∧ payoff M (cw 0 λ) = 1) ∧ (∀ lam, Implements M (cw α_λ λ) 1 ∧ payoff M (cw α_λ λ) = U λ)`.
- **Roles.** `ALG` becomes `CURat`/`CUR`; the linear share 2/3 becomes `α_λ`.
- **Verdict.** Likely true. With ρ = φ(1)/φ(3) = 1/(e^{2λ}+e^λ+1), `U = 3 − (4/3)/(1−ρ)`. At `α_λ` the principal breaks the tie for a₂: its profit minus a₁'s is `(R₂ − R₁) − α_λ(φ(3) − φ(1)) = 2 − 4/3 > 0`. This was checked numerically at λ ∈ {−1, 0, 1, 3, 10}. `U(0) = 1`, and `U → 5/3` as λ → ∞ without being attained.
- **Overlap.** Thm det (d) (`CUR = y_n − c_n` as a sup) and Cor two (n = 2 with MLRP; this instance is MLRP). Keep: it is a concrete instance, and it is also the shared witness **X2**.

### (G2) Claims that never mention linear contracts

#### #1 `proposition1`, #2 `proposition1_converse_fails` (DRT Prop 1)
- **Unaffected; not ported.** These are facts about two distributions (MLR ⟹ FOSD, not conversely), with no contract. Their curved consequence (FOSD in reward order ⟹ Φ_F(λ) ≥ Φ_G(λ) ∀λ) is main.tex Prop orders (a).

#### #3 `exists_implements_of_limitedLiability` (DRT §2)
- **Port.** `IsSetting M → ∀ α ≥ 0, ∀ lam, ∃ a, Implements M (cw α λ) a`.
- **Verdict.** Likely true: `cw α λ` is LL because φ_λ ≥ 0 on [0, ∞) (main.tex Prop φ(b)).
- **Overlap.** Prop φ(b). Keep: it is the fact that makes `payoff` of curved contracts non-junk.

#### #4 `optimalContract_exists` (DRT §2)
- **Original.** `∃ a t, IsMinPay 0 t a ∧ Implements M t a ∧ IsOptimalContract M t`.
- **Port (a), fixed λ.** `IsSetting M → ∀ lam, ∃ a α, 0 ≤ α ∧ Implements M (cw α λ) a ∧ α·Φ a λ = P a λ ∧ payoff M (cw α λ) = CURλ`.
- **Port (b), sup.** `IsSetting M → ∃ a α lam, 0 ≤ α ∧ Implements M (cw α λ) a ∧ M.payment (cw α λ) a = sInf {M.payment (cw β μ) a ∣ β ≥ 0, μ, M.BestResponse (cw β μ) a} ∧ payoff M (cw α λ) = CUR M`.
- **Verdict.**
  - (a) Likely true. The payoff is usc in α (ties go to the principal) and ≤ 0 for large α. The optimum sits at a breakpoint, where the payment equals P.
  - (b) Likely false. Witness **X2**: `CUR = 5/3` is not attained.
- **Overlap.** Prop carry (e) (optimal α at a breakpoint), Prop usc (the sup may fail to be attained), Cor two. Keep.

#### #5 `optimalContract_exists_sparse` (DRT §2, App. A.3)
- **Unaffected; not ported.** A curved contract with α > 0 pays at every outcome with positive reward, so "≤ n − 1 positive payments" has no curved meaning.

#### #18 `observation4` (DRT Obs 4)
- **Unaffected; not ported.** It is an identity for an arbitrary contract t under a two-point law. (Reading B of §4 would need a three-point analogue with span{1, x, φ_λ}; that belongs to main.tex Q4, which is excluded.)

#### #37 `proposition3` (DRT Prop 3)
- **Original.** `MonotonelyImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a` (no hypotheses).
- **Port.** `Monotone M.reward → ∀ a, (curvatureSet M a ≠ ∅ ↔ ¬ HasCheaperDominatingRivalMixture M a)`.
  - **Hypothesis added:** `Monotone M.reward`. It ties the FOSD order on O to rewards, which curved monotonicity refers to; DRT's §2 convention already assumes it. This is an encoding necessity: without it the port fails for the trivial reason that the order on O is unrelated to rewards. Flagged.
- **Verdict.** Likely false. The ⟹ direction holds (curved ⊂ monotone). The ⟸ direction fails on witness **P3** (an `IsSetting` instance with sorted rewards): a monotone contract implements action 1, but Λ₁ = ∅.
  - Mechanism: curved increments over equally spaced rewards are geometric, while P3 requires an S-shaped (flat, jump, flat) increment pattern.
  - Random search (n ≤ 4, m = 4) finds such cases often.
- **Overlap.** main.tex Cor never-implementable, first sentence (= the ⟹ half; likely true). Keep both: Cor never is main.tex's claim; the port is the iff.

#### #38 `lemma6`, #39–42 `example3`–`example6`
- **Unaffected; not ported.**
  - Lemma 6 is about sparse min-pay LP solutions (as #5).
  - Examples 3–6 are MLRP facts about distribution families, with no contract.

#### #43 `proposition5` (DRT Prop 5, n = 2)
- **Port (a), λ → ∞ reading.** `M : Model (Fin 2) O → IsSetting M → c 0 = 0 → (∃ t, IsOptimalContract M t ∧ Implements M t 1) → CUR M = OPT M`.
- **Port (b), attained.** Same hypotheses `→ ∃ α ≥ 0, ∃ lam, IsOptimalContract M (cw α λ) ∧ Implements M (cw α λ) 1`.
- **Verdict.**
  - (a) Likely false. Witness **E5** (the PAPER_ERRATA §5 instance; not MLRP): `OPT = 5/4`, `CUR ≤ MON = 1`. Curved contracts can only approach the top-*reward* outcome, not the max-likelihood-ratio outcome.
  - (b) Likely false: witness **X2**.
- **Overlap.** main.tex Cor two is the MLRP variant of (a). Keep both.

#### #44 `lemma7` (DRT Lemma 7)
- **Original.** `IsOrderedSetting M → MLRP M → (∀ b, c b ≤ c a) → M.WeaklyImplementable a → ∃ t, M.IsMinPay 0 t a ∧ PaysOnlyTop t`.
- **Port (a), infimum.** Same hypotheses `→ ∃ t, M.IsMinPay 0 t a ∧ sInf {M.payment (cw α λ) a ∣ α ≥ 0, lam, M.BestResponse (cw α λ) a ∧ M.Participates 0 (cw α λ) a} = M.payment t a`.
- **Port (b), attained.** Same hypotheses `→ ∃ α ≥ 0, ∃ lam, M.IsMinPay 0 (cw α λ) a`.
- **Verdict.**
  - (a) Likely false. Witness **T** has *tied top rewards*, which `IsOrderedSetting` allows (`Monotone`, not `StrictMono`). Curved contracts cannot separate outcomes with equal rewards, so the curved infimum is 3/20, while the min payment is 1/10. (a) is likely true under `StrictMono M.reward`: as λ → ∞ the curved contracts converge to the top-only contract.
  - (b) Likely false: on **X2** the min payment 4/3 is never attained, since curved contracts pay φ(1) > 0 at x = 1.
  - Junk check for (a): the set is nonempty under these hypotheses (a ∈ Λ for large λ, or via the β·1[x ≥ x_top] contract in **T**).
- **Overlap.** main.tex Cor candidates, last sentence (`lim P_n = cost of the best top-only contract`; TP₃ hypotheses); Prop limits (b); Cor two. Keep.

#### #45 `proposition6` (DRT Prop 6)
- **Port (a).** `IsOrderedSetting M → MLRP M → (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M`.
- **Port (b).** Same hypotheses `→ ∃ α ≥ 0, ∃ lam, IsOptimalContract M (cw α λ)`.
- **Verdict.** (a) Likely false: witness **T** (CDFP is automatic for n = 2), with `CUR = 3/5 < 13/20 = OPT`. (a) is likely true under StrictMono. (b) Likely false: witness **X2**.
- **Overlap.** Cor candidates, Cor two, Prop limits (b). Keep.

#### #46 `proposition7` (DRT Prop 7, m = 2)
- **Port (a).** `IsOrderedSetting M → Fintype.card O = 2 → CUR M = OPT M`.
- **Port (b).** Same hypotheses `→ ∃ α ≥ 0, ∃ lam, IsOptimalContract M (cw α λ)`.
- **Verdict.**
  - (a) Likely true. A1 forces x₁ < x₂ (else n = 1).
    - If x₁ = 0, curved = linear = {t₁ = 0}, which contains the optimal top-only contract.
    - If x₁ > 0, the top-only contracts form a linear family on 1[top] that satisfies A1, so the optimal one is approached by curved contracts with strict IC as λ → ∞.
  - (b) Likely false: witness **X2** (m = 2).
- **Overlap.** Prop m ≤ 3 (a)/(b), Prop limits (b). Keep.

#### #47 `proposition8` (DRT Prop 8)
- **Port (a).** `IsOrderedSetting M → MLRP M → (∀ a a', c a < c a' → W a < W a') → CUR M = OPT M`.
- **Port (b).** Same hypotheses `→ ∃ α ≥ 0, ∃ lam, IsOptimalContract M (cw α λ)`.
- **Verdict.** (a) Likely false: witness **T** (welfare 1/2 < 7/10). It is likely true under StrictMono. (b) Likely false: witness **X2** (welfare 1 < 5/3).
- **Overlap.** Cor candidates, Cor two. Keep.

#### #48 `example1` (DRT Ex 1)
- **Port.** `IsExample1 M → CUR M = 231/80 ∧ (∀ α ≥ 0, ∀ lam, payoff M (cw α λ) < 231/80) ∧ (∀ α ≥ 0, ∀ lam, M.BestResponse (cw α λ) 2 → 112/55 < M.payment (cw α λ) 2)`.
- **Verdict.** Likely true. Numerically `MON = 231/80 = W_{a₄}`: full extraction by 8.8·1[x = 5.2], which only a₄ reaches. Then:
  - `CUR ≤ MON`, and `CUR → 231/80` as λ → ∞ (≈ 2.8874999 at λ ≈ 61).
  - The value is never attained: x₁ = 1 > 0 forces strictly positive payments on a₁'s outcomes.
  - a₃ is worth at most 4.9875 − 23/9.
  - The third conjunct follows from Stage B `example1`, since curved contracts are monotone.
  - For context, `OPT − CUR = 7/110` and `ALG = 161/80 = R_{a₁}`.
- **Overlap.** Prop limits (b). Keep.

### (G3) Ports that coincide with a main.tex claim

#### #9 `observation3` (DRT Obs 3)
- **Port.** `∀ lam, Φ a λ < Φ a' λ → c a < c a' → is λ a a' · Φ a λ − c a = is λ a a' · Φ a' λ − c a'`.
- **Roles.** `hR` and `indiffShare` are `[slope]`. With R kept in `hR`, the statement fails on junk: Φ a = Φ a' gives `is = 0`.
- **Verdict.** Likely true (`field_simp`).
- **Overlap.** main.tex Prop joint (c), first sentence (the indifference curve `α_{ik}(λ)`). **Recommendation: keep both.** They are one-liners with different hypotheses: joint (c) needs only Φ_i ≠ Φ_k.

#### #35 `theorem6` (DRT Thm 6)
- **Port.** `∀ n > 0, ∀ ε > 0, ∃ M : Model (Fin n) (Fin 4), IsMLRPSetting M ∧ 0 < CUR M ∧ (n − 1 − ε)·CUR M ≤ OPT M`.
- **Verdict.** Likely true. Use Stage B's Theorem 6 instance:
  - `CUR ≤ MON`: curved contracts are LL and monotone because rewards are `StrictMono`.
  - `CUR ≥ payoff (cw 0 λ) = R_{zero-cost} > 0`: it equals 1 for n ≥ 3 and 3/2 for n ≤ 2.
- **Overlap.** main.tex Thm gaps (b), lower half ("at least the monotone ratio, ≈ n − 1"). **Recommendation: keep both, and prove gaps (b) from the port.** The port is stronger (MLRP, 4 outcomes).

#### #36 `proposition2` (DRT Prop 2)
- **Port.** `∀ lam a, lam ∈ curvatureSet M a ↔ ¬ ∃ μ : StdSimplex ℝ {j // j ≠ a}, Φ a λ ≤ ∑ μ_j Φ_j(λ) ∧ ∑ μ_j c_j < c a`. In the mixture, "same distribution" becomes "Φ_λ-dominating".
- **Verdict.** Likely true (Farkas on `{α ≥ 0 : α(Φ_a − Φ_k) ≥ c_a − c_k ∀k}`; unconditional).
- **Overlap.** main.tex Prop carry (d) (identical); Cor never, second sentence (a consequence). **Recommendation: merge.** State it once, hypothesis-free like Prop 2. It then implies carry (d) under `IsSetting`. Cite both.

---

## 4. Witness instances (exact data)

The choice λ = ln 2 makes `e^{λx} = 2^x`, so `Φ_a(ln 2) = ψ̄_a / ln 2` with `ψ̄_a = E_a[2^x − 1]`. Every payment `α·Φ` at an indifference share is then rational. Actions are 0-indexed. All instances satisfy `IsSetting` unless stated otherwise.

| Id | Outcomes x | Actions: law (cost), giving R, W | λ | Facts |
|---|---|---|---|---|
| **W** | (0,1,3,4) | 0: δ₁ (0); 1: ½δ₀+½δ₄ (3/2); 2: δ₃ (9/5). R = (1,2,3), W = (1, 1/2, 6/5) | ln 2 | ψ̄ = (1, 15/2, 7). Action 2 is never a best response. `curvedImpl = {0,1}`. α* = 3 ln 2/13: agent utility 3/13 each; principal profit 10/13 versus 7/26, so action 0 is implemented. At α = 1/2 action 1 is on the envelope. |
| **W′** | as W | costs (0, 1, 3/2); W = (1, 1, 3/2) | ln 2 | At α = 2 ln 2/13, actions 0 and 1 are both implemented (agent 2/13, principal 11/13). |
| **P** | (0,3,4) | 0: ¾δ₀+¼δ₄ (0); 1: δ₃ (19/10). R = (1,3), W = (1, 11/10) | ln 2 | ψ̄ = (15/4, 7); α = 38 ln 2/65 ≈ 0.405; `R₁ − αΦ₁ = −71/65`. |
| **S** | (0,8,16) | 0: (15/16)δ₀+(1/16)δ₁₆ (0); 1: δ₈ (1). R = (1,8), W = (1,7) | ln 2 | ψ̄ = (65535/16, 255), so Φ₀ > Φ₁. `curvedImpl = {0}`, `CURλ = 1`, `OPT = 7` (pay 1 at x = 8), `ALG = 48/7` (α = 1/7). With H = 16: K = 2. As an ambiguous setting (A4 holds), T = Φ(ln 2) and m = 3, so the compatible F is unique. |
| **S′** | (0,12,16) | 0: (7/8)δ₀+(1/8)δ₁₆ (1); 1: δ₁₂ (2). R = (2,12), W = (1,10). No A3 (`IsCostRangeSetting` with C = 4, L = 2). | ln 2 | Φ₀ > Φ₁. `CURλ = 1` (α = 1/Φ₀). `OPT = 10`. |
| **CC** | (0,2,4) | main.tex Example concave: G = ¾δ₀+¼δ₄ (0), A = δ₂ (1/2) | −3 ln 2 | `CURλ = 254/191` at α = 24576 ln 2/12033 ≈ 1.416; capped value 1. Over all λ: `CUR = 4/3`, capped sup ≈ 1.3188. |
| **O3** | (1,3,6) | DRT `IsObservation3Example` | −ln 2 | Φ ∝ (1/2, 7/8, 63/64). `curvedImpl = {0}`; `is λ 1 2 = 64 ln 2/7` implements action 2. |
| **C4** | M: (0,2,4); M′: same | M: δ₀ (0), δ₂ (1); M′: δ₀ (0), ½δ₀+½δ₄ (1). Same R = (0,2), same c | ln 2, α = ln 2/5 | M implements action 0, M′ implements action 1. |
| **T** | (0,1,1) | 0: (½,¼,¼) (0); 1: (¼,¼,½) (1/20). R = (1/2,3/4), W = (1/2,7/10). MLRP; `IsOrderedSetting` (tied top). | any | Every curved contract is β·1[x ≥ 1]. `CUR = ALG = 3/5`; `OPT = MON = 13/20` via (0,0,1/5). Min pay 1/10; curved infimum 3/20. |
| **E5** | (0,1,2) | PAPER_ERRATA §5: (½,0,½) (0); (0,½,½) (1/4). Not MLRP. | any | `OPT = 5/4`; `MON = 1 ≥ CUR`. |
| **X2** | (1,3) | DRT `IsExample2` (MLRP, `IsOrderedSetting`, n = m = 2) | all | `CUR = OPT = 5/3`, not attained. Every curved contract implementing a₂ pays more than 4/3. |
| **P3** | (0,1,2,3) | 0: δ₁ (0); 1: (3/10)δ₀+(7/10)δ₂ (1/2); 2: (3/10,1/10,3/10,3/10) (11/20). R = (1, 7/5, 8/5), W = (1, 9/10, 21/20) | all | t = (0,0,5/7,5/7) implements action 1 (monotone). Curved: with r = e^λ, IC vs action 0 needs r > 3/7 and αφ(1) ≥ ½/(0.7r − 0.3); IC vs action 2 needs αφ(1) ≤ (1/20)/(0.3r² − 0.1r). Together they need 0.15r² − 0.085r + 0.015 ≤ 0, whose discriminant is negative, so Λ₁ = ∅. |
| **RA** | (0,1,2) | z: mean ½ (0); i*: mean 3/2 (1/2). Ambiguous, A4 holds. | 1 | `LIN = 3/4` at the unique α* = 1/2. Over the compatible laws (mass at 2 varied), the curved optimal α ranges over [0.127, 0.204], and `max_α min_F payoff ≈ 0.525`. |
| **CT** | — | main.tex Cor two (a theorem, not an instance) | — | On every two-action `IsMLRPSetting`, `CUR = OPT`. |

---

## 5. Summary

### 5.1 Counts

| Group | Rows | Not ported | Ports | Likely true | Likely false | Open | Unclear |
|---|---|---|---|---|---|---|---|
| G1 (linear, ported) | 28 | 0 | 44 | 18 | 22 | 2 | 2 |
| G2 (no linear content) | 18 | 9 | 15 | 4 | 11 | 0 | 0 |
| G3 (coincide with main.tex) | 3 | 0 | 3 | 3 | 0 | 0 | 0 |
| **Total** | **49** | **9** | **62** | **25** | **33** | **2** | **2** |

### 5.2 Expected false (33), grouped by mechanism

1. **The principal breaks ties by welfare, not by slope** (§1.4 item 3):
   - Obs 2 (**W′**);
   - Lemma 2 (**W**, α*);
   - Cor 1 (**W**, α*, i = 0).
2. **At α = 1 the agent maximizes Φ − c, not R − c:**
   - Lemma 1(a) and Cor 2(a) (**W**);
   - Lemma 5, Thm 2(a), Thm 2w(a) and Thm 4(a) (**S**);
   - Thm 5(a) (**S′**).

   All are instances of main.tex gaps (c): a fixed λ ≠ 0 can make the welfare-relevant action unimplementable.
3. **`R − αΦ` can be negative at α ≤ 1 (λ > 0), and the optimal α can exceed 1 (λ < 0):**
   - `linearShare_le_one_wlog` (a) and (b) (**CC**);
   - Obs 6 and Lemma 4 (**P**).
4. **Φ_λ is not determined by R:**
   - Cor 4(b) (**C4**);
   - Lemma 3(B) and Thm 1(B) (**S** as ambiguous);
   - `optimalLinear_exists`(A) and Thm 1(A) (**RA**; numerical only, no exact certificate yet).
5. **Curvature thresholds:** Obs 3 example (**O3**, λ = −ln 2).
6. **The curved family is not closed (the optimum lies at λ = ±∞), so "attained" readings fail:** `optimalContract_exists`(b), Prop 5(b), Lemma 7(b), Prop 6(b), Prop 7(b) and Prop 8(b) (all **X2**).
7. **Curved contracts see only reward values (tied top rewards under `IsOrderedSetting`):** Lemma 7(a), Prop 6(a) and Prop 8(a) (**T**). Each is likely true under `StrictMono M.reward`, which would be a separate repaired claim only if the user wants one.
8. **Curved contracts are monotone, so they approach the top-*reward* outcome and not the max-likelihood-ratio outcome:** Prop 5(a) (**E5**).
9. **Two-dimensionality (geometric increments):** Prop 3, the iff (**P3**).
10. **n = 2 with MLRP gives CUR = OPT, which kills the lower bounds:** Thm 3(a) and Thm 7(a) (**CT**). This refutation depends on proving main.tex Cor two first, or at least `OPT < (3/2)·CUR` for n = 2.

### 5.3 Open problems (2) and unclear (2)

- **Open:**
  - Cor 6(a): does CUR lose (n/2) on n-outcome MLRP settings with rewards in [1, H)?
  - Cor 7(a): the same with costs.

  Both are instances of main.tex Q1. Related but stated as false: Thm 3(a) and Thm 7(a) are refuted at n = 2, but for each fixed n ≥ 3 the analogous question is open.
- **Unclear:** Cor 6(b) and Cor 7(b) (fixed λ). Scaling is unavailable because the reward and cost ranges are fixed.

### 5.4 Not ported (9 rows)

`proposition1`, `proposition1_converse_fails`, `example3`–`example6` (no contract involved); `optimalContract_exists_sparse`, `lemma6` (sparsity has no curved meaning); `observation4` (an identity for arbitrary contracts).

### 5.5 Decisions for the orchestrator (places where the port was a judgment call)

1. **α cap.** `curvedImpl`, `minShareCurved` and N_λ keep DRT's α ∈ [0,1] (exact at λ = 0; §1.4 item 2). main.tex uses α ≥ 0.
   - Verdicts that change under α ≥ 0: Lemma 1(b) and Cor 2(b) become false.
   - Verdicts that stay the same: all the "false" ones and Cor 3.
2. **Welfare in Lemma 1 / Cor 2.** Reading (a) keeps `W = R − c` `[rev]` and is false. Reading (b) uses `Φ − c` (G_λ welfare) and is true. Reading (b) is offered as a second port, though it arguably lands in the R-role trap.
3. **Envelope tie-break.** `Env λ` reuses `OnUpperEnvelope` with slopes Φ (tie to highest Φ, which equals highest R under A1). A predicate with the principal's actual tie-break (highest welfare) would make Lemma 2 tautological, so it is not proposed.
4. **Ambiguity model (§4).**
   - (B) The principal knows `(R, Φ_λ)`; this is primary and role-respecting.
   - (A) The principal knows only `R`; this is literal.
   - `IsAmbiguous` is kept verbatim (3 ≤ |O|), although in (B) m = 3 pins F down.
   - Thm 1(A) is stated in ∃-form to avoid vacuity.
5. **"Pays only top" (Props 5–8, Lemma 7).** These are ported as (a) a sup or infimum (the λ → ∞ limit) plus (b) attainment. Every (b) is refuted by DRT's own Example 2; the orchestrator may drop the (b)s as redundant with main.tex Cor two and Prop usc. The (a)s for Lemma 7 and Props 6 and 8 fail only through tied top rewards. `IsOrderedSetting` allows ties, so the verdict is "false"; a `StrictMono` repair is a user decision.
6. **Prop 3** gets the added hypothesis `Monotone M.reward` (an encoding necessity).
7. **`N M = n` in Thm 7(a)** is ported to `NcurvedAny M = n`. **Thm 2(b)** likewise uses `NcurvedAny`, a new definition used only by sup ports.
8. **Obs 3 example** is ported with `∀ lam`. Its true region (λ > λ̄ ≈ −0.1644) could become a separate claim if wanted.
9. **Lemma 7(a)** expresses the minimum payment as an `sInf` over curved contracts (`BestResponse ∧ Participates 0`), not via `minCurvedPayment`. This avoids main.tex's junk-prone P_a(λ) outside Λ_a.
10. **Regrouping.** `example1` and `observation4` are G2; `observation3` is G3 (keep both); `proposition2` is G3 (merge with carry (d), hypothesis-free); `theorem6` is G3 (keep both; derive gaps (b)).
11. **Fixed λ versus sup.**
    - The sup versions of the *upper* bounds (Thm 2/2w/4/5(b)) are trivial corollaries of DRT and `ALG ≤ CUR`. They are kept to document survival.
    - The fixed-λ versions of the *lower* bounds (Thm 3/7(b)) depend on two main.tex claims: Remark readings (iii) (scaling) and Prop usc. Their verdicts are therefore downstream of those claims.
