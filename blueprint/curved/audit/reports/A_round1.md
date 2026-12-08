# Auditor A (definitions), round 1

Scope: every definition in `CurvedContracts/Showcase.lean`, lines 333–770 (version of 2026-12-08 12:38).
Sources: `main.tex` §§1–8, `proposal.tex`, `blueprint/curved/PORTING.md` §1, `LinearContractTheory/Definition.lean`, and atlas-lean's `Domains/Economics/HiddenAction.lean`, `BinaryContracts.lean` and `ExpectedUtility/VonNeumannMorgenstern.lean`.

## Deliverable 1: `CurvedContracts/DefinitionTests.lean`

- The file is 1073 lines long. It contains 130 `theorem`/`example` declarations and 8 instance models. It has no `sorry`, and `lake env lean CurvedContracts/DefinitionTests.lean` compiles it with **no errors and no warnings** in about 3.6 s.
- Header: `module`, then `public import CurvedContracts.Showcase`, then `public import LinearContractTheory.Prelims`. The Prelims import is already built; it supplies `payoff_le_OPT`, `payoff_le_MON`, `simplexOfFun` and `expReward_eq_of_law_eq_single`. Then `@[expose] public section` and the namespace `CurvedContracts.DefinitionTests`.
- `#print axioms` on a sample gives only `[propext, Classical.choice, Quot.sound]`. The sample was `CUR_eq_iSup_CURat`, `isTP2_iff`, `signChanges_id`, `detPayment_convexModel_log4` and `log_half_mem_curvatureSet_disconnectedModel`.

What is proved (every test the brief asked for, plus the cheap extras):

| Area | Tests |
|---|---|
| φ_λ | `curvedTransform_zero_left` (φ₀ y = y), `curvedTransform_zero_right` (φ_λ 0 = 0), `curvedTransform_pos` (y > 0 → φ > 0), `curvedTransform_nonneg`, `curvedTransform_strictMono` (for every λ), `curvedTransform_of_ne`, `curvedTransform_log_natCast` (φ_{log b}(n) = (bⁿ−1)/log b) |
| contract | `curvedWage_zero` (= `linearWage M α`), `curvedWage_zero_share` (α = 0 gives the zero contract), `linearWage (transformedModel M λ) α = curvedWage M α λ` (`rfl`), `payment_curvedWage` (payment = **α·Φ_a(λ)**), `agentUtility_curvedWage`, `profit_curvedWage` (R − αΦ, not (1−α)Φ), `limitedLiability_curvedWage`, `monotone_curvedWage` |
| transfers | `expTransfer_zero` (**Φ_a(0) = R_a**), `expTransfer_eq_mgf` (Φ = (M−1)/λ), `mgf_zero`, `mgf_pos` (so `log` in κ is never junk), `moment_zero`, `moment_one` (= R), `certaintyEquiv_zero`, `expTransfer_eq_curvedTransform_certaintyEquiv` (Φ = φ_λ(κ) for every λ), `survival_of_neg`, `survival_of_single` (strict `>`), `expTransfer_nonneg` |
| Λ, λ̄ | `mem_curvatureSet_iff` (unfolded: ∃ α ≥ 0, ∀ b, αΦ_b − c_b ≤ αΦ_a − c_a), `zero_mem_curvatureSet_iff` (λ = 0 means a linear best response with no cap), `zero_mem_curvatureSet_of_mem_linImpl`, `curvatureThreshold_eq_bot_iff` (λ̄ = −∞ ⇔ Λ = ∅), `le_curvatureThreshold`, `curvatureThreshold_eq_top_of_eq_univ`, `curvatureThreshold_coe` (nonempty and bounded ⇒ λ̄ is the real `sSup`) |
| P, α_min | `isClosed_bestResponseShares`, `isLeast_minCurvedShare` (the infimum is **attained** on Λ_a), `minCurvedPayment_eq` (P = α_min·Φ for rewards ≥ 0), `minCurvedPayment_of_notMem` (off Λ_a both P and α_min are the junk value 0) |
| values | `CURat_zero` (**`CURat M 0 = ALG M`**), `isLUB_CUR`, `isLUB_CURat`, `CURat_le_CUR`, **`ALG_le_CUR`** (needs only `Fintype A`, `Fintype O`), **`CUR_le_OPT`** (rewards ≥ 0), `CUR_le_MON` (rewards ≥ 0 and monotone), `CUR_eq_iSup_CURat`, `IsSetting.ALG_le_CUR_le_OPT` |
| ports at λ = 0 | **`curvedImpl_zero`** (= `linImpl M`), **`Ncurved_zero`** (= `N M`), `minShareCurved_zero`, `indiffShareCurved_zero`, `chainShareCurved_zero`, `isCurvedImplEnum_zero_iff`, `affineCurvedWage_zero`, `N_le_NcurvedAny` |
| ambiguous setting | `curvedWage (S.toModel F) α λ = S.curvedContract α λ` (`rfl`, and the same for affine), `curvedContract_zero`, `compatibleAt_zero_iff` (`CompatibleAt 0 S.expReward ↔ Compatible`), `worstCaseAt_zero`, `isOptimalCurvedAt_zero_iff`, `isOptimalCurved_zero_iff` (both ↔ `IsOptimalLinear`) |
| TP₂/TP₃ | `isTP2_iff`: `IsTP2 M ↔ ∀ a < a', LikelihoodRatioMonotone (F a') (F a)`, i.e. DRT's MLR in index order. Also: the 2×2 MLRP matrix ((2/3, 1/3), (1/3, 2/3)) is TP₂ and its row swap is not; with two actions `IsTP3 ↔ IsTP2`; `not_isTP2_concaveModel` |
| orders | `expReward_eq_of_isMeanPreservingSpread` (convex order forces equal means), refl lemmas, `signChanges_const_pos` (= 0), **`signChanges_id` (= 1)**, `isDeterministic_of_single` |
| hull, binding | `UniqueBindingConstraint.minCurvedShare_eq` (UBC ⇒ i is a best response at α₀ = α_{k,i}, λ ∈ Λ_i, and α₀ = `minCurvedShare`); `onLowerHullIncreasing_of_mem_curvatureSet` (fixes the orientation of the hull predicate); a point above a chord is not `OnLowerHullIncreasing`; `IsSetting.isWeakSetting` |
| derived models | `expReward_shiftedModel` (+s), `expReward_scaledModel` (×k), `prodLaw_weights`, `expReward_noisyModel` (R + E[Z]) |
| Ex 35 | `convexModel`: `IsConvexExample`, `IsSetting`, `IsDetSetting … ![1,2,3]`. At λ = log 4: Φ = (3, 15, 63)/log 4; payments (3/40, 15/40, 63/40) = (0.075, 0.375, 1.575); the agent's utility is 3/40 for all three actions (three-way tie). Λ_2 membership: log 4 ∈ Λ_2, **log 8 ∉ Λ_2**, 0 ∈ Λ_2. At log 4: **`minCurvedShare` = log 4/40**, **`minCurvedPayment` = 3/8**, **`curvedUtility` = 13/8**, and `detPayment … 1 (log 4) = 3/8` |
| Ex 36 | `concaveModel`: `IsConcaveExample`, `IsSetting`, R = (1, 2), Φ_G = φ(4)/4, Φ_A = φ(2), 0 ∈ Λ_A, not TP₂. Support extremes of G: **x̄ = 4, p̄ = 1/4, x̲ = 0, p̲ = 3/4** (the zero-weight outcome is excluded from the support) |
| Ex 37 | `nonmonoModel`: `IsNonmonoExample`, R = (0, 2, 8/5), **`IsWeakSetting` ∧ ¬`IsSetting`** (A1 fails), Φ_A(1/2) = 2(e − 1) |
| Ex 20 | `disconnectedModel` (c₂ = 1): `IsDisconnectedExample`, **`IsWeakSetting` ∧ ¬`IsSetting`** (equal means 13/10). Λ_2: **0 ∉, log(1/2) ∈, log(3/2) ∉, log 3 ∈**, consistent with main.tex's Λ_2 = (−∞, 0) ∪ (log 2, ∞) |
| Rem 23 | `exists_isThreeActionDetInstance` (for all c_A, c_H ≥ 0) |

No natural test failed. Every test I wrote was provable as stated, so none of them revealed a definition error.

Python cross-check (`/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/A/num.py`), computed from the definitions' semantics:
- Ex 35: the best-response interval for action 2 at log 4 is the single point log 4/40 = 0.034657, and the action is not a best response at log 8.
- Ex 36: α_min = 0.6010, 2.0066 and 6.6667 at λ = −0.5, −3 and −10.
- Ex 37: Φ(1/2) = (0, 3.4366, 5.1112); the breakpoints are 0.0582 and 0.1791.
- Ex 20: action 2 is implementable at log(1/2) and log 3 (α_min = 18.48 = 80·log 2/3, and 2.7465 = (5/2)·log 3); it is not implementable at 0 or log(3/2).

All of these agree with main.tex.

## Definition-by-definition verdicts

**atlas `BestResponse`** (HiddenAction.lean:67) is `∀ j, M.agentUtility w j ≤ M.agentUtility w a`, with `agentUtility w a = payment w a − cost a`. It is a weak best response over all actions, with no tie-break and no participation constraint. `curvatureSet` is therefore exactly main.tex §1's "∃ α ≥ 0 with U_A(α,λ;i) ≥ U_A(α,λ;i') ∀ i'" (`mem_curvatureSet_iff`). `CUR` and `CURat` go through `payoff` → `Implements` = `Selected` (principal tie-break) ∧ `Participates 0`. This follows the settled decisions.

| Definition (line) | Verdict | Notes |
|---|---|---|
| `curvedTransform` (336) | OK | It is main.tex Def 1 verbatim. Positive for y > 0, strictly increasing for every λ, φ₀ = id. |
| `curvedWage` (341), `transformedModel` (346) | OK | `= linearWage` at λ = 0; it is definitionally the linear contract on G_λ. |
| `expTransfer` (355), `mgf` (360) | OK | Φ = (M − 1)/λ, and Φ(0) = R. |
| `survival` (364) | OK | Strict `>`. Equals 1 below a nonnegative support. |
| `moment` (369), `variance` (373) | OK | μ₀ = 1, μ₁ = R. |
| `certaintyEquiv` (378) | OK | M > 0, so the `log` is genuine; Φ = φ_λ(κ) holds for every λ, including λ = 0. |
| `curvatureElasticity` (382) | OK | `deriv` of λ ↦ Φ_a(λ). That function is analytic, including at 0, so the `deriv` is genuine there (not proved here: it is the content of Prop 2(d)/7). If Φ ≡ 0 (R_a = 0) the value is the junk 0; consumers assume R > 0 (S1). |
| `topReward`, `bottomReward`, `topProb`, `bottomProb` (386–399) | OK | sSup/sInf of a finite **nonempty** set (a `StdSimplex` has nonempty support), so no junk. The support excludes zero-weight outcomes; the probabilities add up the weights of every outcome with that reward. Pinned on Ex 36. |
| `maxWelfare` (402) | OK | Needs `Fintype A`, which every claim has. |
| `curvedContractSet`, `linearContractSet`, `IsRewardMonotone`, `monotoneContractSet` (414–427) | OK | |
| `maxReward` (430), `minPosReward` (435) | OK | The `minPosReward` junk is recorded; `prop_expost` guards with `∃ j, 0 < x j`. On an empty `O`, `maxReward = 0` (S4). |
| `curvatureSet` (450), `CurvedImplementable` (454) | OK | Agent side, α ≥ 0, no cap; a superset of `linImpl` at λ = 0. |
| `curvatureThreshold` (460) | OK | `sSup` in `EReal`: ∅ ↦ ⊥, ℝ ↦ ⊤, nonempty and bounded ↦ the real `sSup`. All three cases are proved. No EReal arithmetic is used anywhere (only `≤`, `=`, `.toReal`; see S3). |
| `minCurvedShare` (465) | OK | Attained on Λ_a (closed set). Junk 0 off Λ_a, as recorded. Every consumer guards with `λ ∈ Λ` or uses λ where membership holds (Ex 36). |
| `minCurvedPayment` (471) | OK | = α_min·Φ on Λ_a (rewards ≥ 0, so Φ ≥ 0 and the infimum is bounded below). Junk 0 off Λ_a, as recorded. Agent-side infimum: at a degenerate α₀ where the principal's tie-break would pick another action, that action gives the principal at least R_i − α₀Φ_i. So `bestCurvedValue = CURat` is not inflated, and the infimum is the right object. |
| `curvedUtility` (475), `bestCurvedValue` (479) | OK | `bestCurvedValue` takes the sSup over a finite set, nonempty under A3 (the zero-cost actions are best responses at α = 0). `curvedUtility` is junk `R_a` off Λ_a (S6). |
| `transferRatio` (483) | OK | ρ_{ka} = Φ_k/Φ_a, with the argument order checked. Junk when Φ_a = 0 (S1). |
| `agentValue` (488) | OK | |
| `CURat` (494), `CUR` (498) | OK | Genuine suprema for finite A (`isLUB_*`). `CURat M 0 = ALG M`, `ALG ≤ CUR ≤ OPT`, `CUR ≤ MON`, `CUR = ⨆ CURat`. |
| `indiffShareCurved` (504) | OK | = `indiffShare` at λ = 0. Junk when the two Φ are equal, as in DRT (S1). |
| `UniqueBindingConstraint` (512) | OK | It implies λ ∈ Λ_i and that α₀ = α_{k,i}(λ) is exactly `minCurvedShare` (proved). Constraints with Φ_j > Φ_i are slack, and so are ties in Φ with higher cost. |
| `OnLowerHullIncreasing` (523) | OK | The orientation is right: implementable ⇒ on the hull (proved). The converse holds by Farkas, and is Prop 13(a)/(d): a hull point p with p.1 ≥ Φ_a and p.2 < c_a can be rewritten as θP_a + (1−θ)q with q a mixture of the others, which is exactly 13(d)'s certificate. |
| `IsWeakSetting` (531) | OK | Implied by `IsSetting`. Ex 20 and Ex 37 satisfy it and fail A1, which confirms the exceptions. |
| `IsDeterministic` (537), `IsDetSetting` (543) | OK | `y a ≥ 0` follows from rewards ≥ 0 (the law has nonempty support). Ex 35 satisfies `IsDetSetting`. |
| `lawMatrix`, `MinorsNonneg`, `IsTP2`, `IsTP3` (547–562) | OK | Rows and columns come from order embeddings (strictly increasing); `det (F.submatrix r s)` is the standard TP_p minor. `IsTP2 ⇔` index-ordered MLR (proved). TP₂ holds and fails on the expected examples. p > #actions is vacuous. |
| `IsTP2Setting`, `IsTP3Setting` (566–572) | OK | "distinct rows" is `Function.Injective M.law`; "x₁ < ⋯ < x_m" is `StrictMono M.reward`. |
| `RewardDominates`, `RewardLawsDiffer` (580–585) | OK | Direction: i dominates k. |
| `IsMeanPreservingSpread` (590) | OK | The convex order with i the riskier action; equal means are proved. This matches Prop 9(b) and Cor 21. |
| `signChanges` (598) | OK | Strict alternation, zeros skipped, value in ℕ∞; `signChanges id = 1` and `signChanges 1 = 0` are proved. |
| `shiftedModel`, `scaledModel`, `prodLaw`, `noisyModel` (605–632) | OK | E[x+s] = R+s; E[kx] = kR; the product weights are correct; E[x+Z] = R + E[Z]. `Z ≥ 0` is a hypothesis of `prop_noise` (correct). |
| `detPayment` (637) | OK | Matches Thm 17(c). Junk 0 for the first action, as recorded; the claims use `0 < i`. φ_λ(y_i) > 0 for i > 0. Pinned: 3/8 on Ex 35 at log 4, equal to `minCurvedPayment`. |
| Instance predicates (646–671) | OK | The data were re-checked against main.tex: Ex 20 F₁ = (.4, 0, .5, .1), F₂ = (.2, .5, .1, .2), x = (0, 1, 2, 3), both means 1.3; Ex 35 (1, 2, 3)/(0, .3, 1.5); Ex 36 G = (3/4, 0, 1/4), A = δ₂, c = (0, 1/2); Ex 37 O = δ₀, A = δ₂, G = (.6, 0, .4), c = (0, .2, .5); Rem 23. **All five are satisfiable** (models constructed). |
| `curvedImpl`, `Ncurved`, `minShareCurved`, `IsCurvedImplEnum`, `chainShareCurved`, `NcurvedAny`, `affineCurvedWage` (685–719) | OK | Each reduces exactly to its DRT counterpart at λ = 0 (proved), and `N ≤ NcurvedAny`. They keep the α ∈ [0,1] cap (settled decision). |
| `AmbiguousSetting.curvedContract`, `affineCurvedContract`, `CompatibleAt`, `worstCaseAt`, `IsAmbiguousAt`, `IsOptimalCurvedAt`, `IsOptimalCurved` (737–768) | OK | The two contracts are definitionally `curvedWage`/`affineCurvedWage` of `S.toModel F` (`rfl`). At λ = 0 with T = R, reading B equals DRT's objects (proved), and so does reading A. `worstCaseAt` is bounded below (rewards ≥ 0) and nonempty under `IsAmbiguousAt`. |

## Junk values and edge cases

| Case | Finding |
|---|---|
| **λ = 0** | Every object reduces correctly (proved list above). `curvedTransform` and `certaintyEquiv` are special-cased; there is no `/0`. |
| **α = 0** | Gives the zero contract (proved). Its payoff is genuine: A3 plus limited liability ⇒ some action is implemented. |
| **Empty Λ_a** | `curvatureThreshold = ⊥`, which is genuine (proved). `minCurvedShare` and `minCurvedPayment` are 0 and `curvedUtility` is `R_a` (junk, proved). Every claim that uses them either guards with `λ ∈ Λ` or uses them only where membership holds (eq_payment, thm_det_c, thm_mlrp, cor_local, the examples). `cor_two`'s `∀ λ`, and the `atTop` limits for actions with Λ = ℝ, are fine because Λ = ℝ there. I checked every use (grep at lines 1386–2148, 2831). |
| **sSup/sInf of empty or unbounded sets** | `CUR`, `CURat`, `bestCurvedValue`, `agentValue`, `maxWelfare` and `topReward`/`bottomReward` are nonempty and bounded whenever `[Fintype A]` holds, and every claim has it. `payoff`'s `sSup ∅` cannot occur, by limited liability and A3. `worstCaseAt` is guarded by `IsAmbiguousAt`. |
| **Division by zero** | R_a = 0 (Φ_a ≡ 0) gives junk in `transferRatio` and `curvatureElasticity`; equal Φ gives junk in `indiffShareCurved`. In every consumer the denominator is positive under the claim's hypotheses (UBC + R_k > 0; MLR with distinct rows ⇒ Φ_i > Φ_k ≥ 0 for k < i; port hypotheses Φ_a < Φ_{a'}). In `eq_payment` with Φ_i = 0, both sides are legitimately 0. No exploit. |
| **EReal** | Only `sSup`, `≤` and `.toReal` are used, with no arithmetic. `.toReal` of ±∞ is 0 (S3); this does not fire because λ̄_i is finite in Thm 17, and `cor_candidates` guards it. |
| **`ncard` of infinite sets** | `Ncurved` and `NcurvedAny` are only used under `[Fintype A]`. |
| **`Nat` subtraction** | `chainShareCurved` uses `i − 1` only when i ≠ 0. `e (Ncurved − 1)` is safe because Ncurved ≥ 1 under A3 (α = 0 implements a zero-cost action). `thm_finite` (m − 2): at m ≤ 2 the bound is 1 component, which is also the correct value. |
| **`analyticOrderAt` (prop_orders_c)** | It is junk 0 for a non-analytic function, but λ ↦ Φ_i − Φ_k is analytic everywhere, including at λ = 0 through the piecewise definition, so this is not exploited. |

## Findings

| # | Lean name (line) | Class | Severity | Problem | Proposed fix |
|---|---|---|---|---|---|
| S1 | `transferRatio` (483), `curvatureElasticity` (382), `indiffShareCurved` (504) | S | minor | The `x/0 = 0` junk (Φ_a = 0, i.e. R_a = 0; or equal Φ) is not recorded in these docstrings, unlike `minCurvedShare`, `minPosReward` and `detPayment`. No claim exploits it (see the table above). | Add "junk `0` if `Φ_a(λ) = 0` (i.e. `R_a = 0`)" or "if the two Φ are equal" to the three docstrings. |
| S2 | `minShareCurved` (694) vs `minCurvedShare` (465) | S | minor | Near-identical names for different objects: capped α ∈ [0,1] with `Implements` (principal tie-break + IR), versus α ≥ 0 with `BestResponse` (agent side). It is easy to use the wrong one when proving the ports or main.tex claims. | Cross-reference the two docstrings. Optionally say in `minCurvedShare`'s docstring that the infimum is attained on Λ_a (proved: `isLeast_minCurvedShare`). |
| S3 | `curvatureThreshold` (460), used via `.toReal` in `thm_det_d` (1663–1668) | S | minor | `EReal.toReal` sends ±∞ to 0. `thm_det_d` does not itself assume that λ̄_i is finite. This is harmless, because λ̄_i is finite under `IsDetSetting` (Thm 17), so the junk cannot make the claim true. `cor_candidates` already guards with `∃ r : ℝ, λ̄ = r`. | Optional: state `thm_det_d`'s first conjunct as `∃ r : ℝ, curvatureThreshold M i = r ∧ r ∈ Λ_i ∧ …`, for robustness. |
| S4 | Module docstring, "Contract-shape claims" (115–117); `maxReward` (430) | S | minor | "every such `x` is the reward vector of a setting satisfying A1–A3" is false for an **empty** `O`, which has no `StdSimplex` and hence no `Model`. The shape claims quantify over every `Fintype O`, so they include O = ∅, where `maxReward = 0`. Only `prop_limits_not_closed` is affected; its SUSPECT already lists the empty type, and it is false anyway for m = 2. | Add `[Nonempty O]` to the four `Fintype O` shape claims, or amend the docstring to "every such `x` on a nonempty `O`". |
| S5 | `maxWelfare`, `agentValue`, `bestCurvedValue`, `CURat`, `CUR`, `Ncurved`, `NcurvedAny` | S | minor | Defined without `[Fintype A]`, so they are junk for an infinite A. Every claim binds `[Fintype A]`. | None needed. A docstring note is optional. |
| S6 | `curvedUtility` (475) | S | minor | Off Λ_a its value is the junk `R_a` (it inherits P = 0); only `minCurvedPayment`'s docstring says so. | Add "junk `R_a` if `λ ∉ Λ_a`". |

No E-def, E-stmt or E-junk finding. I found no F finding either; claims are outside my scope, and none of my tests contradicted a main.tex claim. Ex 35's U₂(log 4) = 13/8, Λ_2 ∌ log 8 and P₂ = 3/8, and Ex 20's four memberships, all agree with main.tex.

## Verdict

**SATISFIED.** There are no E findings. Every definition means what its docstring and its source say, the λ = 0 reductions to DRT-Lean are proved, and every junk value is either recorded or unreachable under the claims' hypotheses. S1–S6 are optional docstring and robustness improvements.
