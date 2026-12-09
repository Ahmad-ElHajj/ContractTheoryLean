# Stage C findings: curved contracts

This file reports what the Lean formalization of curved contracts established. A curved contract has the form

  t_j = α·φ_λ(x_j),   φ_λ(y) = (e^{λy} − 1)/λ,   φ_0(y) = y.

The project checks two sets of claims:
- the AI-written report `main.tex`;
- the 49 results of Dütting–Roughgarden–Talgam-Cohen, *Simple versus Optimal Contracts* (DRT), each ported to curved contracts.

The Lean code is in `CurvedContracts/`.

## How to read the verdicts

Every claim is a frozen `def X : Prop`, stated in the source's own form and checked by five independent auditors (`blueprint/curved/audit/`). A theorem `X_verdict` settles it in one of two ways:
- **proved:** `X_verdict : X`;
- **refuted:** `X_verdict : ¬ X`, a machine-checked counterexample.

False statements were **never edited** to make them true. Where a repaired version is interesting, it appears as a separate companion claim, which is proved. Every refutation was checked by an independent reviewer (`blueprint/curved/review/`). The reviewer asked whether the counterexample defeats the mathematics or only exploits the encoding. **No refutation was found to exploit the encoding.**

Every settled verdict depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

**Result: all 172 claims are settled. 128 are proved and 44 refuted; none is left open.**

| | proved | refuted | total |
|---|---|---|---|
| main.tex claims, with their repaired companions, one contrast claim and `mlrp_gap_upper` | 97 | 9 | 106 |
| DRT ports (`port_*`), including the strict-reward and n ≥ 3 variants | 31 | 35 | 66 |
| **total** | **128** | **44** | **172** |

## 1. New result: curved contracts beat linear contracts by one action under MLRP

`mlrp_gap_upper` (`Results/MlrpGap.lean`) states that on every MLRP setting with n ≥ 2 actions,

  OPT ≤ (n − 1) · CUR.

The ported DRT Theorem 6 (`port_theorem6`) shows that the factor n − 1 is tight. Linear contracts can lose a factor of n (DRT Thm 3), so under MLRP optimizing the curvature improves the worst case by exactly one action.

This answers main.tex's Open question 1 for MLRP settings. It also refutes the ports of DRT Thms 3 and 7: a lower bound of (n − ε)·CUR is impossible.

**Proof idea.** Let `top` be the costliest action; under A1 it has the highest R. There are two cases.

1. **Every action other than `top`.** Its welfare is at most (n − 1)·ALG. This is a telescoping argument along the linear envelope, in the spirit of DRT Thm 2, that does not need A2 on the sub-model.
2. **`top` itself.**
   - As λ → +∞, curved contracts converge to pure top-outcome bonuses, since λe^{−λx̄}Φ_a(λ) → F_{a,top}. So CUR ≥ R_top − T_∞, where T_∞ is the cheapest top-only payment that makes `top` a best response.
   - By MLRP, every limited-liability contract implementing `top` pays at least T_∞.

Together these give OPT ≤ max((n − 1)·ALG, CUR) ≤ (n − 1)·CUR.

Auditor E found the result and wrote the paper proof (`blueprint/curved/audit/E_round3_gap_proof.md`). It is formalized in `Results/MlrpGap.lean`.

## 2. main.tex errata

Nine main.tex statements are false as written. Each has a proved companion that states the true version.

| main.tex | claim | why it fails (witness) | true companion |
|---|---|---|---|
| Prop 4(b) | `prop_limits_b` | Breaks when x_max = 0, e.g. one outcome with reward 0: the contract is 0, but the claimed limit is β. | `prop_limits_b_pos` (x_max > 0) |
| Prop 4, last sentence | `prop_limits_not_closed` | "The limits are not curved contracts" fails when x = (0, 1): the top bonus is linear there. | `prop_limits_not_closed_iff` (exact condition) |
| Prop 10, λ → +∞ | `prop_extreme_top` | An action with reward 0 surely has Φ ≡ 0, which contradicts the claimed asymptotics. | `prop_extreme_top_pos` |
| Prop 14(a) | `prop_breaks_a` | "U_P is strictly decreasing in λ" needs R_a > 0, as in Prop 7. | `prop_breaks_a_pos` |
| Prop 13(e) | `prop_carry_e` | Under the strict reading of "decreasing", fails for zero-reward actions. | `prop_carry_e_pos` |
| Cor 21 | `cor_equal_means` | Identical laws form a (trivial) mean-preserving spread, so the claimed strict gap fails. | `cor_equal_means_nontrivial` |
| Remark 23 | `rem_curved_vs_general` | At the boundary c_A = c_H, the flat contract (0, 1, 1) makes the middle action a best response. | `rem_curved_vs_general_ne` |
| Cor 25 | `cor_local` | "For **every** λ, P_i(λ) ≠ P_i(0)" is false. With x = (0, 1, 2), k = δ₀, k′ = (4/5, 0, 1/5) and i = δ₁, the bound fails on the whole interval (log 2, log 4), e.g. at λ = log 3. The statement is a local one. | `cor_local_near_zero` |
| Cor 28 | `cor_two` | Non-attainment fails on a tie R_1 = OPT. Witness: x = (0, 1, 2), F = (½, ¼, ¼), (¼, ¼, ½), c = (0, ¼). | `cor_two_value`, `cor_two_strict` |

**Severity.** Seven of the nine fail only at a boundary case:
- zero rewards: Prop 4(b), Prop 10, Prop 13(e), Prop 14(a);
- a trivial spread: Cor 21;
- a cost tie: Remark 23;
- a payoff tie: Cor 28.

The other two are substantive:
- **Cor 25** overclaims a global statement where only a local one holds.
- **Prop 4's last sentence** has a genuine exception at x = (0, 1).

Every other main.tex result checked here holds as stated, including:
- the φ calculus (Prop 2);
- the Laplace and log-convexity structure (Props 7, 9(a, b));
- carry-over of linear-contract geometry (Prop 13);
- joint structure (Prop 15);
- deterministic technologies (Thm 17);
- monotone implementability under TP₃ (Thm 18);
- the MLRP theorem (Thm 26) and the finite candidate set (Cor 27);
- the gaps (Thm 31);
- all four worked examples (Examples 20, 35, 36, 37).

## 3. Which DRT results survive the move to curved contracts

The 61 ports are listed with their exact statements in `blueprint/curved/PORTING.md`. A **fixed-λ** port asks whether the DRT result holds for curved contracts of one fixed curvature λ. A **sup** port optimizes over λ as well.

### Survive

- **Basic structure.**
  - Obs 1: curved contracts are linear contracts on the transformed model.
  - The implementable-action enumeration.
  - Lemma 1(b): welfare on the envelope, with welfare R − c.
  - Cor 2(b), Cor 3, Cor 4(a), Obs 5.
- **Robustness under ambiguity:** Lemma 3(a), Cor 5(a, b), and existence of an optimal linear contract (b).
- **Approximation bounds** as suprema:
  - Thms 2(b), 2W(b), 4(b), 5(b), 6;
  - the fixed-curvature constructions of Thms 3(b) and 7(b).
- **Lower-bound families** (Cor 6, Cor 7, both readings), with new constructions (§4).
- **"Pay only for the top outcome"** results, as suprema: Props 6(a) and 8(a) with strictly increasing rewards, Prop 7(a), Lemma 7(a) with strict rewards.
- **Examples:** DRT Examples 1 and 2 (exact CUR values), Obs 3, no-rejection, and existence of an optimal contract (a).

### Fail

- **α ≤ 1 is no longer without loss of generality** (`port_linearShare_le_one_wlog`). On Example 36 at λ = −3 ln 2, the share 8192 ln 2/4011 > 1 earns 254/191, more than any α ∈ [0, 1] at any λ.
- **Welfare can fall as the share rises** (Lemma 1(a), Cor 1, Cor 2(a)), on Example 35 at λ = log 3. The cause is the principal's tie-break: linear contracts break ties by R, curved contracts by welfare.
- **Lemma 2:** α = 1 is no longer the welfare point (Example 35 at λ = log 4).
- **Two actions can be implemented by one contract** (Obs 2). Observation 6 and the Obs 3 example fail at λ = ±ln 2.
- **Implementability depends on the reward distribution, not only on R** (Cor 4(b)): a mean-preserving spread changes Φ and leaves R unchanged.
- **Max-min optimality under ambiguity fails** (Lemma 3(b), Thm 1(a, b), optimal-linear existence (a)), on an ambiguous instance at λ = log 4.
- **Lower bounds against CUR**: Thms 3(a), 7(a), and their n ≥ 3 variants, refuted by §1.
- **Bounds that count only the implemented actions** (Lemmas 4, 5; Thms 2(a), 2W(a), 4(a), 5(a)). On S₄ (x = (0, 7, 16)) at λ = ln 2, only the zero action is implementable.
- **Prop 3: implementable does not imply curvedly implementable.** On P3 the monotone contract (0, 0, 5/7, 5/7) implements action 1, yet Λ₁ = ∅. The curvature constraints reduce to 30r² − 17r + 3 ≤ 0, whose discriminant is −71.
- **Prop 5(a), CUR = OPT without MLRP**, fails on E5: CUR ≤ 1 < 5/4 ≤ OPT.
- **Attainment.** Prop 5(b)–8(b), Lemma 7(b) and optimal-contract existence (b) all fail on DRT's own Example 2. The supremum CUR = OPT = 5/3 is approached but never reached, because the curved family is not closed.
- **Tied top rewards** (Props 6(a), 8(a), Lemma 7(a), on witness T, x = (0, 1, 1)). A curved contract is a function of the reward, so it cannot separate outcomes with equal rewards. With strictly increasing rewards all three hold.

## 4. The hardest claims

There are no open claims left. Seven claims were deferred during planning or marked open by the audit; all seven are now proved.

### Descartes' rule of signs for exponential sums

`Results/ThmFinite.lean` proves a Descartes rule with multiplicity, in this general form: a sum of exponential atoms plus continuous densities over intervals has at most as many zeros (counted with `analyticOrderAt`) as it has sign changes. The proof is by induction, multiplying by e^{−cλ} and applying Rolle's theorem at each step. It gives three main.tex results:
- **Thm 16** (`thm_finite`): every curvature set Λ_a is a union of at most (m − 2)·C(n, 2) + 1 intervals.
- **Prop 9(c)** (`prop_orders_c`): Φ_i − Φ_k has at most m − 2 zeros, and at most as many as the sign changes of S_i − S_k.
- **§5.2** (`tp_exponential_family`): exponential families are totally positive of every order.

None of the three proofs uses its setting hypothesis (`IsSetting` or `IsWeakSetting`), so the results hold more generally than stated.

### The ports of DRT Cor 6 and 7

These ports are lower-bound families: on a reward or cost range of a given size, curved contracts lose at least a factor of n/2 (Cor 6) or (n − 1)/2 (Cor 7). All four are proved, two of them with new constructions:
- **Cor 6, n = 3** (`PortCorollary6.lotModel`). Rewards are x = (1, 3, 11) and costs (0, 3/2, 5/2).
  - The two cheaper actions are point masses on outcomes 0 and 1. The costliest is a lottery with mass 15/16 on outcome 1 and 1/16 on outcome 2.
  - Here OPT ≥ 3/2 while CUR = 1 exactly. To implement the middle action, a curved contract must stay unattractive against the lottery, and that forces it to overpay.
- **Cor 6, n ≥ 4.** DRT's Thm 6 family, with the top outcome split into n − 3 outcomes.
- **Cor 7, n ≥ 4** (`PortCorollary7.F7`). The DRT ladder with its two cheapest actions dropped, costs shifted by 1 − 1/(2n), and the result rescaled into [1, C). Dropping the two cheapest actions is what makes the cost range fit. The first attempt, adapting Thm 6 directly, fell short by about a factor of 2.
- **Fixed-λ versions.** These follow because the witnesses keep CURat bounded below at every λ.

Together with §1, Cor 6 gives the following bracket for MLRP settings with n actions whose rewards span [1, 2ⁿ):

  (n/2)·CUR ≤ OPT ≤ (n − 1)·CUR,

where the lower bound holds for some setting and the upper bound for every setting.

## 5. Verification

- The full `lake build` passes.
- `scripts/check_showcase_sync.py --lib all` passes. All 172 claim statements in `Results/` are identical to the audited, frozen `CurvedContracts/Showcase.lean`.
- `scripts/check_curved_file.py` passes on all 75 Results files. It checks that the claim `def`s are unchanged, that each verdict has type `X` or `¬ X`, and that there is no `sorry`, `native_decide`, extra `axiom` or similar loophole.
- `#print axioms` on all 172 verdicts gives `[propext, Classical.choice, Quot.sound]`.
- Independent reviews of all 44 refutations are in `blueprint/curved/review/review1.md` and `review2.md`. No refutation relies on an encoding artifact.
