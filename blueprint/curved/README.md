# Stage C blueprints: curved contracts

**Status: complete.** All 172 claims are settled (128 proved, 44 refuted), using standard axioms only; see `CURVED_FINDINGS.md`. The blueprints were written before the proofs. Where they disagree with the Lean files, the Lean files are authoritative. In particular, the claims listed below as deferred or open (`prop_orders_c`, `thm_finite`, `tp_exponential_family`, and the Cor 6/7 ports) are now all proved.

Each file in `CurvedContracts/Results/<File>.lean` has a blueprint `<File>.md`. A blueprint gives, for every claim in its file:
- the expected verdict;
- either a proof route or exact counterexample data;
- its dependencies;
- the shared preliminaries it needs.

Each claim is a frozen `def X : Prop`. Its verdict `X_verdict` is proved as `X`, or refuted as `¬ X`.

- `PORTING.md` maps the 49 Stage B results to their curved ports.
- `audit/` holds the statement audit: five auditors over three rounds, with their reports, auditor E's proof of `mlrp_gap_upper`, and scratch refutations.
- `scratch/` holds the blueprint writers' compiled scratch Lean (bpA–bpE). It is not part of the build and imports `CurvedContracts` or `CurvedContracts.Showcase`.
  - `scratch/bpA/PhiAPI.lean`: the core φ/Φ API.
  - `scratch/bpB/Reduction.lean`, `Mixture.lean`: the reduction API and the `prop_carry_d` Farkas proof.
  - `scratch/bpB/CauchyBinet.lean`: a rectangular Cauchy–Binet positivity lemma.
  - `scratch/bpC/Shrink.lean`, `Instances.lean`: the `rem_small_m_loss` perturbation, and the example models.
  - `scratch/bpE/Scratch1.lean`: **`mlrp_gap_upper` and `port_lemma7_a_strict`, proved sorry-free.**

Writers by file group:

| Writer | Files |
|---|---|
| bpA | φ/Φ analysis, main.tex §1–3 |
| bpB | main.tex §4–5 |
| bpC | main.tex §6–8 |
| bpD | ports of DRT §3–4 |
| bpE | ports of DRT §5–6 and Appendices A–C, plus `MlrpGap` |

## Shared preliminaries (planned modules)

| Module | Contents | Main sources |
|---|---|---|
| `CurvedContracts/Prelims/Phi.lean` | φ_λ: integral form for all λ, translation and scaling, derivatives in y and λ (including at 0), strict monotonicity in λ, the ratio lemmas, limits, analyticity, exponential-sum identities | `PropPhi.md` (A, B), `Sec4Reduction.md` (P), `EqPayment.md`, bpE |
| `CurvedContracts/Prelims/Transfer.lean` | Φ, mgf, layer cake, Cauchy–Schwarz and log-convexity, support extremes and top-outcome limits, rescaling of best responses | `PropPhi.md` (C–E), `Sec4Reduction.md` (F), `MlrpGap.md`, `CorTwo.md` |
| `CurvedContracts/Prelims/Reduction.lean` | curved on M = linear on `transformedModel M λ` (agent side), welfare-tie-break envelope, curvature sets, `minShareCurved`/`IsCurvedImplEnum` API, attainment of `CURat`, `ALG ≤ CUR ≤ MON ≤ OPT`, `EqPayment` and `UniqueBindingConstraint` lemmas, shrink lemmas, scaling API, ambiguous-setting payments | `Sec4Reduction.md` (R1–R19, X), `PortCorollary3.md`, `EqPayment.md`, `RemSmallMLoss.md`, bpE |
| `CurvedContracts/Prelims/Order.lean` | survival dominance, FOSD from MLR, rectangular Cauchy–Binet positivity, 2×2 Binet–Cauchy | `Sec4Reduction.md` (O, M1), `ThmMlrp.md` |

`DefinitionTests.lean` imports `Results.PortLemma2`. Results and Prelims files must therefore **not** import it; reusable lemmas from it are copied into Prelims.

## Proving waves

1. **Prelims:** `Phi`, `Reduction` and `Order` in parallel, then `Transfer`. Alongside them:
   - `MlrpGap`, ported from the scratch proof; then the `PortTheorem3`/`PortTheorem7` refutations and `PortLemma7`;
   - the refutations that port existing auditor Lean proofs.
2. **Main.tex analysis** (§2–3) on `Phi`/`Transfer`. **§4–5** on `Reduction`/`Order`. **Ports of DRT §3–4** on `Reduction`.
3. **§6–8:** `EqPayment` first, then elasticity, MLRP, `CorTwo`, the examples and `ThmGaps`. **Ports of DRT §5–App.** **`ThmTp3`** (after `prop_phi_h`).
4. **Last (research or deferred):**
   - deferred by the user's decision: `prop_orders_c`, `thm_finite` (Descartes' rule for exponential sums);
   - deferred by the orchestrator, because it needs the same exponential-sum machinery: `tp_exponential_family`;
   - open problems: `port_corollary6_a`/`_b` (open only at n = 3) and `port_corollary7_a`/`_b` (n ≥ 4).

## Expected verdicts

Each blueprint lists its claims' expected verdicts; `PORTING.md` and `audit/reports/` give the sources. Two kinds of claim are expected to be refuted:
- main.tex claims marked `-- SUSPECT` in their Results files, and the strict `prop_carry_e`;
- ports marked `-- EXPECTED FALSE`.

Every refutation will be independently reviewed. The question for the reviewer is whether the witness defeats the mathematics, or only exploits encoding.
