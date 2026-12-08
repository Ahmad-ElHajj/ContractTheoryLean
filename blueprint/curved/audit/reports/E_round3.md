# Stage C statement audit, round 3: auditor E (narrow confirmation)

File under audit: `/home/thinkito/Desktop/BU/ds574/project/LinearContractTheory/CurvedContracts/Showcase.lean` (3583 lines, built).
Scope: `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/round2_to_round3.diff`.

## Result

**SATISFIED.** No E findings and no new F findings.

| Check | Outcome |
|---|---|
| 1. E1 resolved | Yes. |
| 2. Nothing else changed | Confirmed. |
| 3. Docstring of `mlrp_gap_upper` represents my argument | Yes; three optional precision notes below. |
| 4. Full paper proof of the bound | Written; I found no gap. The point you flagged is handled explicitly. Not formalized. |

## 1. E1 is resolved

`prop_small_m_strict_b` (line 1184) now has the conjunct `(∀ j, 0 < x j → 0 < t j)` in its comparison class.

- The statement is literally the fix I proposed: `rfl` against my round-2 text, in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/Scratch6.lean`.
- With the fix, the class equals Prop 5(b)'s `{0 < t_1 < t_2}` on Prop 5(b)'s domain (kernel-checked in the same file), so (a)–(c) are the equality cases, as the docstring now says.
- The fixed claim is true:
  - Inclusion: `φ_λ` is strictly increasing, `φ_λ(0) = 0`, and `φ_λ > 0` on positive rewards.
  - Strictness: under either hypothesis there are three distinct positive rewards `a < b < c`. Take `t = x` except at `c`, where `t_c ≠ c` is chosen to keep strict monotonicity. A curved contract agreeing with `t` at `a` and `b` has `λ = 0`, `α = 1` (Prop 2(h)), hence pays `c` at `c`. So `t` is in the class and not curved.

## 2. Nothing else changed

- The given diff is byte-identical to the diff of the round-2 snapshot against the current project file, and the current file is byte-identical to `Showcase.round3.lean`.
- Besides the E1 fix and the new claim, every hunk is a docstring or a comment.
- The `.olean` is current, and my scratch file compiles against the new names.
- Claim format: 172 closed `def X : Prop`, 172 matching `X_verdict : X := by sorry`, no mismatch, no axioms. The count is 171 + `mlrp_gap_upper`, as the docstring says.

I read the changed docstrings and comments for accuracy:

- **Envelope tie-break and `port_lemma2_welfare`.** "Holds for every `α` and every model" is right: the equivalence is definitional. "At `λ = 0`, under A2 and `α ∈ [0, 1]`, it coincides with DRT's `OnUpperEnvelope`" is right: at a tie the welfare gap is `(1 − α)(R_b − R_a)`, and at `α = 1` A2 leaves no ties on the envelope.
- **`rem_small_m_loss`.** "Checked independently" matches my round-2 result.
- **`port_theorem3_a`, `port_theorem7_a` and the `_ge3` variants.** The relabelling to EXPECTED FALSE is right. `mlrp_gap_upper` implies the negation of all four; this is kernel-checked (`AuditE3.refutations_of_mlrp_gap_upper` in `Scratch6.lean`, standard axioms).

## 3. The docstring of `mlrp_gap_upper` (line 3145)

- The statement is literally the bound from my round-2 scratch (`rfl` in `Scratch6.lean`).
- The three-step outline is my argument, stated correctly.
- The remark about `port_theorem6` is accurate. Stage B's `theorem6` gives an `IsMLRPSetting` with `(n − 1 − ε)·MON ≤ OPT`, and `CUR ≤ MON`, so the factor `n − 1` would be tight.
- "`2 ≤ n` is needed" is right.

Optional precision notes (class S):

- **S15.** The numerics sentence quotes "largest ratio 1.29" and "best 1.83–1.88". These are values of `OPT / max(ALG, R_top − minpay(top))`, that is, `OPT` over the proof's lower bound for `CUR`. They overstate `OPT/CUR`. One clause would make that clear.
- **S16.** The table says "true (likely)". There is now a complete paper proof, so "true (paper proof, not formalized)" would be accurate. It is worth recording that `StrictMono M.reward` (inside `IsMLRPSetting`) cannot be dropped: `x = (0, 1, 1)`, `F_1 = (1/2, 1/4, 1/4)`, `F_2 = (0, 1/4, 3/4)`, `c = (0, 1/5)` has MLRP and `CUR = 3/5 < 7/10 = OPT` at `n = 2`.
- **S17.** "By DRT's Thm 2 argument on the envelope without `top`" is right as a description. For whoever formalizes it: Stage B's `theorem2_welfare` cannot be applied as a black box to the model without `top`. That sub-model can violate A2, and one still needs `ALG` of the sub-model to be at most `ALG M`, which is the case analysis in section 2.4 of the proof.

## 4. The proof

Written in full at `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E_round3_gap_proof.md`: preliminaries, step 1, step 2, step 3, the conclusion, a table of where each hypothesis is used, and formalization notes.

**The argument has no gap that I can find.** It is a paper proof; none of it is formalized.

**The flagged point.** In step 1 the pieces `(β_q, j_q)` come from the envelope of the actions other than `top`, and at `β_q` the agent may in fact choose `top`. The per-piece bound is a statement about the payoff of the linear contract `β_q` in the full setting, not about the chosen action:

- If `top` is not strictly above the restricted envelope at `β_q`, then `j_q` is a best response in the full setting, so the payoff is at least `(1 − β_q) R_{j_q}`.
- If `top` is strictly above, it is the unique best response and the payoff is `(1 − β_q) R_top`. This is at least `(1 − β_q) R_{j_q}`, because `R_top` is the largest expected reward (A1) and `β_q ≤ 1`.

Either way `(1 − β_q) R_{j_q} ≤ payoff(β_q x) ≤ ALG`. This holds for every piece used; the pieces are taken on `[0, 1]` only.

**Other points made rigorous.**

- The pieces are defined through the selection "maximizer with the largest `R`", and the only property used is that `j_q` is *a* maximizer at both `β_q` and `β_{q+1}` (closedness). The telescoping identity follows.
- Step 2 needs only the limit `λ e^{−λ x_ω} Φ_a(λ) → F_{a,ω}` and `F_{b,ω} < F_{top,ω}`. It does not need first-order dominance or monotonicity in `λ`.
- Step 3 is a direct computation from the cross-multiplied MLRP.
- A2 is never used.

**New checks** (scripts in `/tmp/claude-1000/s/632937414102/scratchpad/curved/audit/E/`):

| Script | Test | Result |
|---|---|---|
| `r3_step1.py` | Step 1 in exact rational arithmetic on 60240 settings (random with `n ≤ 6`, four cost styles including "`top` is cheap"; DRT's Theorem 6 family with `n ≤ 7`): telescoping identity, per-piece bound, conclusion | 110725 pieces, 0 failures. In 11717 pieces `top` is strictly above the restricted envelope at `β_q`; in 493 it ties. |
| `r3_drt6.py` | The full bound on DRT's Theorem 6 family (MLRP, 4 outcomes, `n = 3, 4, 5`) | Holds in all 18 instances. With a grid lower bound for `CUR`, `OPT/((n−1)·CUR)` is at most 0.985 at `ε = 0.03`. |
| `Scratch6.lean` | The two `rfl` checks, the Prop 5(b) class equality, and the four refutations from `mlrp_gap_upper` | compiles; standard axioms |

## Verdict

**SATISFIED.** No E findings.
