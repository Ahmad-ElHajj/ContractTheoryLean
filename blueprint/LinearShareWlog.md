# Blueprint: DRT §3 "α ≤ 1 is w.l.o.g." (ALG is attained on [0, 1])

Lean target: `linearShare_le_one_wlog` in `LinearContractTheory/Results/LinearShareWlog.lean`.
Paper: DRT §3, first paragraph ("α ≤ 1 is w.l.o.g. because the expected payoff to the principal
would be negative otherwise").

## Statement

```lean
theorem linearShare_le_one_wlog (hM : IsSetting M) :
    ALG M = sSup {payoff M (linearWage M α) | (α : ℝ) (_ : α ∈ Set.Icc 0 1)} ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, payoff M (linearWage M α) = ALG M
```

## Paper proof (DRT)

One sentence: for `α > 1` the principal's payoff `(1 − α) R_a` is `≤ 0`. Attainment is implicit.

## Proposed Lean route

Let `S₁ := {payoff M (lw α) | α ≥ 0}` (the set of `ALG`) and `S₂ := {… | α ∈ [0,1]}`; write
`lw := linearWage M`. Show one value `p*` is the greatest element of both; then
`IsGreatest.csSup_eq` twice gives both conjuncts.

1. **Candidate.** `hM = ⟨hr, -, -, ⟨z, hz⟩⟩`; `Nonempty A := ⟨z⟩`. atlas
   `exists_optimal_bounded_share M` gives `α* ∈ [0,1]`, `a*` with `M.Selected (lw α*) a*` and
   `hmax : ∀ β ∈ [0,1], ∀ b, M.BestResponse (lw β) b → M.profit (lw β) b ≤ M.profit (lw α*) a*`.
2. `a*` participates: `M.participates_of_zero_cost (limitedLiability_linearWage M hα*.1 hr) hz _`,
   so `Implements M (lw α*) a*` and `p* := payoff M (lw α*) = M.profit (lw α*) a*` (`payoff_eq`).
3. **β ∈ [0,1].** `exists_implements ⟨z,hz⟩ (limitedLiability_linearWage …)` gives `b` implemented;
   `payoff M (lw β) = M.profit (lw β) b ≤ p*` by `hmax β hβ b hb.1.1`.
4. **β > 1.** `payoff M (lw β) ≤ 0`: by cases on an implemented `b` — `payoff_eq`,
   `profit_linearWage`: `(1 − β) R_b ≤ 0` since `R_b ≥ 0` (`expReward_nonneg`, see below); if none,
   `payoff_of_forall_not`. And `0 ≤ payoff M (lw 0) ≤ p*` (step 3 at `β = 0`; `payoff (lw 0) =
   R_b ≥ 0`). So every element of `S₁` is `≤ p*`.
5. `p* ∈ S₂ ⊆ S₁` (witness `α*`). Conclude `ALG M = p* = sSup S₂`; the second conjunct is
   `⟨α*, hα*, rfl-ish⟩` from `ALG M = p*`.

## Depends on
- Results: optionally `NoRejection` (else `exists_implements` directly)
- Definition.lean preliminaries: `exists_implements`, `payoff_eq`, `payoff_of_forall_not`,
  `profit_linearWage`
- atlas: `BinaryContracts.exists_optimal_bounded_share`, `limitedLiability_linearWage`,
  `Model.participates_of_zero_cost`, `Model.payment_nonneg`
- Mathlib: `IsGreatest.csSup_eq`

## Missing preliminaries

- `expReward_nonneg (hr : ∀ j, 0 ≤ M.reward j) (a : A) : 0 ≤ expReward M a`
  (proof: `M.payment_nonneg hr a`). Shared with Lemma 1 and many later results.

## Notes and risks

- Uses: nonnegative rewards (steps 2–4) and A3 (step 1 `Nonempty A`, steps 2–3 participation).
  A1, A2 unused.
- **A3-free variant (Theorem 5).** Step 2 breaks: `a*` may not be IR at `α*`, so `p*` need not be
  the payoff. Alternative route: the payoff of `lw β` is `(1 − β) R_{a(β)}` on the IR region and
  `0` before it; on each `S_a = {β | a(β) = a}` it is decreasing, so the max over `[0,1]` is
  `max(0, max_{a ∈ I_N} (1 − minShare a) R_a)`, attained by `minShare_mem` (see `Corollary1.md`),
  which only needs A1/A2 and the IR region being an up-set (first conjunct of `lemma1`).
- `exists_optimal_bounded_share` compares against every *best response* at every `β ∈ [0,1]`, which
  is exactly what step 3 needs.
- Difficulty: easy.
