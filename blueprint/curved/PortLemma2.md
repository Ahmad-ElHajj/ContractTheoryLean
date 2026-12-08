# Blueprint: `PortLemma2` (port of DRT Lemma 2, and the welfare tie-break variant)

Lean file: `CurvedContracts/Results/PortLemma2.lean`. Source: DRT Lemma 2; PORTING #13 (G1),
orchestrator decision 3. The variant `port_lemma2_welfare` comes from fix pass 2 (auditor D round 1
S3; C3 decision). Stage B original: `lemma2` in `LinearContractTheory/Results/Lemma2.lean`.

**Import constraint.** `CurvedContracts/DefinitionTests.lean` imports
`CurvedContracts.Results.PortLemma2`, so **this file cannot import DefinitionTests**. Every lemma
it needs must come from `CurvedContracts.Definition`, from the Stage B library, or from a new
shared module that does not import DefinitionTests: the proposed `CurvedContracts/Prelims.lean`
and the `wModel` witness module.

## `port_lemma2`

### Statement

For `α ∈ [0, 1]`, the curved contract `(α, λ)` implements `a` iff `a` is on the upper envelope
of the lines `αΦ_b(λ) − c_b`, with ties going to the highest slope `Φ`.

```lean
def port_lemma2 : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ a : A,
      (Implements M (curvedWage M α lam) a ↔ OnUpperEnvelope (expTransfer M lam) M.cost α a)
```

### Expected verdict: **false**

The sources:
- `-- EXPECTED FALSE` comment: witness W, `α* = 3 ln 2/13`.
- PORTING #13: likely false.
- Auditor C, round 1: **F**, W exact.
- **Already machine-checked:** `CurvedContracts/DefinitionTests.lean`, `example : ¬ port_lemma2` (end of file). Its witness is main.tex Example 35 (`convexModel`) at `λ = log 4`, `α = log 4/40`, action `1`:
  - the three lines tie at `3/40`;
  - the welfare tie-break picks action 1 (welfare `1.7`), which is implemented;
  - the slope tie-break picks action 2.

All sources agree.

**Mechanism.** At an agent tie the principal maximizes `R − αΦ`, which equals welfare minus the
common utility. So it picks the highest **welfare**, while `OnUpperEnvelope` picks the highest
**slope** (PORTING §1.4 item 3).

### Refutation, two options

**Option 1 (recommended): witness W′.** This is `wModel 1 (3/2)`, shared with `PortObservation2`
and `PortCorollary1` (data in `PortObservation2.md`). Take `λ = L = ln 2` and `α' = 2L/13`.
1. Check `α' ∈ [0, 1]`: `2L/13 ≤ 1`.
2. `Implements M (cw α' L) 0` holds. This is `himp 0` in `audit/lean/C_C_RefuteWp.lean`:
   - utilities `(2/13, 2/13, −11/26)`;
   - profits `11/13` for both actions 0 and 1;
   - IR holds.
3. `¬ OnUpperEnvelope Φ c α' 0`. Action 1 ties action 0 (`2/13 = 2/13`), so the tie clause would give `Φ_1 ≤ Φ_0`. But `Φ_1 = (15/2)/L > Φ_0 = 1/L`.
4. Apply the claim: `(h M hW' L α' hα' 0).1 himp0` contradicts step 3.

All hypotheses of the claim are checked: `IsSetting W′` (`WpM_setting` in the auditor file), and `α' ∈ [0, 1]`.

**Option 2: Example 35.**
1. Move the `convexModel` block out of DefinitionTests (lines ≈676–812 and 1212–1270) into a module that DefinitionTests and PortLemma2 can both import, for example `CurvedContracts/Witnesses/ConvexModel.lean`.
2. Paste the DefinitionTests `example : ¬ port_lemma2`. It uses:
   - `isSetting_convexModel`;
   - `implements_convexModel_log4`, which needs `implements_curvedWage_iff_onUpperEnvelopeWelfare`;
   - `onUpperEnvelope_convexModel_log4`.

Option 1 avoids moving code, but the witness must still live outside DefinitionTests.

## `port_lemma2_welfare`

### Statement

The same as `port_lemma2`, but ties on the envelope go to the highest welfare `R_b − c_b`, via
`OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a`. This is exactly the
principal's tie-break of `Implements`.

```lean
def port_lemma2_welfare : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ a : A,
      (Implements M (curvedWage M α lam) a ↔
        OnUpperEnvelopeWelfare (expTransfer M lam) (expReward M) M.cost α a)
```

### Expected verdict: **true**

The sources:
- file docstring: true;
- auditors A and C, round 2: proved in Lean for every `α` and every model;
- DefinitionTests: `example : port_lemma2_welfare` and the general `implements_curvedWage_iff_onUpperEnvelopeWelfare`;
- `audit/lean/C_C2_Lemma2Welfare.lean`: `AuditC2.port_lemma2_welfare_true`.

All sources agree.

### Proof

Unfold `Implements = Selected ∧ Participates 0`, `Selected = BestResponse ∧ (∀ j BR, profit j ≤ profit a)`,
`agentUtility = αΦ − c` and `profit = R − αΦ`.
- **IR** is the first conjunct, `0 ≤ αΦ_a − c_a`.
- **Best response** is the second conjunct.
- **Ties.** For a tied `j`, write `αΦ_j − c_j = αΦ_a − c_a`. Then `R_j − αΦ_j ≤ R_a − αΦ_a` iff `R_j − c_j ≤ R_a − c_a`, by adding the tie equation (`linarith`).

Neither `IsSetting` nor `α ∈ [0, 1]` is used.

**Transformed-model reuse.** Stage B `lemma2` on `G_λ` gives `Implements G_λ (lw α) ↔ OnUpperEnvelope Φ c α`. Both sides use `G_λ`'s tie-break (highest `Φ`), and it needs A2 on `G_λ`. Neither is what this claim says, so it is not reused. The direct unfolding proof is 15 lines.

### Lean route (compiled ✓: DefinitionTests and the auditor file)

Copy the proof of `CurvedContracts.DefinitionTests.implements_curvedWage_iff_onUpperEnvelopeWelfare`
into the shared Prelims, since it cannot be imported from DefinitionTests here. Then:

```lean
theorem port_lemma2_welfare_verdict : port_lemma2_welfare :=
  fun M _ lam α _ a => implements_curvedWage_iff_onUpperEnvelopeWelfare M α lam a
```

The proof body is the one in `C_C2_Lemma2Welfare.lean`:
1. `simp only [Implements, Model.Selected, Model.BestResponse, Model.Participates, hu, hp, OnUpperEnvelopeWelfare]`;
2. two `rintro`s and `linarith`.

### Dependencies (file)

- Stage C claims: none.
- Must **not** import DefinitionTests.
- Needs `payment_curvedWage` / `agentUtility_curvedWage` / `profit_curvedWage` from the proposed Prelims; or inline them, as `C_C2_Lemma2Welfare.lean` does with its own `payment_curvedWage`.
- For the refutation: the shared `wModel` module (W′), or a moved `convexModel` module.

### Missing preliminaries

- `implements_curvedWage_iff_onUpperEnvelopeWelfare (M) (α lam) (a)` ✓. It exists in DefinitionTests; **move it to `CurvedContracts/Prelims.lean`**. `PortCorollary1` and other ports also use it to compute implemented actions on witnesses.
- `payment_curvedWage`, `agentUtility_curvedWage`, `profit_curvedWage` ✓ (move to Prelims).

### Difficulty

- `port_lemma2`: easy. Copy W′ facts from `C_C_RefuteWp.lean` and add the tie-clause contradiction, about 15 new lines.
- `port_lemma2_welfare`: easy (compiled).

Risk: only the import constraint above.
