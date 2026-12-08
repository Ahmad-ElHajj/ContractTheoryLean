# LinearContractTheory

Lean 4 formalization of P. Dütting, T. Roughgarden and I. Talgam-Cohen, *Simple versus Optimal
Contracts* (EC 2019, [arXiv:1808.03713](https://arxiv.org/abs/1808.03713)).

- **Stage A** (done): the classical hidden-action model and DRT's auxiliary definitions.
- **Stage B** (done): DRT's claims (§§2–6, Appendices A–C), stated and **all proved**: 49 theorems, no `sorry`, axioms `propext`, `Classical.choice` and `Quot.sound` only.
- **Stage C**: curved contracts, which live in a separate project.

## Layout

| Path | Contents |
|---|---|
| `LinearContractTheory/Showcase.lean` | Self-contained statement of (almost) every DRT claim, with `sorry` proofs: the reference "challenge" file, audited against the paper. Its docstring lists conventions, departures from the paper's text, and exclusions. Not imported by the root (it defines the same names as `Definition.lean`). |
| `LinearContractTheory/Definition.lean` | The Showcase definitions, verbatim, plus proved preliminaries. |
| `LinearContractTheory/Prelims.lean` | Shared preliminary lemmas used by the proofs (payments, linear-contract implementation, envelope, invariance, FOSD/MLR, two-point laws). |
| `LinearContractTheory/Results/*.lean` | One file per DRT claim (44 files, 49 theorems), statements identical to the Showcase, all proved. Reusable helpers live in a namespace named after the file (e.g. `Theorem3.ladderModel`, `Theorem4.welfare_sub_le_chainShare`, `Corollary1.minShare_mem`). |
| `blueprint/*.md` | One proof plan per result file, written before the proofs. The final proofs sometimes take a different route; the Lean files are authoritative. |
| `PAPER_ERRATA.md` | Where DRT's text is wrong or imprecise, with counterexamples, and what the Lean statements say instead. |
| `scripts/check_showcase_sync.py` | Checks that `Definition.lean` and `Results/` state exactly what `Showcase.lean` states (verbatim definitions; identical `pp.all` elaboration of every statement). |
| `vendor/atlas-lean/` | 8 files copied unchanged from facebookresearch/atlas-lean @ `0be3f06`. See `VENDOR.md`. |

## Build

- Toolchain: `leanprover/lean4:v4.36.0`.
- Mathlib: `v4.36.0`, the same commit as atlas-lean (`fc4f59e`).

```sh
lake exe cache get   # prebuilt Mathlib (already done by `lake update`)
lake build
```

## Checking

```sh
lake build                              # builds everything; only Showcase.lean reports `sorry`
python3 scripts/check_showcase_sync.py  # Results/ state exactly what Showcase states
```

`Showcase.lean` keeps its `sorry`s on purpose: it is the frozen statement reference.

## Reused from atlas-lean

Every result below depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Content |
|---|---|
| `Domains.Economics.HiddenAction.Model` | The model: `law`, `cost`, `reward` |
| `Model.payment`, `agentUtility`, `profit`, `BestResponse`, `Selected`, `LimitedLiability`, `Participates` | Basic quantities and predicates |
| `Model.weaklyImplementable_iff_no_cheaperRivalMixture` | DRT App. A.2, Prop. 2 |
| `Model.exists_optimal_contract` | DRT App. A, LP (11): an optimal contract (OPT) exists |
| `BinaryContracts.linearWage`, `exists_optimal_bounded_share` | Linear contracts: an optimal α ∈ [0,1] (LIN) exists |
