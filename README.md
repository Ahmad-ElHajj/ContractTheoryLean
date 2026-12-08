# LinearContractTheory

Lean 4 formalization of P. Dütting, T. Roughgarden and I. Talgam-Cohen, *Simple versus Optimal
Contracts* (EC 2019, [arXiv:1808.03713](https://arxiv.org/abs/1808.03713)).

- **Stage A** (done): the classical hidden-action model and DRT's auxiliary definitions.
- **Stage B** (current): DRT's linear-contract results (Theorems 1–3).
- **Stage C**: curved contracts, which live in a separate project.

## Layout

| Path | Contents |
|---|---|
| `LinearContractTheory.lean` | Library root: re-exports atlas, `Definition` and the theorem files. |
| `LinearContractTheory/Showcase.lean` | Self-contained statement of the main theorems (the reference "challenge" file). Not imported by the root, since it defines the same names as `Definition.lean`. |
| `LinearContractTheory/Definition.lean` | The Showcase definitions (verbatim) plus proved preliminaries. |
| `LinearContractTheory/Theorem{1,2,3}.lean` | One file per DRT theorem, statements identical to the Showcase, proofs `sorry`. |
| `blueprint/Theorem{1,2,3}.md` | Proof plans from Mathlib/atlas to each theorem, listing missing preliminaries. |
| `vendor/atlas-lean/` | 8 files copied unchanged from facebookresearch/atlas-lean @ `0be3f06`. See `VENDOR.md`. |

## Build

- Toolchain: `leanprover/lean4:v4.36.0`.
- Mathlib: `v4.36.0`, the same commit as atlas-lean (`fc4f59e`).

```sh
lake exe cache get   # prebuilt Mathlib (already done by `lake update`)
lake build
```

## Reused from atlas-lean

Every result below depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Content |
|---|---|
| `Domains.Economics.HiddenAction.Model` | The model: `law`, `cost`, `reward` |
| `Model.payment`, `agentUtility`, `profit`, `BestResponse`, `Selected`, `LimitedLiability`, `Participates` | Basic quantities and predicates |
| `Model.weaklyImplementable_iff_no_cheaperRivalMixture` | DRT App. A.2, Prop. 2 |
| `Model.exists_optimal_contract` | DRT App. A, LP (11): an optimal contract (OPT) exists |
| `BinaryContracts.linearWage`, `exists_optimal_bounded_share` | Linear contracts: an optimal α ∈ [0,1] (LIN) exists |
