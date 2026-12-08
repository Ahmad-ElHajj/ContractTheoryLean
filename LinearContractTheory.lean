module

/-
Root of the `LinearContractTheory` library.

Formalization of P. Dütting, T. Roughgarden and I. Talgam-Cohen, *Simple versus Optimal
Contracts* (EC 2019, arXiv:1808.03713), built on the finite hidden-action model of
facebookresearch/atlas-lean. See `../ContractTheoryLean/PRIOR_WORK.md` for what is reused from atlas-lean.

No project declarations yet: Stage A definitions are added only after author review.
For now this file re-exports the atlas-lean modules the project builds on, so that
`lake build` checks the dependency resolves and compiles.
-/

public import Domains.Economics.HiddenAction
public import Domains.Economics.ImplementableAction
public import Domains.Economics.MinimumAgencyPayment
public import Domains.Economics.BinaryContracts
