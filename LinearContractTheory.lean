module

/-
Root of the `LinearContractTheory` library.

Formalization of P. Dütting, T. Roughgarden and I. Talgam-Cohen, *Simple versus Optimal
Contracts* (EC 2019, arXiv:1808.03713), built on the finite hidden-action model of
facebookresearch/atlas-lean. See `../ContractTheoryLean/PRIOR_WORK.md` for what is reused from atlas-lean.

`Showcase.lean` is the self-contained statement of the main theorems and is deliberately not
imported here: it defines the same names as `Definition.lean`. It is still built by `lake build`.
-/

public import Domains.Economics.HiddenAction
public import Domains.Economics.ImplementableAction
public import Domains.Economics.MinimumAgencyPayment
public import Domains.Economics.BinaryContracts
public import LinearContractTheory.Definition
public import LinearContractTheory.Theorem1
public import LinearContractTheory.Theorem2
public import LinearContractTheory.Theorem3
