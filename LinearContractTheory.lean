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
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Proposition1
public import LinearContractTheory.Results.NoRejection
public import LinearContractTheory.Results.OptimalContract
public import LinearContractTheory.Results.Observation1
public import LinearContractTheory.Results.LinearShareWlog
public import LinearContractTheory.Results.Observation2
public import LinearContractTheory.Results.Observation3
public import LinearContractTheory.Results.LinImplEnum
public import LinearContractTheory.Results.Lemma1
public import LinearContractTheory.Results.Lemma2
public import LinearContractTheory.Results.Corollary1
public import LinearContractTheory.Results.Corollary2
public import LinearContractTheory.Results.Corollary3
public import LinearContractTheory.Results.Corollary4
public import LinearContractTheory.Results.Observation4
public import LinearContractTheory.Results.Observation5
public import LinearContractTheory.Results.Lemma3
public import LinearContractTheory.Results.Corollary5
public import LinearContractTheory.Results.Theorem1
public import LinearContractTheory.Results.Observation6
public import LinearContractTheory.Results.Lemma4
public import LinearContractTheory.Results.Lemma5
public import LinearContractTheory.Results.Theorem2
public import LinearContractTheory.Results.Theorem3
public import LinearContractTheory.Results.Theorem7
public import LinearContractTheory.Results.Theorem4
public import LinearContractTheory.Results.Corollary6
public import LinearContractTheory.Results.Theorem5
public import LinearContractTheory.Results.Corollary7
public import LinearContractTheory.Results.Theorem6
public import LinearContractTheory.Results.Proposition2
public import LinearContractTheory.Results.Proposition3
public import LinearContractTheory.Results.Lemma6
public import LinearContractTheory.Results.Example3
public import LinearContractTheory.Results.Example4
public import LinearContractTheory.Results.Example5
public import LinearContractTheory.Results.Example6
public import LinearContractTheory.Results.Proposition5
public import LinearContractTheory.Results.Lemma7
public import LinearContractTheory.Results.Proposition6
public import LinearContractTheory.Results.Proposition7
public import LinearContractTheory.Results.Proposition8
public import LinearContractTheory.Results.Example1
public import LinearContractTheory.Results.Example2
