module

/-
Root of the `CurvedContracts` library (Stage C: curved contracts).

`Definition.lean` holds the definitions of `Showcase.lean`, verbatim; `Results/` states its claims,
one file per main.tex item or ported DRT row, each claim with its verdict. `DefinitionTests.lean`
pins down the definitions.

`Showcase.lean` is the frozen, self-contained statement of all claims and is deliberately not
imported here: it defines the same names as `Definition.lean` and `Results/`. It is still built by
`lake build`. `scripts/check_showcase_sync.py` checks that the two agree.
-/

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.DefinitionTests
public import CurvedContracts.Results.Sandwich
public import CurvedContracts.Results.PropPhi
public import CurvedContracts.Results.RemReadings
public import CurvedContracts.Results.PropLimits
public import CurvedContracts.Results.PropSmallM
public import CurvedContracts.Results.PropExpost
public import CurvedContracts.Results.PropLaplace
public import CurvedContracts.Results.RemCertaintyEquiv
public import CurvedContracts.Results.PropOrders
public import CurvedContracts.Results.PropExtreme
public import CurvedContracts.Results.PropNoise
public import CurvedContracts.Results.Sec4Reduction
public import CurvedContracts.Results.PropCarry
public import CurvedContracts.Results.PropBreaks
public import CurvedContracts.Results.PropJoint
public import CurvedContracts.Results.ThmFinite
public import CurvedContracts.Results.ThmDet
public import CurvedContracts.Results.TpExamples
public import CurvedContracts.Results.ThmTp3
public import CurvedContracts.Results.ExDisconnected
public import CurvedContracts.Results.CorEqualMeans
public import CurvedContracts.Results.CorNever
public import CurvedContracts.Results.RemCurvedVsGeneral
public import CurvedContracts.Results.EqPayment
public import CurvedContracts.Results.PropElasticity
public import CurvedContracts.Results.CorLocal
public import CurvedContracts.Results.ThmMlrp
public import CurvedContracts.Results.CorCandidates
public import CurvedContracts.Results.CorTwo
public import CurvedContracts.Results.PropUsc
public import CurvedContracts.Results.ThmGaps
public import CurvedContracts.Results.RemSmallMLoss
public import CurvedContracts.Results.ExConvex
public import CurvedContracts.Results.ExConcave
public import CurvedContracts.Results.ExNonmono
public import CurvedContracts.Results.PortObservation1
public import CurvedContracts.Results.PortLinearShareWlog
public import CurvedContracts.Results.PortObservation2
public import CurvedContracts.Results.PortObservation3Example
public import CurvedContracts.Results.PortLinImplEnum
public import CurvedContracts.Results.PortLemma1
public import CurvedContracts.Results.PortLemma2
public import CurvedContracts.Results.PortCorollary1
public import CurvedContracts.Results.PortCorollary2
public import CurvedContracts.Results.PortCorollary3
public import CurvedContracts.Results.PortCorollary4
public import CurvedContracts.Results.PortObservation5
public import CurvedContracts.Results.PortLemma3
public import CurvedContracts.Results.PortCorollary5
public import CurvedContracts.Results.PortOptimalLinearExists
public import CurvedContracts.Results.PortTheorem1
public import CurvedContracts.Results.PortObservation6
public import CurvedContracts.Results.PortLemma4
public import CurvedContracts.Results.PortLemma5
public import CurvedContracts.Results.PortTheorem2
public import CurvedContracts.Results.PortTheorem2Welfare
public import CurvedContracts.Results.PortTheorem3
public import CurvedContracts.Results.PortTheorem7
public import CurvedContracts.Results.MlrpGap
public import CurvedContracts.Results.PortTheorem4
public import CurvedContracts.Results.PortCorollary6
public import CurvedContracts.Results.PortTheorem5
public import CurvedContracts.Results.PortCorollary7
public import CurvedContracts.Results.PortExample2
public import CurvedContracts.Results.PortNoRejection
public import CurvedContracts.Results.PortOptimalContractExists
public import CurvedContracts.Results.PortProposition3
public import CurvedContracts.Results.PortProposition5
public import CurvedContracts.Results.PortLemma7
public import CurvedContracts.Results.PortProposition6
public import CurvedContracts.Results.PortProposition7
public import CurvedContracts.Results.PortProposition8
public import CurvedContracts.Results.PortExample1
public import CurvedContracts.Results.PortObservation3
public import CurvedContracts.Results.PortTheorem6
