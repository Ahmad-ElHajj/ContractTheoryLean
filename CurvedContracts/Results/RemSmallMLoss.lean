/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Remark 32, last sentence: no loss with few outcomes (§7)

Source: main.tex §7, Remark 32, last sentence.
Blueprint: `blueprint/curved/RemSmallMLoss.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `rem_small_m_loss`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Remark 32, last sentence.** "By Proposition 5, with `m ≤ 3` outcomes and a zero
reward, curved contracts can only lose to contracts that are non-monotone or pay at the zero
outcome": in a setting with at most `3` outcomes, distinct rewards (Prop 5's standing assumption)
and a zero reward, every limited-liability contract that is monotone in the reward and pays `0` at
the zero-reward outcome earns at most `CUR`.

"Lose" compares payoffs with `CUR`, the supremum over curved contracts (ties go to the principal,
`payoff`). By Prop 5(a), (c) such a contract is curved, or (for `m = 3`) on the boundary
`t_2 = 0` or `t_2 = t_3` of the curved family, a limit of curved contracts only. `payoff` is only
upper semicontinuous, so the boundary case does not follow from the limit alone; it needs a
perturbation into the curved family that keeps the implemented action. The principal's tie-break
provides one (argument checked independently by auditors B, D and E in audit round 2, with
numerics on tens of thousands of boundary contracts with engineered ties: if no inward direction
keeps the
implemented action `i` a best response, a Motzkin argument gives a mixture of `i`'s tied rivals
with the same cost and payment on the boundary but a strictly higher expected reward, which
contradicts the principal's choice of `i`). -/
def rem_small_m_loss : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    Fintype.card O ≤ 3 → Function.Injective M.reward → (∃ j, M.reward j = 0) →
      ∀ t : O → ℝ, Model.LimitedLiability t → IsRewardMonotone M.reward t →
        (∀ j, M.reward j = 0 → t j = 0) → payoff M t ≤ CUR M

theorem rem_small_m_loss_verdict : rem_small_m_loss := by
  sorry

end CurvedContracts
