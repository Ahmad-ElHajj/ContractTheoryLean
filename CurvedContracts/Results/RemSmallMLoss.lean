/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction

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

namespace RemSmallMLoss

/-- **Prop 5(a)–(c), the direction used here.** With at most `3` outcomes, distinct nonnegative
rewards and a zero reward, a contract that pays `0` at the zero reward, a positive amount at every
positive reward, and is strictly monotone in the reward is a curved contract. (At most two rewards
are positive; with two, the curvature comes from the IVT on the ratio `φ_λ(x_p)/φ_λ(x_q)`.) -/
theorem exists_curved {O : Type*} [Fintype O] (x : O → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hcard : Fintype.card O ≤ 3) (hinj : Function.Injective x) (hz : ∃ j, x j = 0)
    {s : O → ℝ} (h0 : ∀ j, x j = 0 → s j = 0) (hpos : ∀ j, 0 < x j → 0 < s j)
    (hlt : ∀ j j', x j < x j' → s j < s j') :
    ∃ α lam : ℝ, 0 ≤ α ∧ s = fun j => α * curvedTransform lam (x j) := by
  classical
  obtain ⟨z, hz⟩ := hz
  by_cases hAB : ∃ p q, 0 < x p ∧ x p < x q
  · obtain ⟨p, q, hp, hpq⟩ := hAB
    have hq : 0 < x q := hp.trans hpq
    -- every positive reward is `x p` or `x q`: otherwise there would be four outcomes
    have hpq2 : ∀ j, 0 < x j → j = p ∨ j = q := by
      intro j hj
      by_contra hne
      push Not at hne
      have hzp : z ≠ p := fun h => by rw [h] at hz; linarith
      have hzq : z ≠ q := fun h => by rw [h] at hz; linarith
      have hzj : z ≠ j := fun h => by rw [h] at hz; linarith
      have hpq' : p ≠ q := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
      have h4 : ({z, p, q, j} : Finset O).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hne.2.symm
        · simp [hpq', hne.1.symm]
        · simp [hzp, hzq, hzj]
      have := Finset.card_le_univ ({z, p, q, j} : Finset O)
      omega
    have hsp := hpos p hp
    have hsq := hpos q hq
    obtain ⟨lam, hlam⟩ := exists_curvedTransform_ratio hp hpq (div_pos hsp hsq)
      ((div_lt_one hsq).2 (hlt p q hpq))
    have hφq : 0 < curvedTransform lam (x q) := curvedTransform_pos hq
    refine ⟨s q / curvedTransform lam (x q), lam, div_nonneg hsq.le hφq.le, funext fun j => ?_⟩
    rcases (hx j).eq_or_lt with hj | hj
    · rw [← hj, curvedTransform_zero_right, mul_zero]
      exact h0 j hj.symm
    · rcases hpq2 j hj with rfl | rfl
      · rw [div_eq_div_iff hφq.ne' hsq.ne'] at hlam
        field_simp
        linarith
      · field_simp
  · push Not at hAB
    by_cases hP : ∃ p, 0 < x p
    · obtain ⟨p, hp⟩ := hP
      refine ⟨s p / x p, 0, div_nonneg (hpos p hp).le hp.le, funext fun j => ?_⟩
      rw [curvedTransform_zero_left]
      rcases (hx j).eq_or_lt with hj | hj
      · rw [← hj, mul_zero]
        exact h0 j hj.symm
      · obtain rfl : j = p := hinj (le_antisymm (hAB p j hp) (hAB j p hj))
        field_simp
    · push Not at hP
      refine ⟨0, 0, le_rfl, funext fun j => ?_⟩
      rw [zero_mul]
      exact h0 j (le_antisymm (hP j) (hx j))

end RemSmallMLoss

open RemSmallMLoss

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
  intro A O _ _ M hM hcard hinj hz t hLL hmono h0
  refine payoff_le_CUR_of_shrink M hM hLL fun ε hε => ?_
  obtain ⟨hε0, hε1⟩ := hε
  exact exists_curved M.reward hM.1 hcard hinj hz
    (fun j hj => by simp [hj, h0 j hj])
    (fun j hj => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hLL j])
    (fun j j' h => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hmono j j' h.le])

end CurvedContracts
