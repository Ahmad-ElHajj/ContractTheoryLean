/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 5: the optimal contract with two actions (App. C)

Blueprint: `blueprint/Proposition5.md`.
The statement is identical to `proposition5` in `Showcase.lean`.

## Proof

DRT's Lemma 6 is bypassed. The outcome `j` maximizes `F₁(j) / (F₀(j) + F₁(j))` among the outcomes
with `F₀(j) < F₁(j)` (one exists because the optimal contract is IC); this is a genuine maximizer
of the likelihood ratio, unlike an outcome with `F₀(j) = F₁(j) = 0`, which satisfies the
cross-multiplied condition but gives the zero contract. A one-constraint dual certificate
(`weights_mul_payment_le`) shows that the top-only contract at `j` pays at most what any IC
contract pays. Both actions tie under it, and the tie-break selects action `1` because
`R₀ ≤ OPT ≤ welfare 1`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section Helpers

variable {A O : Type*} [Fintype O]

/-- The expected payment of the contract paying `v` only at outcome `j`. -/
private theorem payment_single [DecidableEq O] (M : Model A O) (j : O) (v : ℝ) (a : A) :
    M.payment (Pi.single j v) a = (M.law a).weights j * v := by
  simp [Model.payment, expectedUtility, Pi.single_apply]

/-- The one-constraint dual certificate (see `Lemma7.weights_mul_payment_le`). -/
private theorem weights_mul_payment_le {M : Model A O} {t : O → ℝ}
    (ht : Model.LimitedLiability t) {a b : A} {k : O}
    (hk : ∀ j, (M.law a).weights j * (M.law b).weights k ≤
      (M.law a).weights k * (M.law b).weights j) :
    (M.law b).weights k * M.payment t a ≤ (M.law a).weights k * M.payment t b := by
  simp only [Model.payment, expectedUtility, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (M.law b).weights k * ((M.law a).weights j * t j)
      = ((M.law a).weights j * (M.law b).weights k) * t j := by ring
    _ ≤ ((M.law a).weights k * (M.law b).weights j) * t j :=
        mul_le_mul_of_nonneg_right (hk j) (ht j)
    _ = (M.law a).weights k * ((M.law b).weights j * t j) := by ring

end Helpers

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

open Classical in
/-- **Proposition 5.** With `n = 2` actions, if an optimal contract implements the costly action
`a₂` rather than the zero-cost `a₁`, then the contract paying `c₂ / (F_{2,j} − F_{1,j})` only for
an outcome `j` maximizing the likelihood ratio `F_{2,j} / F_{1,j}` is optimal. -/
theorem proposition5 (M : Model (Fin 2) O) (hM : IsSetting M) (h₀ : M.cost 0 = 0)
    (hopt : ∃ t, IsOptimalContract M t ∧ Implements M t 1) :
    ∃ j, (∀ j', (M.law 1).weights j' * (M.law 0).weights j ≤
        (M.law 1).weights j * (M.law 0).weights j') ∧
      IsOptimalContract M (Pi.single j (M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j))) ∧
      Implements M (Pi.single j (M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j))) 1 := by
  obtain ⟨-, ⟨hRinj, hRc⟩, -, -⟩ := hM
  obtain ⟨t, ht, hta⟩ := hopt
  -- `c₁ > 0`: by A1 only one action has cost `0`.
  have hc : 0 < M.cost 1 := by
    rcases (M.cost_nonneg 1).eq_or_lt with h | h
    · exfalso
      have h01 : M.cost 0 = M.cost 1 := h₀.trans h
      rcases lt_trichotomy (expReward M 0) (expReward M 1) with hR | hR | hR
      · exact absurd (hRc 0 1 hR) (by rw [h01]; exact lt_irrefl _)
      · exact absurd (hRinj hR) (by decide)
      · exact absurd (hRc 1 0 hR) (by rw [h01]; exact lt_irrefl _)
    · exact h
  -- IC of `t` against action `0`.
  have hIC : M.payment t 0 + M.cost 1 ≤ M.payment t 1 := by
    have := hta.1.1 0
    simp only [Model.agentUtility, h₀] at this
    linarith
  -- Some outcome favours action `1`.
  have hk : ∃ k, (M.law 0).weights k < (M.law 1).weights k := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have : M.payment t 1 ≤ M.payment t 0 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcon k) (ht.1 k)
    linarith
  obtain ⟨k, hk⟩ := hk
  -- `j` maximizes `F₁ / (F₀ + F₁)` among the outcomes favouring action `1`.
  obtain ⟨j, hjT, hjmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun k => (M.law 0).weights k < (M.law 1).weights k)
    (fun k => (M.law 1).weights k / ((M.law 0).weights k + (M.law 1).weights k))
    ⟨k, by simp [hk]⟩
  have hj : (M.law 0).weights j < (M.law 1).weights j := by simpa using hjT
  have h0j := (M.law 0).weights_nonneg j
  have hmax : ∀ j', (M.law 1).weights j' * (M.law 0).weights j ≤
      (M.law 1).weights j * (M.law 0).weights j' := by
    intro j'
    have h0j' := (M.law 0).weights_nonneg j'
    by_cases hj' : (M.law 0).weights j' < (M.law 1).weights j'
    · have hg := hjmax j' (by simp [hj'])
      have hp' : 0 < (M.law 0).weights j' + (M.law 1).weights j' := by linarith
      have hp : 0 < (M.law 0).weights j + (M.law 1).weights j := by linarith
      rw [div_le_div_iff₀ hp' hp] at hg
      linarith
    · rw [not_lt] at hj'
      have h1 := mul_le_mul_of_nonneg_right hj' h0j
      have h2 := mul_le_mul_of_nonneg_left hj.le h0j'
      linarith
  refine ⟨j, hmax, ?_⟩
  -- The top-only contract `t* = v · 1_j`.
  have hΔ : 0 < (M.law 1).weights j - (M.law 0).weights j := sub_pos.2 hj
  set v := M.cost 1 / ((M.law 1).weights j - (M.law 0).weights j) with hv_def
  have hv : 0 ≤ v := div_nonneg hc.le hΔ.le
  have hvΔ : ((M.law 1).weights j - (M.law 0).weights j) * v = M.cost 1 := by
    rw [hv_def]
    field_simp
  have hLL : Model.LimitedLiability (Pi.single j v) := fun o => by
    by_cases ho : o = j
    · subst ho
      simp [hv]
    · simp [ho]
  -- Both actions give the agent `F₀(j) v`.
  have hU : ∀ b, M.agentUtility (Pi.single j v) b = (M.law 0).weights j * v := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [Model.agentUtility, payment_single, h₀, sub_zero]
    · rw [Model.agentUtility, payment_single]
      linarith
  have hBR : ∀ b, M.BestResponse (Pi.single j v) b := fun b b' => by rw [hU, hU]
  -- `R₀ ≤ welfare 1`, from the optimality of `t`.
  have hpay0 : ∀ b, M.payment 0 b = 0 := fun b => by simp [Model.payment, expectedUtility]
  have himpl0 : Implements M 0 0 := by
    refine ⟨⟨fun b => ?_, Fin.forall_fin_two.2 ⟨fun _ => le_rfl, fun h1 => ?_⟩⟩, ?_⟩
    · simp only [Model.agentUtility, hpay0, h₀]
      linarith [M.cost_nonneg b]
    · have := h1 0
      simp only [Model.agentUtility, hpay0, h₀] at this
      linarith
    · simp [Model.Participates, Model.agentUtility, hpay0, h₀]
  have hR : expReward M 0 ≤ expReward M 1 - M.cost 1 := by
    have h1 : payoff M 0 ≤ OPT M := isLUB_OPT.1 ⟨0, fun _ => le_rfl, rfl⟩
    rw [payoff_eq himpl0, Model.profit, hpay0, sub_zero] at h1
    have h2 : OPT M ≤ welfare M 1 := by
      rw [← ht.2, payoff_eq hta]
      exact profit_le_welfare hta
    rw [welfare] at h2
    exact h1.trans h2
  have himpl : Implements M (Pi.single j v) 1 := by
    refine ⟨⟨hBR 1, Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => le_rfl⟩⟩, ?_⟩
    · simp only [Model.profit, payment_single]
      simp only [expReward] at hR
      linarith
    · simp only [Model.Participates, hU]
      exact mul_nonneg h0j hv
  refine ⟨⟨hLL, le_antisymm (isLUB_OPT.1 ⟨_, hLL, rfl⟩) ?_⟩, himpl⟩
  -- Optimality: the certificate at `j` bounds every IC payment.
  have h5 := weights_mul_payment_le (M := M) ht.1 (a := 1) (b := 0) hmax
  have key : ((M.law 1).weights j - (M.law 0).weights j) * ((M.law 1).weights j * v) ≤
      ((M.law 1).weights j - (M.law 0).weights j) * M.payment t 1 := by
    calc ((M.law 1).weights j - (M.law 0).weights j) * ((M.law 1).weights j * v)
        = (M.law 1).weights j * (((M.law 1).weights j - (M.law 0).weights j) * v) := by ring
      _ = (M.law 1).weights j * M.cost 1 := by rw [hvΔ]
      _ ≤ ((M.law 1).weights j - (M.law 0).weights j) * M.payment t 1 := by
        have := mul_le_mul_of_nonneg_left hIC ((M.law 1).weights_nonneg j)
        linarith
  have hle := le_of_mul_le_mul_left key hΔ
  rw [← ht.2, payoff_eq hta, payoff_eq himpl, Model.profit, Model.profit, payment_single]
  linarith

end

end LinearContractTheory
