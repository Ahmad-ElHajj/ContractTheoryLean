/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Results.Lemma7

/-!
# DRT Proposition 6: MLRP and CDFP give a top-only optimal contract (App. C)

Blueprint: `blueprint/Proposition6.md`.
The statement is identical to `proposition6` in `Showcase.lean`.

## Proof

DRT apply Lemma 7 to the sub-model of actions of cost at most `c_a`; that sub-model can violate
A2 and reachability. We use the weak Lemma 7 `Lemma7.exists_topOnly_lowerIC` instead, which only
needs IC against lower-cost rivals. It gives a top-only contract `t'` that is IC against every
lower-cost rival, pays at most what `t` pays at `a`, and makes some lower-cost rival `b*` tie with
`a`. CDFP, applied to `a` as a mixture of `b*` and a higher-cost action `b`, then shows directly
(not by contradiction) that `b` is no better than `a` for the agent. Reachability gives
`F_a(top) > 0` through MLRP (for lower-cost reaching actions) or CDFP (for higher-cost ones).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

open Lemma7

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]
variable [LinearOrder O] (M : Model A O)

/-- **Proposition 6.** Under MLRP, if some action satisfying CDFP is implemented by an optimal
contract, there is an optimal contract paying only for the highest outcome. -/
theorem proposition6 (hM : IsOrderedSetting M) (hmlrp : MLRP M)
    (hcdfp : ∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  obtain ⟨⟨-, hA1, -, z, hz⟩, -, hreach⟩ := hM
  have hzc : HasZeroCostAction M.cost := ⟨z, hz⟩
  obtain ⟨a, t, hcd, ht, hta⟩ := hcdfp
  have hinj := cost_injective hA1
  -- A limited-liability contract under which `a` is a best response, paying at most `P_a(t)` at
  -- `a`, is optimal.
  have hfinish : ∀ t', Model.LimitedLiability t' → M.BestResponse t' a →
      M.payment t' a ≤ M.payment t a → IsOptimalContract M t' := by
    intro t' ht' hbr hpay
    refine ⟨ht', le_antisymm (isLUB_OPT.1 ⟨t', ht', rfl⟩) ?_⟩
    rw [← ht.2, payoff_eq hta]
    calc M.profit t a ≤ M.profit t' a := by simp only [Model.profit]; linarith
      _ ≤ payoff M t' := profit_le_payoff hzc ht' hbr
  have hpay0 : ∀ b, M.payment 0 b = 0 := fun b => by simp [Model.payment, expectedUtility]
  rcases (M.cost_nonneg a).eq_or_lt with hca | hca
  · -- `c_a = 0`: the zero contract.
    refine ⟨0, hfinish 0 (fun _ => le_rfl) (fun b => ?_) ?_, fun o ho => absurd rfl ho⟩
    · simp only [Model.agentUtility, hpay0, ← hca]
      linarith [M.cost_nonneg b]
    · rw [hpay0]
      exact M.payment_nonneg ht.1 a
  -- `c_a > 0`. Fix a top outcome `k`.
  have hO : Nonempty O := (M.law a).nonempty
  obtain ⟨k, hk⟩ := Finite.exists_max (id : O → O)
  have hk' : IsTop k := hk
  -- Reachability: `a` puts positive mass on the top outcome.
  have hFa : 0 < (M.law a).weights k := by
    obtain ⟨a', ha'⟩ := hreach k
    rcases lt_trichotomy (M.cost a') (M.cost a) with h | h | h
    · exact weights_top_pos (hmlrp a' a h) hk' ha'
    · exact hinj h ▸ ha'
    · -- `c_a` is a mixture of `c_z = 0` and `c_{a'}`; CDFP compares the top masses.
      have hca' : 0 < M.cost a' := hca.trans h
      have hq0 : 0 < M.cost a / M.cost a' := div_pos hca hca'
      have hq1 : M.cost a / M.cost a' < 1 := (div_lt_one hca').2 h
      have hθ : 1 - M.cost a / M.cost a' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hc : M.cost a = (1 - M.cost a / M.cost a') * M.cost z +
          (1 - (1 - M.cost a / M.cost a')) * M.cost a' := by
        rw [hz]
        field_simp
        ring
      have hd := le_of_firstOrderDominates_top (hcd z a' _ hθ hc) hk'
      have h1 := mul_pos hq0 ha'
      have h2 := mul_nonneg hθ.1 ((M.law z).weights_nonneg k)
      simp only [sub_sub_cancel] at hd
      linarith
  -- The weak Lemma 7 gives the top-only contract `Pi.single k v`.
  obtain ⟨v, hv, hriv, hmin, htie⟩ := exists_topOnly_lowerIC hk' (fun b hb => hmlrp b a hb)
    (fun _ => hFa) ⟨t, ht.1, fun b _ => hta.1.1 b⟩
  have hzl : M.cost z < M.cost a := hz ▸ hca
  obtain ⟨bs, hbs, hbstie⟩ := htie z hzl
  have hU : ∀ b, M.agentUtility (Pi.single k v) b = (M.law b).weights k * v - M.cost b :=
    fun b => by rw [Model.agentUtility, payment_single]
  have hLL : Model.LimitedLiability (Pi.single k v) := fun o => by
    by_cases ho : o = k
    · subst ho
      simp [hv]
    · simp [ho]
  -- `a` is a best response to the top-only contract.
  have hBR : M.BestResponse (Pi.single k v) a := by
    intro b
    rcases lt_trichotomy (M.cost b) (M.cost a) with h | h | h
    · exact hriv b h
    · rw [hinj h]
    · -- `c_a = θ c_{b*} + (1 − θ) c_b`, and CDFP compares the top masses.
      have hden : 0 < M.cost b - M.cost bs := by linarith
      set θ := (M.cost b - M.cost a) / (M.cost b - M.cost bs) with hθ_def
      have hθ0 : 0 < θ := div_pos (by linarith) hden
      have hθ1 : θ < 1 := (div_lt_one hden).2 (by linarith)
      have hθc : θ * (M.cost b - M.cost bs) = M.cost b - M.cost a :=
        div_mul_cancel₀ _ hden.ne'
      have hc : M.cost a = θ * M.cost bs + (1 - θ) * M.cost b := by linarith
      have hd := le_of_firstOrderDominates_top (hcd bs b θ ⟨hθ0.le, hθ1.le⟩ hc) hk'
      have hdv := mul_le_mul_of_nonneg_right hd hv
      rw [hU, hU] at hbstie
      have htθ : θ * ((M.law bs).weights k * v - M.cost bs) =
          θ * ((M.law a).weights k * v - M.cost a) := by rw [hbstie]
      have key : (1 - θ) * ((M.law b).weights k * v - M.cost b) ≤
          (1 - θ) * ((M.law a).weights k * v - M.cost a) := by
        linarith
      rw [hU, hU]
      exact le_of_mul_le_mul_left key (by linarith)
  refine ⟨Pi.single k v, hfinish _ hLL hBR ?_, fun o ho => ?_⟩
  · rw [payment_single]
    exact hmin t ht.1 fun b _ => hta.1.1 b
  · by_cases h : o = k
    · rw [h]
      exact hk'
    · exact absurd (by simp [h]) ho

end

end LinearContractTheory
