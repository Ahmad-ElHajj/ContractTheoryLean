/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Results.PortLemma7
public import LinearContractTheory.Results.Example2
public import LinearContractTheory.Results.Proposition7

/-!
# Port of DRT Proposition 7

Source: DRT Prop 7 (PORTING #46, group G2).
Blueprint: `blueprint/curved/PortProposition7.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition7_a`: true (PORTING).
* `port_proposition7_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortProposition7

/-! ### Witness X2 (DRT Example 2): no curved contract is optimal

`PortLemma7.X2M`: `x = (1, 3)`, action `i` gives outcome `i` surely, `c = (0, 4/3)`. A curved
contract that makes action `1` a best response has `α > 0`, so it also pays `α φ_λ(1) > 0` at
`x = 1`; it earns strictly less than `OPT = 5/3`. -/

/-- On X2, every curved contract (`α ≥ 0`) earns strictly less than `5/3`. -/
theorem payoff_curvedWage_X2M_lt {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    payoff PortLemma7.X2M (curvedWage PortLemma7.X2M α lam) < 5 / 3 := by
  obtain ⟨a, ha⟩ := exists_implements_curvedWage PortLemma7.X2M_ordered.1 hα lam
  rw [payoff_eq ha, profit_curvedWage]
  have h1 := PortLemma7.curvedTransform_one_pos lam
  have hbr := ha.1.1 0
  rw [agentUtility_curvedWage, agentUtility_curvedWage] at hbr
  have hT : ∀ b : Fin 2, expTransfer PortLemma7.X2M lam b =
      curvedTransform lam (![1, 3] b) := fun b => by
    simp [expTransfer, PortLemma7.payment_X2M, PortLemma7.X2M_reward]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [hT, PortLemma7.expReward_X2M]
    simp only [Matrix.cons_val_zero]
    nlinarith [mul_nonneg hα h1.le]
  · rw [hT, hT, PortLemma7.X2M_cost] at hbr
    rw [hT, PortLemma7.expReward_X2M]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbr ⊢
    rcases hα.lt_or_eq with hpos | rfl
    · nlinarith [mul_pos hpos h1]
    · norm_num at hbr

theorem isExample2_X2M : IsExample2 PortLemma7.X2M := ⟨rfl, rfl, rfl, rfl⟩

theorem OPT_X2M : OPT PortLemma7.X2M = 5 / 3 := (example2 _ isExample2_X2M).2.2.1

/-- On X2, the contract `(0, 4/3)` is optimal and implements action `1`. -/
theorem isOptimalContract_X2M :
    IsOptimalContract PortLemma7.X2M ![0, 4 / 3] ∧ Implements PortLemma7.X2M ![0, 4 / 3] 1 := by
  obtain ⟨himp, hpay, hopt, -⟩ := example2 _ isExample2_X2M
  refine ⟨⟨fun o => ?_, hpay.trans hopt.symm⟩, himp⟩
  fin_cases o <;> norm_num

/-- On X2, no curved contract (`α ≥ 0`) is optimal. -/
theorem not_isOptimalContract_curvedWage_X2M {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    ¬ IsOptimalContract PortLemma7.X2M (curvedWage PortLemma7.X2M α lam) := by
  intro h
  have := payoff_curvedWage_X2M_lt hα lam
  rw [h.2, OPT_X2M] at this
  exact lt_irrefl _ this

/-- Shifting every expected payment by a constant `k ≥ 0` keeps an implemented action
implemented and lowers the payoff by `k`. -/
theorem implements_of_payment_eq_add {A O : Type*} [Fintype O] {M : Model A O} {s t : O → ℝ}
    {a : A} {k : ℝ} (hk : 0 ≤ k) (h : ∀ b, M.payment s b = M.payment t b + k)
    (ht : Implements M t a) : Implements M s a ∧ payoff M s = payoff M t - k := by
  have hs : Implements M s a := by
    refine ⟨(selected_iff_of_payment_eq_add k h).2 ht.1, ?_⟩
    have := ht.2
    simp only [Model.Participates, Model.agentUtility, h] at this ⊢
    linarith
  refine ⟨hs, ?_⟩
  rw [payoff_eq hs, payoff_eq ht]
  simp only [Model.profit, h]
  ring

end PortProposition7

/-- **Port of DRT Prop 7 (sup over λ; `CUR = OPT`).** (PORTING #46(a); orchestrator decision 5.)
With `m = 2` outcomes, curved contracts are optimal in the limit: `CUR = OPT`. -/
def port_proposition7_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → Fintype.card O = 2 → CUR M = OPT M

theorem port_proposition7_a_verdict : port_proposition7_a := by
  -- With outcomes `l < h`, Stage B's optimal top-only contract `t = (0, β)` differs from the
  -- curved contract `α = β/(φ_λ(x_h) − φ_λ(x_l))` by the constant `κ = β φ_λ(x_l)/(φ_λ(x_h) −
  -- φ_λ(x_l))` at every outcome, so the curved contract earns `OPT − κ`; and `κ → 0` as the ratio
  -- `φ_λ(x_l)/φ_λ(x_h)` tends to `0`.
  intro A O _ _ _ M hM hm
  have hr := hM.1.1
  refine le_antisymm (CUR_le_OPT M hr) ?_
  obtain ⟨-, hA1, -, z, hz⟩ := hM.1
  -- The two outcomes `l < h`.
  have hO : Nonempty O := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h, hh⟩ := Finite.exists_max (id : O → O)
  obtain ⟨l, hl⟩ := Finite.exists_min (id : O → O)
  have hh' : ∀ o, o ≤ h := hh
  have hl' : ∀ o, l ≤ o := hl
  have hne : l ≠ h := by
    intro heq
    have : Fintype.card O ≤ 1 := Fintype.card_le_one_iff.2 fun x y =>
      le_antisymm ((hh' x).trans (heq ▸ hl' y)) ((hh' y).trans (heq ▸ hl' x))
    omega
  have huniv : (Finset.univ : Finset O) = {l, h} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hm])).symm
  have hmem : ∀ o, o = l ∨ o = h := fun o => by
    have := Finset.mem_univ o
    rw [huniv] at this
    simpa using this
  have hxlh : M.reward l ≤ M.reward h := hM.2.1 (hl' h)
  rcases hxlh.eq_or_lt with hxeq | hxlt
  · -- Equal rewards: every action has `R = x_l`, so `OPT ≤ x_l = R_z ≤ CUR`.
    have hx : M.reward = fun _ => M.reward l := by
      funext o
      rcases hmem o with rfl | rfl
      · rfl
      · exact hxeq.symm
    have hR : ∀ b, expReward M b = M.reward l := fun b => by
      rw [expReward, hx, Model.payment, expectedUtility_const]
    have hOPT : OPT M ≤ M.reward l := by
      have := OPT_le_max_of_welfare_le (M := M) (v := M.reward l) fun b => by
        rw [welfare, hR]; linarith [M.cost_nonneg b]
      rwa [max_eq_right (hr l)] at this
    have hbr : M.BestResponse (curvedWage M 0 0) z := by
      rw [bestResponse_curvedWage_iff]
      intro b
      simp only [zero_mul, zero_sub, hz, neg_zero, neg_nonpos]
      exact M.cost_nonneg b
    have h1 := profit_le_payoff_curvedWage M 0 hM.1 le_rfl hbr
    have h2 := payoff_le_CUR M 0 (le_refl (0 : ℝ))
    rw [hR, zero_mul, sub_zero] at h1
    linarith
  · -- Distinct rewards: the shift argument.
    obtain ⟨t, ⟨htLL, htopt⟩, htop⟩ := proposition7 M hM hm
    have htl : t l = 0 := by
      by_contra hne'
      exact hne (le_antisymm (hl' h) (htop l hne' h))
    obtain ⟨i, hi⟩ := exists_implements ⟨z, hz⟩ htLL
    have hβ : 0 ≤ t h := htLL h
    have key : ∀ lam : ℝ, OPT M - t h * curvedTransform lam (M.reward l) /
        (curvedTransform lam (M.reward h) - curvedTransform lam (M.reward l)) ≤ CUR M := by
      intro lam
      have hd : 0 < curvedTransform lam (M.reward h) - curvedTransform lam (M.reward l) :=
        sub_pos.2 (curvedTransform_strictMono lam hxlt)
      have hα : 0 ≤ t h / (curvedTransform lam (M.reward h) - curvedTransform lam (M.reward l)) :=
        div_nonneg hβ hd.le
      have hκ : 0 ≤ t h / (curvedTransform lam (M.reward h) - curvedTransform lam (M.reward l)) *
          curvedTransform lam (M.reward l) := mul_nonneg hα (curvedTransform_nonneg (hr l))
      have hcw : curvedWage M (t h / (curvedTransform lam (M.reward h) -
          curvedTransform lam (M.reward l))) lam = fun j =>
            t h / (curvedTransform lam (M.reward h) - curvedTransform lam (M.reward l)) *
              curvedTransform lam (M.reward l) + t j := by
        funext j
        rcases hmem j with rfl | rfl
        · simp [curvedWage, htl]
        · simp only [curvedWage]
          field_simp
          ring
      have hpay : ∀ b, M.payment (curvedWage M (t h / (curvedTransform lam (M.reward h) -
          curvedTransform lam (M.reward l))) lam) b = M.payment t b +
            t h / (curvedTransform lam (M.reward h) - curvedTransform lam (M.reward l)) *
              curvedTransform lam (M.reward l) := fun b => by
        rw [hcw, payment_const_add]; ring
      obtain ⟨-, hpo⟩ := PortProposition7.implements_of_payment_eq_add hκ hpay hi
      have := payoff_le_CUR M lam hα
      rw [hpo, htopt] at this
      rw [div_mul_eq_mul_div] at this
      linarith
    rcases (hr l).eq_or_lt with hx0 | hxpos
    · -- `x_l = 0`: the curved contract is `t` itself.
      have := key 0
      rw [← hx0, curvedTransform_zero_right, mul_zero, zero_div, sub_zero] at this
      exact this
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hr0 : 0 < ε / (ε + t h + 1) := by positivity
      have hr1 : ε / (ε + t h + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      obtain ⟨lam, hlam⟩ := exists_curvedTransform_ratio hxpos hxlt hr0 hr1
      have hφh : 0 < curvedTransform lam (M.reward h) := curvedTransform_pos (hxpos.trans hxlt)
      have hφl : curvedTransform lam (M.reward l) =
          ε / (ε + t h + 1) * curvedTransform lam (M.reward h) := by
        rw [← hlam]; field_simp
      have hk := key lam
      have e : t h * curvedTransform lam (M.reward l) /
          (curvedTransform lam (M.reward h) - curvedTransform lam (M.reward l)) =
            t h * ε / (t h + 1) := by
        have hden : curvedTransform lam (M.reward h) - curvedTransform lam (M.reward l) ≠ 0 :=
          (sub_pos.2 (curvedTransform_strictMono lam hxlt)).ne'
        have h1 : (ε + t h + 1) ≠ 0 := by positivity
        have h2 : (t h + 1) ≠ 0 := by positivity
        rw [div_eq_div_iff hden h2, hφl]
        field_simp
        ring
      have hlt : t h * ε / (t h + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2, `m = 2`): no optimal curved contract.
/-- **Port of DRT Prop 7 (sup over λ; attained).** (PORTING #46(b); orchestrator decision 5.) With
`m = 2` outcomes, some curved contract (`α ≥ 0`) is optimal. -/
def port_proposition7_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → Fintype.card O = 2 →
      ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)

theorem port_proposition7_b_verdict : ¬ port_proposition7_b := by
  -- Witness X2 (`m = 2`): every curved contract earns `< 5/3 = OPT`.
  intro h
  obtain ⟨α, lam, hα, hopt⟩ := h PortLemma7.X2M PortLemma7.X2M_ordered (by simp)
  exact PortProposition7.not_isOptimalContract_curvedWage_X2M hα lam hopt

end CurvedContracts
