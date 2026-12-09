/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Results.MlrpGap
public import CurvedContracts.Results.PortLemma7
public import LinearContractTheory.Results.Example2
public import LinearContractTheory.Results.Proposition8

/-!
# Port of DRT Proposition 8

Source: DRT Prop 8 (PORTING #47, group G2); with the variant `port_proposition8_a_strict` (fix pass
2, not in DRT).
Blueprint: `blueprint/curved/PortProposition8.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition8_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_proposition8_a_strict`: true (likely) (companion/variant table; auditors' analysis).
* `port_proposition8_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortProposition8

/-! ### Witness T (tied top rewards; `PortLemma7.TModel`)

`x = (0, 1, 1)`; `F_0 = (1/2, 1/4, 1/4)` with cost `0`, `F_1 = (1/4, 1/4, 1/2)` with cost `1/20`.
Curved contracts pay the same `β = α φ_λ(1)` on both top outcomes, so making action `1` a best
response needs `β ≥ 1/5` and leaves the principal at most `3/4 − 3/20 = 3/5`; the bonus `1/5` on
the last outcome alone implements action `1` with profit `13/20`. -/

/-- On witness T, every curved contract earns at most `3/5`. -/
theorem CUR_TModel_le : CUR PortLemma7.TModel ≤ 3 / 5 := by
  refine (isLUB_CUR PortLemma7.TModel).2 ?_
  rintro _ ⟨α, lam, hα, rfl⟩
  refine payoff_le_of_forall_implements (by norm_num) fun a ha => ?_
  have hβ : 0 ≤ α * curvedTransform lam 1 :=
    mul_nonneg hα (PortLemma7.curvedTransform_one_pos lam).le
  show PortLemma7.TModel.payment PortLemma7.TModel.reward a -
    PortLemma7.TModel.payment (curvedWage PortLemma7.TModel α lam) a ≤ 3 / 5
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [PortLemma7.payment_TModel_zero, PortLemma7.payment_TModel_zero,
      PortLemma7.curvedWage_TModel, PortLemma7.TModel_reward]
    simp
    linarith
  · have h := (PortLemma7.bestResponse_curvedWage_TModel_one_iff α lam).1 ha.1.1
    rw [PortLemma7.payment_TModel_one, PortLemma7.payment_TModel_one,
      PortLemma7.curvedWage_TModel, PortLemma7.TModel_reward]
    simp
    linarith

/-- On witness T, the bonus `1/5` on the last outcome gives the principal `13/20`. -/
theorem OPT_TModel_ge : 13 / 20 ≤ OPT PortLemma7.TModel := by
  have hLL : Model.LimitedLiability (Pi.single (2 : Fin 3) (1 / 5 : ℝ)) := by
    intro o; fin_cases o <;> simp
  have hBR : PortLemma7.TModel.BestResponse (Pi.single (2 : Fin 3) (1 / 5 : ℝ)) 1 := by
    intro j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Model.agentUtility, PortLemma7.payment_TModel_zero,
        PortLemma7.payment_TModel_one, PortLemma7.TModel_cost]
      simp
      norm_num
    · exact le_rfl
  have h := profit_le_payoff ⟨0, by simp [PortLemma7.TModel_cost]⟩ hLL hBR
  have hp : PortLemma7.TModel.profit (Pi.single (2 : Fin 3) (1 / 5 : ℝ)) 1 = 13 / 20 := by
    simp only [Model.profit, PortLemma7.payment_TModel_one, PortLemma7.TModel_reward]
    simp
    norm_num
  linarith [payoff_le_OPT (M := PortLemma7.TModel) hLL]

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

/-! ### Top-limit approximation with strict margins (for `port_proposition8_a_strict`) -/

/-- If `ℓ` is the unique top outcome (`x_ℓ > 0`) and the top-only bonus `β` on `ℓ` makes `a` a
**strict** best response (`c_a − c_b < β (F_{a,ℓ} − F_{b,ℓ})` for every `b ≠ a`), then for every
`η > 0` some curved contract makes `a` a best response at expected payment below
`β F_{a,ℓ} + η`. (Take `α = β λ e^{−λ x_ℓ}` with `λ` large: `α Φ_b(λ) → β F_{b,ℓ}`.) -/
theorem exists_bestResponse_of_strict {A O : Type*} [Finite A] [Fintype O] {M : Model A O}
    {a : A} {ℓ : O} (hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ) (hℓpos : 0 < M.reward ℓ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hstr : ∀ b, b ≠ a →
      M.cost a - M.cost b < β * ((M.law a).weights ℓ - (M.law b).weights ℓ))
    {η : ℝ} (hη : 0 < η) :
    ∃ α lam : ℝ, 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
      α * expTransfer M lam a < β * (M.law a).weights ℓ + η := by
  set ψ : A → ℝ → ℝ := fun b l => l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b with hψ
  have hlim : ∀ b, Tendsto (ψ b) atTop (𝓝 ((M.law b).weights ℓ)) :=
    fun b => MlrpGap.tendsto_scaled_expTransfer M hℓ hℓpos b
  have h1 : ∀ᶠ l in atTop, ∀ b, b ≠ a → M.cost a - M.cost b < β * (ψ a l - ψ b l) := by
    rw [eventually_all]
    intro b
    by_cases hb : b = a
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have hcont : Tendsto (fun l => β * (ψ a l - ψ b l)) atTop
          (𝓝 (β * ((M.law a).weights ℓ - (M.law b).weights ℓ))) :=
        tendsto_const_nhds.mul ((hlim a).sub (hlim b))
      filter_upwards [hcont.eventually (lt_mem_nhds (hstr b hb))] with l hl _ using hl
  have h2 : ∀ᶠ l in atTop, β * ψ a l < β * (M.law a).weights ℓ + η :=
    (tendsto_const_nhds.mul (hlim a)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨l, hl0, hl1, hl2⟩ := ((eventually_gt_atTop 0).and (h1.and h2)).exists
  have hs : 0 < l * Real.exp (-(l * M.reward ℓ)) := mul_pos hl0 (Real.exp_pos _)
  refine ⟨β * (l * Real.exp (-(l * M.reward ℓ))), l, mul_nonneg hβ hs.le, fun j => ?_, ?_⟩
  · rw [agentUtility_curvedWage, agentUtility_curvedWage]
    by_cases hj : j = a
    · rw [hj]
    · have := hl1 j hj
      simp only [hψ] at this
      linarith
  · simp only [hψ] at hl2
    linarith

end PortProposition8

-- EXPECTED FALSE: witness T (PORTING §4): welfare `1/2 < 7/10` increases with cost, and
-- `CUR = 3/5 < 13/20 = OPT`. (Likely true under `StrictMono M.reward`: see
-- `port_proposition8_a_strict`.)
/-- **Port of DRT Prop 8 (sup over λ; `CUR = OPT`).** (PORTING #47(a); orchestrator decision 5.)
Under MLRP, if welfare strictly increases with cost, curved contracts are optimal in the limit:
`CUR = OPT`. -/
def port_proposition8_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') → CUR M = OPT M

theorem port_proposition8_a_verdict : ¬ port_proposition8_a := by
  -- Witness T: welfare `1/2 < 7/10` increases with cost, and `CUR ≤ 3/5 < 13/20 ≤ OPT`.
  intro h
  have hW : ∀ a a', PortLemma7.TModel.cost a < PortLemma7.TModel.cost a' →
      welfare PortLemma7.TModel a < welfare PortLemma7.TModel a' := by
    intro a a' hc
    simp only [welfare, PortLemma7.expReward_TModel, PortLemma7.TModel_cost] at hc ⊢
    fin_cases a <;> fin_cases a' <;> first | (norm_num at hc; done) | norm_num
  have := h PortLemma7.TModel PortLemma7.isOrderedSetting_TModel PortLemma7.mlrp_TModel hW
  linarith [PortProposition8.CUR_TModel_le, PortProposition8.OPT_TModel_ge]

/-- **Variant of port `port_proposition8_a`; not in DRT.** As `port_proposition8_a`, plus
`StrictMono M.reward` (`IsOrderedSetting` gives only `Monotone M.reward`). It excludes the
counterexample of auditors C and E (round 1, witness T): tied top rewards `x = (0, 1, 1)`, where
`CUR = 3/5 < 13/20 = OPT`. -/
def port_proposition8_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') → CUR M = OPT M

theorem port_proposition8_a_strict_verdict : port_proposition8_a_strict := by
  -- Stage B's optimal top-only contract `β` on the top outcome `ℓ` implements some `i`; every
  -- action tied with `i` at `β` is cheaper (by `hW` and the tie-break), hence has less top mass, so
  -- `β + η'` makes `i` a strict best response for small `η' > 0`; curved contracts approach it.
  intro A O _ _ _ M hM hstrict hmlrp hW
  have hr : ∀ j, 0 ≤ M.reward j := hM.1.1
  refine le_antisymm (CUR_le_OPT M hr) ?_
  obtain ⟨t, ⟨htLL, htopt⟩, htop⟩ := proposition8 M hM hmlrp hW
  obtain ⟨-, hA1, -, z, hz⟩ := hM.1
  have hinj := hA1.cost_injective
  obtain ⟨i, hi⟩ := exists_implements ⟨z, hz⟩ htLL
  have hO : Nonempty O := (M.law i).nonempty
  obtain ⟨ℓ, hℓmax⟩ := Finite.exists_max (id : O → O)
  have hℓtop : IsTop ℓ := hℓmax
  -- `t` is the bonus `β = t ℓ` on the top outcome
  have ht : t = Pi.single ℓ (t ℓ) := by
    funext o
    by_cases ho : o = ℓ
    · subst ho; simp
    · rw [Pi.single_eq_of_ne ho]
      by_contra hne
      exact ho (le_antisymm (hℓtop o) (htop o hne ℓ))
  have hβ : 0 ≤ t ℓ := htLL ℓ
  have hpay : ∀ b, M.payment t b = (M.law b).weights ℓ * t ℓ := fun b => by
    rw [ht, payment_single, Pi.single_eq_same]
  have hOPT : OPT M = expReward M i - (M.law i).weights ℓ * t ℓ := by
    rw [← htopt, payoff_eq hi, ← hpay]; rfl
  have hle1 : ∀ b, (M.law b).weights ℓ ≤ 1 := fun b => by
    have := (M.law b).total_of_fintype
    exact this ▸ Finset.single_le_sum (fun j _ => (M.law b).nonneg j) (Finset.mem_univ ℓ)
  rcases (hr ℓ).eq_or_lt with hx0 | hxpos
  · -- all rewards vanish: `OPT ≤ 0 ≤ CUR`
    have hR : M.reward = 0 := funext fun j => by
      have h := hM.2.1 (hℓtop j)
      rw [← hx0] at h
      exact le_antisymm h (hr j)
    have hRi : expReward M i = 0 := by rw [expReward, hR, payment_zero]
    rw [hOPT, hRi]
    have := mul_nonneg ((M.law i).nonneg ℓ) hβ
    linarith [CUR_nonneg M hr]
  have hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ := fun j hj =>
    hstrict (lt_of_le_of_ne (hℓtop j) hj)
  -- the agent's constraints at `t`
  have hbr : ∀ b, (M.law b).weights ℓ * t ℓ - M.cost b ≤ (M.law i).weights ℓ * t ℓ - M.cost i :=
    fun b => by
      have := hi.1.1 b
      simp only [Model.agentUtility, hpay] at this
      exact this
  -- a tied rival is cheaper and has less top mass
  have htie : ∀ b, b ≠ i →
      (M.law b).weights ℓ * t ℓ - M.cost b = (M.law i).weights ℓ * t ℓ - M.cost i →
      (M.law b).weights ℓ < (M.law i).weights ℓ := by
    intro b hb heq
    have hbrb : M.BestResponse t b := fun j => by
      have := hbr j
      simp only [Model.agentUtility, hpay]
      linarith
    have hsel := hi.1.2 b hbrb
    simp only [Model.profit, hpay] at hsel
    have hWle : welfare M b ≤ welfare M i := by
      simp only [welfare, expReward]
      linarith
    have hcb : M.cost b < M.cost i := by
      rcases lt_trichotomy (M.cost b) (M.cost i) with h | h | h
      · exact h
      · exact absurd (hinj h) hb
      · exact absurd (hW i b h) (not_lt.2 hWle)
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon hβ
    linarith
  -- strict margins at `β + η'` for small `η' > 0`
  have hev : ∀ᶠ η' in 𝓝[>] (0 : ℝ), ∀ b, b ≠ i →
      M.cost i - M.cost b < (t ℓ + η') * ((M.law i).weights ℓ - (M.law b).weights ℓ) := by
    rw [eventually_all]
    intro b
    by_cases hb : b = i
    · exact Eventually.of_forall fun _ h => absurd hb h
    · rcases (hbr b).lt_or_eq with hlt | heq
      · have hg : 0 < (M.law i).weights ℓ * t ℓ - M.cost i -
            ((M.law b).weights ℓ * t ℓ - M.cost b) := by linarith
        filter_upwards [Ioo_mem_nhdsGT hg] with η' hη' _
        have h1 := hle1 b
        have h2 : 0 ≤ (M.law i).weights ℓ := (M.law i).nonneg ℓ
        have h3 := mul_nonneg hη'.1.le
          (show 0 ≤ (M.law i).weights ℓ - (M.law b).weights ℓ + 1 by linarith)
        nlinarith [hη'.1, hη'.2]
      · have hF := htie b hb heq
        filter_upwards [self_mem_nhdsWithin] with η' (hη' : 0 < η') _
        nlinarith [mul_pos hη' (sub_pos.2 hF)]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨η', hη', hη'ε⟩ := (hev.and (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 (ε / 3) from
    Ioo_mem_nhdsGT (by positivity))).exists
  obtain ⟨α, lam, hα, hbrc, hpayc⟩ := PortProposition8.exists_bestResponse_of_strict hℓ hxpos
    (add_nonneg hβ hη'ε.1.le) hη' (show (0 : ℝ) < ε / 3 by positivity)
  have h1 := profit_le_payoff_curvedWage M lam hM.1 hα hbrc
  have h2 := payoff_le_CUR M lam hα
  have h3 : η' * (M.law i).weights ℓ ≤ η' := by
    have := mul_le_mul_of_nonneg_left (hle1 i) hη'ε.1.le
    linarith
  rw [hOPT]
  linarith [hη'ε.2]

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2, welfare `1 < 5/3`): no optimal curved
-- contract.
/-- **Port of DRT Prop 8 (sup over λ; attained).** (PORTING #47(b); orchestrator decision 5.)
Under MLRP, if welfare strictly increases with cost, some curved contract (`α ≥ 0`) is
optimal. -/
def port_proposition8_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') →
        ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)

theorem port_proposition8_b_verdict : ¬ port_proposition8_b := by
  -- Witness X2: welfare `1 < 5/3` increases with cost, but every curved contract earns
  -- `< 5/3 = OPT`.
  intro h
  have hW : ∀ a a', PortLemma7.X2M.cost a < PortLemma7.X2M.cost a' →
      welfare PortLemma7.X2M a < welfare PortLemma7.X2M a' := by
    intro a a' hc
    simp only [welfare, PortLemma7.expReward_X2M, PortLemma7.X2M_cost] at hc ⊢
    fin_cases a <;> fin_cases a' <;> first | (norm_num at hc; done) | norm_num
  obtain ⟨α, lam, hα, hopt⟩ := h PortLemma7.X2M PortLemma7.X2M_ordered PortLemma7.X2M_mlrp hW
  exact PortProposition8.not_isOptimalContract_curvedWage_X2M hα lam hopt

end CurvedContracts
