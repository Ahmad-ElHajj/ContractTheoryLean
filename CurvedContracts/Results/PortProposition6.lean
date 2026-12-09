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
public import LinearContractTheory.Results.OptimalContract
public import LinearContractTheory.Results.Proposition3
public import CurvedContracts.Prelims.Phi

/-!
# Port of DRT Proposition 6

Source: DRT Prop 6 (PORTING #45, group G2); with the variant `port_proposition6_a_strict` (fix pass
2, not in DRT).
Blueprint: `blueprint/curved/PortProposition6.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_proposition6_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_proposition6_a_strict`: true (likely) (companion/variant table; auditors' analysis).
* `port_proposition6_b`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortProposition6

/-- With two actions of distinct costs, every action satisfies CDFP: a cost-matching mixture of
the two laws puts all its weight on the action itself. -/
theorem cdfp_of_fin_two {O : Type*} [Fintype O] [LinearOrder O] {M : Model (Fin 2) O}
    (hc : M.cost 0 ≠ M.cost 1) (a : Fin 2) : CDFP M a := by
  intro a' a'' θ _ hcost
  have hθ1 : ∀ x y : ℝ, x ≠ y → x = θ * x + (1 - θ) * y → θ = 1 := fun x y hxy h => by
    have h' : (1 - θ) * (x - y) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · linarith
    · exact absurd (sub_eq_zero.1 h1) hxy
  have hθ0 : ∀ x y : ℝ, x ≠ y → y = θ * x + (1 - θ) * y → θ = 0 := fun x y hxy h => by
    have h' : θ * (x - y) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.1 h1) hxy
  have hmix : (fun o => θ * (M.law a').weights o + (1 - θ) * (M.law a'').weights o) =
      (M.law a).weights := by
    funext o
    have hc' := Ne.symm hc
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · obtain rfl | rfl : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
      · obtain rfl | rfl : a'' = 0 ∨ a'' = 1 := by fin_cases a'' <;> simp
        · ring1
        · obtain rfl := hθ1 _ _ hc hcost; ring1
      · obtain rfl | rfl : a'' = 0 ∨ a'' = 1 := by fin_cases a'' <;> simp
        · obtain rfl := hθ0 _ _ hc' hcost; ring1
        · exfalso; apply hc; rw [hcost]; ring1
    · obtain rfl | rfl : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
      · obtain rfl | rfl : a'' = 0 ∨ a'' = 1 := by fin_cases a'' <;> simp
        · exfalso; apply hc; rw [hcost]; ring1
        · obtain rfl := hθ0 _ _ hc hcost; ring1
      · obtain rfl | rfl : a'' = 0 ∨ a'' = 1 := by fin_cases a'' <;> simp
        · obtain rfl := hθ1 _ _ hc' hcost; ring1
        · ring1
  intro k
  rw [hmix]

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

end PortProposition6

-- EXPECTED FALSE: witness T (PORTING §4; CDFP is automatic for two actions):
-- `CUR = 3/5 < 13/20 = OPT`. (Likely true under `StrictMono M.reward`: see
-- `port_proposition6_a_strict`.)
/-- **Port of DRT Prop 6 (sup over λ; `CUR = OPT`).** (PORTING #45(a); orchestrator decision 5.)
Under MLRP, if some action satisfying CDFP is implemented by an optimal contract, curved contracts
are optimal in the limit: `CUR = OPT`. -/
def port_proposition6_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M

theorem port_proposition6_a_verdict : ¬ port_proposition6_a := by
  -- Witness T: every action satisfies CDFP (two actions), and `CUR ≤ 3/5 < 13/20 ≤ OPT`.
  intro h
  obtain ⟨a, t, -, hta, htopt⟩ :=
    optimalContract_exists PortLemma7.TModel PortLemma7.isOrderedSetting_TModel.1
  have hc : PortLemma7.TModel.cost 0 ≠ PortLemma7.TModel.cost 1 := by
    simp [PortLemma7.TModel_cost]
  have := h PortLemma7.TModel PortLemma7.isOrderedSetting_TModel PortLemma7.mlrp_TModel
    ⟨a, t, PortProposition6.cdfp_of_fin_two hc a, htopt, hta⟩
  linarith [PortProposition6.CUR_TModel_le, PortProposition6.OPT_TModel_ge]

/-- **Variant of port `port_proposition6_a`; not in DRT.** As `port_proposition6_a`, plus
`StrictMono M.reward` (`IsOrderedSetting` gives only `Monotone M.reward`). It excludes the
counterexample of auditors C and E (round 1, witness T): tied top rewards `x = (0, 1, 1)`, where
`CUR = 3/5 < 13/20 = OPT`. -/
def port_proposition6_a_strict : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → StrictMono M.reward → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) → CUR M = OPT M

theorem port_proposition6_a_strict_verdict : port_proposition6_a_strict := by
  -- Let `a` (CDFP) be implemented by the optimal `t`. If `c_a = 0`, the zero contract already
  -- earns `R_a ≥ OPT`. Otherwise DRT's weak Lemma 7 gives a top-only bonus `v` making `a` IC
  -- against its cheaper rivals at payment `V = F_{a,ℓ} v ≤ T_a(t)`. For large `λ` the cheaper
  -- rivals keep strictly less transfer than `a`, and the least share `s` making `a` IC against
  -- all of them pays `s Φ_a(λ) < V + η`. CDFP (mixing the binding rival with a costlier one) and
  -- Abel summation make `a` IC against the costlier actions too, at every `λ`.
  intro A O _ _ _ M hM hstrict hmlrp ⟨a, t, hcdfp, ⟨htLL, htopt⟩, hta⟩
  have hr : ∀ j, 0 ≤ M.reward j := hM.1.1
  have hmono : Monotone M.reward := hM.2.1
  have hreach := hM.2.2
  obtain ⟨-, hA1, -, z, hz⟩ := hM.1
  have hinj := hA1.cost_injective
  refine le_antisymm (CUR_le_OPT M hr) ?_
  have hOPT : OPT M = expReward M a - M.payment t a := by rw [← htopt, payoff_eq hta]; rfl
  have hPt : 0 ≤ M.payment t a := M.payment_nonneg htLL a
  rcases (M.cost_nonneg a).eq_or_lt with hca | hca
  · -- `c_a = 0`: the zero contract makes `a` a best response and earns `R_a`
    have hbr : M.BestResponse (curvedWage M 0 0) a := by
      rw [bestResponse_curvedWage_iff]
      intro b
      rw [← hca]
      linarith [M.cost_nonneg b]
    have h1 := profit_le_payoff_curvedWage M 0 hM.1 le_rfl hbr
    have h2 := payoff_le_CUR M 0 (le_refl (0 : ℝ))
    rw [zero_mul, sub_zero] at h1
    linarith
  have hO : Nonempty O := (M.law a).nonempty
  obtain ⟨ℓ, hℓmax⟩ := Finite.exists_max (id : O → O)
  have hℓtop : IsTop ℓ := hℓmax
  have hzlow : M.cost z < M.cost a := by rw [hz]; exact hca
  have hle1 : ∀ b, (M.law b).weights ℓ ≤ 1 := fun b => by
    have := (M.law b).total_of_fintype
    exact this ▸ Finset.single_le_sum (fun j _ => (M.law b).nonneg j) (Finset.mem_univ ℓ)
  -- 1. `a` puts positive mass on the top outcome
  have hFa : 0 < (M.law a).weights ℓ := by
    obtain ⟨a₀, ha₀⟩ := hreach ℓ
    rcases lt_trichotomy (M.cost a₀) (M.cost a) with hlt | heq | hgt
    · exact Lemma7.weights_top_pos (hmlrp a₀ a hlt) hℓtop ha₀
    · exact hinj heq ▸ ha₀
    · have hc0 : 0 < M.cost a₀ := hca.trans hgt
      have hθ1 : 1 - (1 - M.cost a / M.cost a₀) = M.cost a / M.cost a₀ := by ring
      have hq : 0 < M.cost a / M.cost a₀ := div_pos hca hc0
      have hθmem : 1 - M.cost a / M.cost a₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by rw [sub_nonneg, div_le_one hc0]; exact hgt.le, by linarith⟩
      have hcost : M.cost a = (1 - M.cost a / M.cost a₀) * M.cost z +
          (1 - (1 - M.cost a / M.cost a₀)) * M.cost a₀ := by
        rw [hz, hθ1]; field_simp; ring
      have hdom := Lemma7.le_of_firstOrderDominates_top (hcdfp z a₀ _ hθmem hcost) hℓtop
      have h1 := mul_pos (show 0 < 1 - (1 - M.cost a / M.cost a₀) by linarith) ha₀
      have h2 := mul_nonneg hθmem.1 (show 0 ≤ (M.law z).weights ℓ from (M.law z).nonneg ℓ)
      linarith
  -- 2. DRT's weak Lemma 7: the top-only bonus `v`
  obtain ⟨v, hv, hIC, hmin, -⟩ := Lemma7.exists_topOnly_lowerIC hℓtop
    (fun b hb => hmlrp b a hb) (fun _ => hFa) ⟨t, htLL, fun b _ => hta.1.1 b⟩
  have hV : (M.law a).weights ℓ * v ≤ M.payment t a := hmin t htLL fun b _ => hta.1.1 b
  have hICc : ∀ b, M.cost b < M.cost a →
      M.cost a - M.cost b ≤ v * ((M.law a).weights ℓ - (M.law b).weights ℓ) := by
    intro b hb
    have h := hIC b hb
    simp only [Model.agentUtility, Lemma7.payment_single] at h
    linarith
  -- 3. cheaper actions have less top mass
  have hgap : ∀ b, M.cost b < M.cost a → (M.law b).weights ℓ < (M.law a).weights ℓ := by
    intro b hb
    refine MlrpGap.weights_top_lt (hmlrp b a hb) hℓtop hFa ?_
    by_contra hall
    push Not at hall
    have : expReward M a = expReward M b := by
      simp only [expReward, Model.payment, expectedUtility, hall]
    exact ((hA1.cost_lt_iff).1 hb).ne' this
  -- 4. a unique, positive top reward
  have hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ := fun j hj =>
    hstrict (lt_of_le_of_ne (hℓtop j) hj)
  have hℓpos : 0 < M.reward ℓ := by
    have hz1 : (M.law z).weights ℓ < 1 := (hgap z hzlow).trans_le (hle1 a)
    obtain ⟨j, hj⟩ : ∃ j, j ≠ ℓ := by
      by_contra hno
      push Not at hno
      have := (M.law z).total_of_fintype
      rw [Finset.sum_eq_single ℓ (fun j _ hj => absurd (hno j) hj) (by simp)] at this
      linarith
    exact (hr j).trans_lt (hℓ j hj)
  -- 5. for every `η > 0`, some curved contract makes `a` a best response at payment `< V + η`
  have key : ∀ η, 0 < η → expReward M a - ((M.law a).weights ℓ * v + η) ≤ CUR M := by
    intro η hη
    set V := (M.law a).weights ℓ * v with hVdef
    set ψ : A → ℝ → ℝ := fun b l => l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b
      with hψ
    have hlim : ∀ b, Tendsto (ψ b) atTop (𝓝 ((M.law b).weights ℓ)) :=
      fun b => MlrpGap.tendsto_scaled_expTransfer M hℓ hℓpos b
    have hev : ∀ᶠ l in atTop, 0 < l ∧ ∀ b, M.cost b < M.cost a →
        ψ b l < ψ a l ∧ (M.cost a - M.cost b) * ψ a l < (V + η) * (ψ a l - ψ b l) := by
      refine (eventually_gt_atTop 0).and ?_
      rw [eventually_all]
      intro b
      by_cases hb : M.cost b < M.cost a
      · have e1 := ((hlim b).sub (hlim a)).eventually (gt_mem_nhds (sub_neg.2 (hgap b hb)))
        have hcont : Tendsto (fun l => (V + η) * (ψ a l - ψ b l) - (M.cost a - M.cost b) * ψ a l)
            atTop (𝓝 ((V + η) * ((M.law a).weights ℓ - (M.law b).weights ℓ) -
              (M.cost a - M.cost b) * (M.law a).weights ℓ)) :=
          (tendsto_const_nhds.mul ((hlim a).sub (hlim b))).sub (tendsto_const_nhds.mul (hlim a))
        have hpos : 0 < (V + η) * ((M.law a).weights ℓ - (M.law b).weights ℓ) -
            (M.cost a - M.cost b) * (M.law a).weights ℓ := by
          have h1 := mul_le_mul_of_nonneg_left (hICc b hb) hFa.le
          have h2 := mul_pos hη (sub_pos.2 (hgap b hb))
          rw [hVdef]
          nlinarith
        filter_upwards [e1, hcont.eventually (lt_mem_nhds hpos)] with l h1 h2 _
        exact ⟨by linarith, by linarith⟩
      · exact Eventually.of_forall fun _ h => absurd h hb
    obtain ⟨l, hl0, hl⟩ := hev.exists
    have hκ : 0 < l * Real.exp (-(l * M.reward ℓ)) := mul_pos hl0 (Real.exp_pos _)
    have hΦ : ∀ b, M.cost b < M.cost a → expTransfer M l b < expTransfer M l a ∧
        (M.cost a - M.cost b) * expTransfer M l a <
          (V + η) * (expTransfer M l a - expTransfer M l b) := by
      intro b hb
      obtain ⟨h1, h2⟩ := hl b hb
      simp only [hψ] at h1 h2
      refine ⟨lt_of_mul_lt_mul_left h1 hκ.le, lt_of_mul_lt_mul_left (a := l * Real.exp
        (-(l * M.reward ℓ))) ?_ hκ.le⟩
      linarith
    -- the binding share
    classical
    set Lw := Finset.univ.filter (fun b => M.cost b < M.cost a) with hLw
    have hzL : z ∈ Lw := by simp [hLw, hzlow]
    set rr : A → ℝ := fun b =>
      (M.cost a - M.cost b) / (expTransfer M l a - expTransfer M l b) with hrr
    obtain ⟨bs, hbsL, hbsmax⟩ := Lw.exists_max_image rr ⟨z, hzL⟩
    have hbs : M.cost bs < M.cost a := (Finset.mem_filter.1 hbsL).2
    have hd : 0 < expTransfer M l a - expTransfer M l bs := sub_pos.2 (hΦ bs hbs).1
    have hs0 : 0 ≤ rr bs := div_nonneg (sub_nonneg.2 hbs.le) hd.le
    have hsbs : rr bs * (expTransfer M l a - expTransfer M l bs) = M.cost a - M.cost bs := by
      rw [hrr]; field_simp
    have hbr : M.BestResponse (curvedWage M (rr bs) l) a := by
      rw [bestResponse_curvedWage_iff]
      intro b
      rcases lt_trichotomy (M.cost b) (M.cost a) with hb | hb | hb
      · -- a cheaper rival: `rr bs ≥ rr b`
        have hrb : rr b ≤ rr bs := hbsmax b (by simp [hLw, hb])
        have hdb : 0 < expTransfer M l a - expTransfer M l b := sub_pos.2 (hΦ b hb).1
        have : M.cost a - M.cost b ≤ rr bs * (expTransfer M l a - expTransfer M l b) :=
          (div_le_iff₀ hdb).1 hrb
        linarith
      · rw [hinj hb]
      · -- a costlier rival: CDFP with the binding rival `bs`, and Abel summation
        have hden : 0 < M.cost b - M.cost bs := by linarith
        have hθ0 : 0 < (M.cost b - M.cost a) / (M.cost b - M.cost bs) :=
          div_pos (by linarith) hden
        have hθ1 : (M.cost b - M.cost a) / (M.cost b - M.cost bs) < 1 := by
          rw [div_lt_one hden]; linarith
        set θ := (M.cost b - M.cost a) / (M.cost b - M.cost bs) with hθ
        have hcost : M.cost a = θ * M.cost bs + (1 - θ) * M.cost b := by
          rw [hθ]; field_simp; ring
        have hdom := hcdfp bs b θ ⟨hθ0.le, hθ1.le⟩ hcost
        have habel := Proposition3.sum_mul_le_of_firstOrderDominates hdom
          (t := fun j => curvedTransform l (M.reward j)) (fun j => curvedTransform_nonneg (hr j))
          ((curvedTransform_strictMono l).monotone.comp hmono)
        have hmix : θ * expTransfer M l bs + (1 - θ) * expTransfer M l b ≤ expTransfer M l a := by
          simp only [expTransfer, Model.payment, expectedUtility]
          refine le_trans (le_of_eq ?_) habel
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have e1 : (1 - θ) * (rr bs * (expTransfer M l b - expTransfer M l a)) ≤
            (1 - θ) * (M.cost b - M.cost a) := by
          calc (1 - θ) * (rr bs * (expTransfer M l b - expTransfer M l a))
              = rr bs * ((1 - θ) * (expTransfer M l b - expTransfer M l a)) := by ring
            _ ≤ rr bs * (θ * (expTransfer M l a - expTransfer M l bs)) :=
                mul_le_mul_of_nonneg_left (by linarith) hs0
            _ = θ * (rr bs * (expTransfer M l a - expTransfer M l bs)) := by ring
            _ = θ * (M.cost a - M.cost bs) := by rw [hsbs]
            _ = (1 - θ) * (M.cost b - M.cost a) := by linarith
        have := le_of_mul_le_mul_left e1 (by linarith : (0 : ℝ) < 1 - θ)
        linarith
    have hpay : rr bs * expTransfer M l a < V + η := by
      rw [hrr, div_mul_eq_mul_div, div_lt_iff₀ hd]
      exact (hΦ bs hbs).2
    have h1 := profit_le_payoff_curvedWage M l hM.1 hs0 hbr
    have h2 := payoff_le_CUR M l hs0
    linarith
  rw [hOPT]
  refine le_of_forall_pos_lt_add fun η hη => ?_
  have := key (η / 2) (by positivity)
  linarith

-- EXPECTED FALSE: witness X2 (PORTING §4; DRT Example 2): no optimal curved contract.
/-- **Port of DRT Prop 6 (sup over λ; attained).** (PORTING #45(b); orchestrator decision 5.)
Under MLRP, if some action satisfying CDFP is implemented by an optimal contract, some curved
contract (`α ≥ 0`) is optimal. -/
def port_proposition6_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O),
    IsOrderedSetting M → MLRP M →
      (∃ a t, CDFP M a ∧ IsOptimalContract M t ∧ Implements M t a) →
        ∃ α lam : ℝ, 0 ≤ α ∧ IsOptimalContract M (curvedWage M α lam)

theorem port_proposition6_b_verdict : ¬ port_proposition6_b := by
  -- Witness X2: `(0, 4/3)` is optimal and implements action `1` (which satisfies CDFP), but every
  -- curved contract earns `< 5/3 = OPT`.
  intro h
  have hc : PortLemma7.X2M.cost 0 ≠ PortLemma7.X2M.cost 1 := by
    norm_num [PortLemma7.X2M_cost]
  obtain ⟨α, lam, hα, hopt⟩ := h PortLemma7.X2M PortLemma7.X2M_ordered PortLemma7.X2M_mlrp
    ⟨1, _, PortProposition6.cdfp_of_fin_two hc 1, PortProposition6.isOptimalContract_X2M.1,
      PortProposition6.isOptimalContract_X2M.2⟩
  exact PortProposition6.not_isOptimalContract_curvedWage_X2M hα lam hopt

end CurvedContracts
