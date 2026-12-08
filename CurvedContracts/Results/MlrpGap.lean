/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Lemma4
public import LinearContractTheory.Results.Lemma7
public import LinearContractTheory.Results.LinImplEnum
public import LinearContractTheory.Results.Theorem2
public import LinearContractTheory.Results.Theorem4
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# New claim: under MLRP, `OPT ≤ (n − 1) · CUR`

Source: not in main.tex or DRT: found by auditor E in audit round 2 (it refutes
`port_theorem3_a_ge3` and `port_theorem7_a_ge3`).
Blueprint: `blueprint/curved/MlrpGap.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `mlrp_gap_upper`: true (paper proof by auditor E, checked by auditors B, C and D; not yet
  formalized) (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace MlrpGap

/-! ### Copies of facts from `CurvedContracts.DefinitionTests`

`DefinitionTests` cannot be imported from a `Results` file, so the few facts used here are
restated (privately) with the same proofs. -/

private theorem curvedTransform_strictMono (lam : ℝ) : StrictMono (curvedTransform lam) := by
  intro y y' hyy'
  rcases lt_trichotomy lam 0 with h | h | h
  · simp only [curvedTransform, h.ne, ↓reduceIte]
    rw [div_lt_div_right_of_neg h]
    have : Real.exp (lam * y') < Real.exp (lam * y) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left hyy' h)
    linarith
  · subst h; simpa [curvedTransform] using hyy'
  · simp only [curvedTransform, h.ne', ↓reduceIte]
    rw [div_lt_div_iff_of_pos_right h]
    have : Real.exp (lam * y) < Real.exp (lam * y') :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hyy' h)
    linarith

private theorem curvedTransform_nonneg {lam y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  have h0 : curvedTransform lam 0 = 0 := by by_cases h : lam = 0 <;> simp [curvedTransform, h]
  simpa [h0] using (curvedTransform_strictMono lam).monotone hy

private theorem limitedLiability_curvedWage {A O : Type*} (M : Model A O) {α : ℝ} (lam : ℝ)
    (hα : 0 ≤ α) (hr : ∀ j, 0 ≤ M.reward j) : Model.LimitedLiability (curvedWage M α lam) :=
  fun j => mul_nonneg hα (curvedTransform_nonneg (hr j))

private theorem payment_curvedWage {A O : Type*} [Fintype O] (M : Model A O) (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a := by
  simp only [Model.payment, expectedUtility, curvedWage, expTransfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem agentUtility_curvedWage {A O : Type*} [Fintype O] (M : Model A O) (α lam : ℝ)
    (a : A) : M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage]

private theorem profit_curvedWage {A O : Type*} [Fintype O] (M : Model A O) (α lam : ℝ) (a : A) :
    M.profit (curvedWage M α lam) a = expReward M a - α * expTransfer M lam a := by
  rw [Model.profit, payment_curvedWage, expReward]

private theorem payoff_le_CUR {A O : Type*} [Fintype A] [Fintype O] (M : Model A O) {α : ℝ}
    (lam : ℝ) (hα : 0 ≤ α) : payoff M (curvedWage M α lam) ≤ CUR M :=
  le_csSup ⟨∑ a, |welfare M a|, by rintro _ ⟨α, lam, -, rfl⟩; exact payoff_le _⟩ ⟨α, lam, hα, rfl⟩

private theorem ALG_le_CUR {A O : Type*} [Fintype A] [Fintype O] (M : Model A O) :
    ALG M ≤ CUR M := by
  refine csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  have : curvedWage M α 0 = linearWage M α := by
    funext j; simp [curvedWage, linearWage, curvedTransform]
  exact this ▸ payoff_le_CUR M 0 hα

/-! ### The top-limit approximation (shared with `PortLemma7`) -/

/-- φ is "additive with a twist": `φ(x + y) = φ(x) + e^{λx} φ(y)`. -/
theorem curvedTransform_add (lam x y : ℝ) :
    curvedTransform lam (x + y) =
      curvedTransform lam x + Real.exp (lam * x) * curvedTransform lam y := by
  by_cases h : lam = 0
  · subst h; simp [curvedTransform]
  · simp only [curvedTransform, h, ↓reduceIte]
    rw [mul_add, Real.exp_add]
    field_simp
    ring

/-- Scaling: `φ_λ(k x) = k φ_{kλ}(x)`. -/
theorem curvedTransform_mul_left (lam : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    curvedTransform lam (k * x) = k * curvedTransform (k * lam) x := by
  by_cases h : lam = 0
  · subst h; simp [curvedTransform]
  · have hkl : k * lam ≠ 0 := mul_ne_zero hk h
    simp only [curvedTransform, h, hkl, ↓reduceIte]
    rw [show lam * (k * x) = k * lam * x by ring]
    field_simp

/-- `λ ↦ φ_λ(y)` is continuous at `λ = 0`. -/
theorem tendsto_curvedTransform_zero (y : ℝ) :
    Tendsto (fun l => curvedTransform l y) (𝓝 0) (𝓝 y) := by
  have hd : HasDerivAt (fun l : ℝ => Real.exp (l * y)) y 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const y).exp
    simpa using this
  have hs := hd.tendsto_slope_zero
  have h1 : Tendsto (fun l => curvedTransform l y) (𝓝[≠] 0) (𝓝 y) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl' : l ≠ 0 := hl
    simp only [curvedTransform, hl', ↓reduceIte, zero_add, zero_mul, Real.exp_zero, smul_eq_mul]
    field_simp
  have h0 : curvedTransform 0 y = y := by simp [curvedTransform]
  rw [← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
  refine ⟨h1, ?_⟩
  rw [tendsto_pure_left]
  intro s hs'
  rw [h0]
  exact mem_of_mem_nhds hs'

/-- The scaled transfer `λ e^{−λ x_ℓ} Φ_b(λ)` tends to `F_{b,ℓ}` when `ℓ` is the unique top
outcome and `x_ℓ > 0`. -/
theorem tendsto_scaled_expTransfer {A O : Type*} [Fintype O] (M : Model A O) {ℓ : O}
    (hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ) (hℓpos : 0 < M.reward ℓ) (b : A) :
    Tendsto (fun l => l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b) atTop
      (𝓝 ((M.law b).weights ℓ)) := by
  classical
  have key : ∀ l : ℝ, 0 < l → l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b =
      ∑ j, (M.law b).weights j *
        (Real.exp (l * (M.reward j - M.reward ℓ)) - Real.exp (-(l * M.reward ℓ))) := by
    intro l hl
    simp only [expTransfer, Model.payment, expectedUtility, curvedTransform, hl.ne',
      ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show l * (M.reward j - M.reward ℓ) = l * M.reward j + -(l * M.reward ℓ) by ring,
      Real.exp_add]
    field_simp
  have hlim : Tendsto (fun l => ∑ j, (M.law b).weights j *
      (Real.exp (l * (M.reward j - M.reward ℓ)) - Real.exp (-(l * M.reward ℓ)))) atTop
      (𝓝 (∑ j, (M.law b).weights j * (if j = ℓ then 1 else 0))) := by
    refine tendsto_finsetSum _ fun j _ => (tendsto_const_nhds).mul ?_
    have h2 : Tendsto (fun l => Real.exp (-(l * M.reward ℓ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hℓpos))
    by_cases hj : j = ℓ
    · subst hj
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    · have hneg : M.reward j - M.reward ℓ < 0 := sub_neg.2 (hℓ j hj)
      have h1 : Tendsto (fun l => Real.exp (l * (M.reward j - M.reward ℓ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
      simpa [hj] using h1.sub h2
  have hsum : ∑ j, (M.law b).weights j * (if j = ℓ then (1 : ℝ) else 0) =
      (M.law b).weights ℓ := by simp
  rw [hsum] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (key l hl).symm


/-- **Top-limit approximation.** If `ℓ` is the unique top outcome (`x_ℓ > 0`), `a` puts more mass
on `ℓ` than every rival, and `V ≥ (c_a − c_b) F_{a,ℓ}/(F_{a,ℓ} − F_{b,ℓ})` for every rival `b`,
then for every `η > 0` some curved contract makes `a` a best response at expected payment
`V + η`. -/
theorem exists_bestResponse_curvedWage_payment_eq {A O : Type*} [Finite A] [Fintype O]
    {M : Model A O} {a : A} {ℓ : O}
    (hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ) (hℓpos : 0 < M.reward ℓ)
    (hapos : 0 < (M.law a).weights ℓ)
    {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ b, b ≠ a → (M.cost a - M.cost b) * (M.law a).weights ℓ ≤
      V * ((M.law a).weights ℓ - (M.law b).weights ℓ))
    (hgap : ∀ b, b ≠ a → (M.law b).weights ℓ < (M.law a).weights ℓ)
    {η : ℝ} (hη : 0 < η) :
    ∃ α lam : ℝ, 0 < α ∧ M.BestResponse (curvedWage M α lam) a ∧
      α * expTransfer M lam a = V + η := by
  set ψ : A → ℝ → ℝ := fun b l => l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b with hψ
  have hlim : ∀ b, Tendsto (ψ b) atTop (𝓝 ((M.law b).weights ℓ)) :=
    fun b => tendsto_scaled_expTransfer M hℓ hℓpos b
  -- eventually: `(c_a − c_b) ψ_a < (V + η)(ψ_a − ψ_b)` for every rival, and `ψ_a > 0`
  have hev : ∀ᶠ l in atTop, 0 < l ∧ 0 < ψ a l ∧ ∀ b, b ≠ a →
      (M.cost a - M.cost b) * ψ a l < (V + η) * (ψ a l - ψ b l) := by
    have h1 := (hlim a).eventually (lt_mem_nhds hapos)
    have h2 : ∀ᶠ l in atTop, ∀ b, b ≠ a →
        (M.cost a - M.cost b) * ψ a l < (V + η) * (ψ a l - ψ b l) := by
      rw [eventually_all]
      intro b
      by_cases hb : b = a
      · exact Eventually.of_forall fun _ h => absurd hb h
      · have hcont : Tendsto (fun l => (V + η) * (ψ a l - ψ b l) - (M.cost a - M.cost b) * ψ a l)
            atTop (𝓝 ((V + η) * ((M.law a).weights ℓ - (M.law b).weights ℓ) -
              (M.cost a - M.cost b) * (M.law a).weights ℓ)) :=
          ((tendsto_const_nhds.mul ((hlim a).sub (hlim b))).sub
            (tendsto_const_nhds.mul (hlim a)))
        have hpos : 0 < (V + η) * ((M.law a).weights ℓ - (M.law b).weights ℓ) -
            (M.cost a - M.cost b) * (M.law a).weights ℓ := by
          have := hV b hb
          have := hgap b hb
          nlinarith
        filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with l hl
        intro _
        linarith
    filter_upwards [eventually_gt_atTop 0, h1, h2] with l hl0 hl1 hl2
    exact ⟨hl0, hl1, hl2⟩
  obtain ⟨l, hl0, hψa, hl⟩ := hev.exists
  have hs : 0 < l * Real.exp (-(l * M.reward ℓ)) := mul_pos hl0 (Real.exp_pos _)
  have hΦa : 0 < expTransfer M l a := by
    have : ψ a l = l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l a := rfl
    rw [this] at hψa
    exact pos_of_mul_pos_right hψa hs.le
  refine ⟨(V + η) / expTransfer M l a, l, div_pos (by linarith) hΦa, fun j => ?_, ?_⟩
  · rw [agentUtility_curvedWage, agentUtility_curvedWage]
    by_cases hj : j = a
    · rw [hj]
    · have h := hl j hj
      simp only [hψ] at h
      have h' : (M.cost a - M.cost j) * expTransfer M l a <
          (V + η) * (expTransfer M l a - expTransfer M l j) := by
        have e : ∀ u w : ℝ, l * Real.exp (-(l * M.reward ℓ)) * u -
            l * Real.exp (-(l * M.reward ℓ)) * w = l * Real.exp (-(l * M.reward ℓ)) * (u - w) :=
          fun u w => by ring
        rw [e] at h
        nlinarith
      have hpay : (V + η) / expTransfer M l a * expTransfer M l a = V + η := by field_simp
      have hj' : (V + η) / expTransfer M l a * expTransfer M l j ≤
          V + η - (M.cost a - M.cost j) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hΦa]
        nlinarith
      linarith
  · field_simp


/-- Under MLR of `F` over `G`, with `F` reaching the top outcome, `G` puts strictly less mass on
the top outcome unless the laws coincide. -/
theorem weights_top_lt {O : Type*} [Fintype O] [LinearOrder O] {F G : StdSimplex ℝ O}
    (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
    (hpos : 0 < F.weights k) (hne : ∃ j, F.weights j ≠ G.weights j) :
    G.weights k < F.weights k := by
  have hle : G.weights k ≤ F.weights k := by
    have hs : ∑ j, F.weights j * G.weights k ≤ ∑ j, F.weights k * G.weights j :=
      Finset.sum_le_sum fun j _ => Lemma7.mul_le_of_isTop h hk j
    rw [← Finset.sum_mul, ← Finset.mul_sum, F.total_of_fintype, G.total_of_fintype] at hs
    linarith
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨j, hj⟩ := hne
  exact hj (Lemma7.eq_of_weights_top_eq h hk hpos heq j)

/-! ### The two bounds behind `mlrp_gap_upper` -/

/-- **Step 1 of `mlrp_gap_upper`, in the full setting.** On a setting with `n` actions, every action
`a` other than the action `top` with the largest expected reward has `welfare a ≤ (n − 1)·ALG`.
If `N ≤ n − 1` this is DRT Thm 2 (welfare); if `N = n`, `a = e k` with `k ≤ n − 2`, and DRT Lemma 4
bounds `welfare a` by `k + 1` linear payoffs, each at most `ALG`. No MLRP is used. -/
theorem welfare_le_pred_mul_ALG {n m : ℕ} {M : Model (Fin n) (Fin m)} (hM : IsSetting M)
    {top : Fin n} (hRlt : ∀ b, b ≠ top → expReward M b < expReward M top) {a : Fin n}
    (hat : a ≠ top) : welfare M a ≤ ((n : ℝ) - 1) * ALG M := by
  have hALG0 : 0 ≤ ALG M := ALG_nonneg hM.1
  obtain ⟨e, he⟩ := exists_linImplEnum M hM
  have hNle : N M ≤ n := by simpa using N_le_card M
  rcases Nat.lt_or_ge (N M) n with hN | hN
  · have h2 := theorem2_welfare M hM a
    have hNr : (N M : ℝ) ≤ n - 1 := by
      have : N M + 1 ≤ n := hN
      have : ((N M + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right hNr hALG0)
  · have huniv : linImpl M = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact hN
    obtain ⟨k, hk, rfl⟩ := he.exists_eq (huniv ▸ Set.mem_univ a)
    obtain ⟨j, hj, hjtop⟩ := he.exists_eq (huniv ▸ Set.mem_univ top)
    have hkj : k < j := (he.expReward_lt_iff hk hj).1 (hjtop ▸ hRlt _ hat)
    have h4 := lemma4 M hM he hk
    have hsum : ∑ i ∈ Finset.range (k + 1), (1 - chainShare M e i) * expReward M (e i) ≤
        ∑ _i ∈ Finset.range (k + 1), ALG M :=
      Finset.sum_le_sum fun i hi =>
        Theorem4.chainShare_mul_le_ALG hM.1 hM.2.2.1 he (by have := Finset.mem_range.1 hi; omega)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n - 1 := by
      have : k + 2 ≤ n := by omega
      have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this ⊢
      linarith
    calc welfare M (e k) ≤ _ := h4
      _ ≤ _ := hsum
      _ = ((k + 1 : ℕ) : ℝ) * ALG M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hk1 hALG0

/-- **Steps 2 and 3 of `mlrp_gap_upper`.** On an MLRP setting with at least two actions, a
limited-liability contract that makes the costliest action `top` a best response earns at most
`CUR` from it: `R_top − T_top(t) ≤ CUR` (the weak Lemma 7 bonus on the top outcome is approached
by curved contracts as `λ → ∞`). -/
theorem profit_le_CUR_of_bestResponse_top {A O : Type*} [Fintype A] [Nontrivial A] [Fintype O]
    [LinearOrder O] {M : Model A O} (hM : IsMLRPSetting M) {top : A}
    (htop : ∀ b, M.cost b ≤ M.cost top) {t : O → ℝ} (ht : Model.LimitedLiability t)
    (hbr : M.BestResponse t top) : M.profit t top ≤ CUR M := by
  obtain ⟨⟨⟨hr, hA1, -, z, hz⟩, -, hreach⟩, hstrict, hmlrp⟩ := hM
  have hinj := hA1.cost_injective
  have hlt : ∀ b, b ≠ top → M.cost b < M.cost top := fun b hb =>
    lt_of_le_of_ne (htop b) fun h => hb (hinj h)
  have hRlt : ∀ b, b ≠ top → expReward M b < expReward M top := fun b hb =>
    (hA1.cost_lt_iff).1 (hlt b hb)
  have : Nonempty O := (M.law top).nonempty
  obtain ⟨ℓ, hℓmax⟩ := Finite.exists_max (id : O → O)
  have hℓtop : IsTop ℓ := hℓmax
  have hpos : 0 < (M.law top).weights ℓ := by
    obtain ⟨a', ha'⟩ := hreach ℓ
    by_cases h : a' = top
    · exact h ▸ ha'
    · exact Lemma7.weights_top_pos (hmlrp a' top (hlt a' h)) hℓtop ha'
  obtain ⟨v, hv, hriv, hmin, -⟩ := Lemma7.exists_topOnly_lowerIC hℓtop
    (fun b hb => hmlrp b top hb) (fun _ => hpos) ⟨t, ht, fun b _ => hbr b⟩
  have hpay := hmin t ht fun b _ => hbr b
  have hgap : ∀ b, b ≠ top → (M.law b).weights ℓ < (M.law top).weights ℓ := by
    intro b hb
    refine weights_top_lt (hmlrp b top (hlt b hb)) hℓtop hpos ?_
    by_contra hall
    push Not at hall
    have : expReward M top = expReward M b := by
      simp only [expReward, Model.payment, expectedUtility, hall]
    exact (hRlt b hb).ne' this
  have hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ := fun j hj =>
    hstrict (lt_of_le_of_ne (hℓtop j) hj)
  have hℓpos : 0 < M.reward ℓ := by
    have hztop : z ≠ top := by
      intro h
      obtain ⟨b, hb⟩ := exists_ne z
      have := hlt b (h ▸ hb)
      rw [← h, hz] at this
      linarith [M.cost_nonneg b]
    have hz1 : (M.law z).weights ℓ < 1 := (hgap z hztop).trans_le
      (by have := (M.law top).total_of_fintype
          exact this ▸ Finset.single_le_sum (fun j _ => (M.law top).nonneg j)
            (Finset.mem_univ ℓ))
    obtain ⟨j, hj⟩ : ∃ j, j ≠ ℓ := by
      by_contra hno
      push Not at hno
      have := (M.law z).total_of_fintype
      rw [Finset.sum_eq_single ℓ (fun j _ hj => absurd (hno j) hj) (by simp)] at this
      linarith
    exact (hr j).trans_lt (hℓ j hj)
  have hV : ∀ b, b ≠ top → (M.cost top - M.cost b) * (M.law top).weights ℓ ≤
      ((M.law top).weights ℓ * v) * ((M.law top).weights ℓ - (M.law b).weights ℓ) := by
    intro b hb
    have h := hriv b (hlt b hb)
    simp only [Model.agentUtility, Lemma7.payment_single] at h
    nlinarith
  have hCUR : ∀ η, 0 < η → expReward M top - ((M.law top).weights ℓ * v + η) ≤ CUR M := by
    intro η hη
    obtain ⟨α, lam, hα, hbrc, hpayc⟩ := exists_bestResponse_curvedWage_payment_eq hℓ hℓpos
      hpos (mul_nonneg hpos.le hv) hV hgap hη
    have h1 := profit_le_payoff ⟨z, hz⟩ (limitedLiability_curvedWage M lam hα.le hr) hbrc
    rw [profit_curvedWage, hpayc] at h1
    exact h1.trans (payoff_le_CUR M lam hα.le)
  have hfin : expReward M top - (M.law top).weights ℓ * v ≤ CUR M := by
    refine le_of_forall_pos_lt_add fun η hη => ?_
    have := hCUR (η / 2) (by linarith)
    linarith
  have hprof : M.profit t top = expReward M top - M.payment t top := rfl
  linarith

end MlrpGap

/-- **New claim (not in main.tex or DRT; found by auditor E in audit round 2).** On an MLRP
setting with `n ≥ 2` actions, the optimal contract beats the best curved contract by a factor of
at most `n − 1`: `OPT ≤ (n − 1) · CUR`.

With `port_theorem6` (DRT Thm 6 ported: some MLRP setting has `(n − 1 − ε) · CUR ≤ OPT`), this
would make the worst case of `OPT / CUR` over MLRP settings exactly `n − 1`, settling main.tex
Open question 1 for MLRP settings; linear contracts lose up to `n` there (DRT Thms 3, 7). It
refutes `port_theorem3_a_ge3` and `port_theorem7_a_ge3`.

Paper proof (auditor E; checked independently by auditors B, C and D in audit round 3; not yet
formalized). Let `top` be the action with the largest `R`, which under A1 is strictly the
costliest. (1) Every `a ≠ top` has `welfare a ≤ (n − 1) · ALG`, argued **in the full setting**:
if `N ≤ n − 1`, by DRT Thm 2 (welfare); if `N = n`, `top` is the last action of `I_N`, and DRT
Lemma 4 on the prefix `e₀ … e_k` (`k ≤ n − 2`) bounds the welfare by `k + 1` linear payoffs
(Cors 1, 3), each at most `ALG`. (Deleting `top` and re-applying Thm 2 would need
`ALG (M − top) ≤ ALG M` and a version of Thm 2 without A2, which can fail once `top` is removed.)
(2) `CUR ≥ R_top − minpay(top)`: MLRP, reachability and A1 give `F_{top,ℓ} > F_{b,ℓ}` at the top
outcome `ℓ` for every `b ≠ top`; a one-line dual bound shows `top`'s minimal payment is a bonus on
`ℓ`; and as `λ → ∞` curved contracts keep `top` a best response with payment tending to it, which
needs `StrictMono M.reward` (a unique top outcome; with tied top rewards, `x = (0, 1, 1)`, the bound
fails at `n = 2`). (3) An optimal contract implements some `a ≠ top` (bound (1) and `ALG ≤ CUR`)
or `top` (bound (2), and `n − 1 ≥ 1`).

Numerics (audit round 3): no violation of the bound anywhere. Step (1) in exact rationals on
tens of thousands of settings (ratio at most 1, with equality cases). On DRT's Thm 6 family,
`OPT / CUR` approaches `n − 1` from below (1.98, 2.96, 3.94 at `n = 3, 4, 5`); adversarial
hill-climbing on `OPT / ((n − 1) · CUR)` peaks at about 0.97. `2 ≤ n` is needed: with one action,
A3 forces `c = 0`, so `OPT = R > 0` is possible while `(n − 1) · CUR = 0`. -/
def mlrp_gap_upper : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsMLRPSetting M → 2 ≤ n →
    OPT M ≤ ((n : ℝ) - 1) * CUR M

theorem mlrp_gap_upper_verdict : mlrp_gap_upper := by
  intro n m M hM hn
  have hSet : IsSetting M := hM.1.1
  obtain ⟨hr, hA1, -, z, hz⟩ := hSet
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨top, htop⟩ := Finite.exists_max M.cost
  have hinj := hA1.cost_injective
  have hRlt : ∀ b, b ≠ top → expReward M b < expReward M top := fun b hb =>
    (hA1.cost_lt_iff).1 (lt_of_le_of_ne (htop b) fun h => hb (hinj h))
  have hALG0 : 0 ≤ ALG M := ALG_nonneg hr
  have hCUR0 : 0 ≤ CUR M := hALG0.trans (MlrpGap.ALG_le_CUR M)
  have hn1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine (isLUB_OPT (M := M)).2 ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a, ha⟩ := exists_implements ⟨z, hz⟩ ht
  rw [payoff_eq ha]
  by_cases hat : a = top
  · -- `a = top`: steps 2 and 3
    subst hat
    have := MlrpGap.profit_le_CUR_of_bestResponse_top hM htop ht ha.1.1
    nlinarith
  · -- `a ≠ top`: step 1 and `ALG ≤ CUR`
    have h1 := profit_le_welfare ha
    have h2 := MlrpGap.welfare_le_pred_mul_ALG hM.1.1 hRlt hat
    have h3 : ((n : ℝ) - 1) * ALG M ≤ ((n : ℝ) - 1) * CUR M :=
      mul_le_mul_of_nonneg_left (MlrpGap.ALG_le_CUR M) (by linarith)
    linarith

end CurvedContracts
