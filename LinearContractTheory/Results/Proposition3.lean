/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Proposition 3: monotone implementability (App. A.2)

Blueprint: `blueprint/Proposition3.md`.
The statement is identical to `proposition3` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

/-! ### Helpers

The converse direction of Proposition 3 is reduced to atlas-lean's Proposition 2
(`Model.weaklyImplementable_iff_no_cheaperRivalMixture`) through a zero-row-sum Farkas alternative,
with the monotonicity of the contract encoded by one extra row `t k - t k' ≤ 0` per pair `k < k'`.
The direct implication uses the tail decomposition of monotone contracts. -/

namespace Proposition3

/-- A probability vector on a finite type, packaged as a `StdSimplex`. -/
noncomputable def mkSimplex {X : Type*} [Fintype X] (f : X → ℝ) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∑ x, f x = 1) : StdSimplex ℝ X where
  weights := Finsupp.onFinset Finset.univ f (fun x _ => Finset.mem_univ x)
  nonneg := Finsupp.le_def.mpr h0
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact h1

@[simp] theorem mkSimplex_weights {X : Type*} [Fintype X] (f : X → ℝ) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∑ x, f x = 1) (x : X) : (mkSimplex f h0 h1).weights x = f x := rfl

/-- Normalizing a nonnegative weight vector with positive mass into a lottery. Adapted from the
normalization step of atlas-lean's private `Model.cheaperMixture_of_certificate`
(`Domains/Economics/ImplementableAction.lean`, Apache 2.0). -/
theorem exists_stdSimplex_normalize {I : Type*} [Fintype I] (y : I → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hs : 0 < ∑ i, y i) :
    ∃ μ : StdSimplex ℝ I, ∀ f : I → ℝ, expectedUtility f μ = (∑ i, y i * f i) / ∑ i, y i := by
  refine ⟨mkSimplex (fun i => y i / ∑ i, y i) (fun i => div_nonneg (hy i) hs.le)
    (by simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hs.ne']),
    fun f => ?_⟩
  simp only [expectedUtility, mkSimplex_weights, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Every nonnegative monotone `t` is a nonnegative combination of the upper-tail indicators
`1[k ≤ ·]`. By strong induction on the number of outcomes where `t` is positive: subtract
`t k₀ • 1[k₀ ≤ ·]`, where `k₀` is the least such outcome. -/
theorem exists_tail_decomposition {O : Type*} [Fintype O] [LinearOrder O] {t : O → ℝ}
    (h0 : ∀ o, 0 ≤ t o) (hm : Monotone t) :
    ∃ z : O → ℝ, (∀ k, 0 ≤ z k) ∧ ∀ o, t o = ∑ k, z k * if k ≤ o then 1 else 0 := by
  suffices H : ∀ n, ∀ t : O → ℝ, (Finset.univ.filter (fun o => 0 < t o)).card = n →
      (∀ o, 0 ≤ t o) → Monotone t →
      ∃ z : O → ℝ, (∀ k, 0 ≤ z k) ∧ ∀ o, t o = ∑ k, z k * if k ≤ o then 1 else 0 from
    H _ t rfl h0 hm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn h0 hm
  set S := Finset.univ.filter (fun o => 0 < t o) with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨0, fun _ => le_rfl, fun o => ?_⟩
    have hno : ¬ 0 < t o := fun h => by
      have : o ∈ S := by simp [hS, h]
      simp [hSe] at this
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    linarith [h0 o]
  · set k₀ := S.min' hSne with hk₀
    have hk₀S : k₀ ∈ S := S.min'_mem hSne
    have hδ : 0 < t k₀ := by simpa [hS] using hk₀S
    have hbelow : ∀ o, ¬ k₀ ≤ o → t o = 0 := by
      intro o ho
      by_contra hne
      have : o ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_ne (h0 o) (Ne.symm hne)
      exact ho (S.min'_le o this)
    set t' : O → ℝ := fun o => t o - t k₀ * if k₀ ≤ o then 1 else 0 with ht'
    have h0' : ∀ o, 0 ≤ t' o := by
      intro o
      simp only [ht']
      split_ifs with h
      · linarith [hm h]
      · linarith [h0 o]
    have hm' : Monotone t' := by
      intro o o' hoo'
      simp only [ht']
      by_cases h : k₀ ≤ o
      · simp only [h, h.trans hoo', ite_true, mul_one]
        linarith [hm hoo']
      · by_cases h' : k₀ ≤ o'
        · simp only [h, h', ite_true, ite_false, mul_one, mul_zero, hbelow o h]
          linarith [hm h']
        · simp only [h, h', ite_false, mul_zero]
          linarith [hm hoo']
    have hsub : Finset.univ.filter (fun o => 0 < t' o) ⊂ S := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨k₀, hk₀S, ?_⟩
        simp [ht']
      · intro o
        simp only [ht', hS, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        split_ifs at h <;> linarith
    obtain ⟨z', hz'0, hz'⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) t' rfl h0' hm'
    refine ⟨fun k => z' k + if k = k₀ then t k₀ else 0, fun k => ?_, fun o => ?_⟩
    · dsimp only
      split_ifs <;> linarith [hz'0 k]
    · have := hz' o
      simp only [ht'] at this
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      linarith

/-- If `f` first-order dominates `g`, then every nonnegative monotone `t` has at least as large an
expectation under `f` as under `g`. -/
theorem sum_mul_le_of_firstOrderDominates {O : Type*} [Fintype O] [LinearOrder O]
    {f g t : O → ℝ} (hfg : FirstOrderDominates f g) (h0 : ∀ o, 0 ≤ t o) (hm : Monotone t) :
    ∑ o, g o * t o ≤ ∑ o, f o * t o := by
  obtain ⟨z, hz0, hz⟩ := exists_tail_decomposition h0 hm
  have key : ∀ h : O → ℝ, ∑ o, h o * t o = ∑ k, z k * ∑ o with k ≤ o, h o := by
    intro h
    simp_rw [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> ring
  rw [key g, key f]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hfg k) (hz0 k)

/-- Rivals of `none` in `Option R` are exactly the `some r`. -/
def someEquiv (R : Type*) : R ≃ {x : Option R // x ≠ none} where
  toFun r := ⟨some r, Option.some_ne_none r⟩
  invFun x := x.val.get (Option.ne_none_iff_isSome.mp x.prop)
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Option.some_get _)

/-- **Farkas alternative for zero-row-sum systems**: if every nonnegative `y` that annihilates
the columns of `D` has `0 ≤ d ⬝ y`, then `D w ≤ d` has a nonnegative solution. Proved by encoding
`D` as the law differences of a hidden-action model over `Option R` (target `none`) and applying
atlas-lean's `Model.weaklyImplementable_iff_no_cheaperRivalMixture`; atlas's general
`finite_farkas` is private and its LP-duality module is not exported through `Definition`. -/
theorem farkas_of_rowSum_eq_zero {R O : Type*} [Fintype R] [Fintype O] [Nonempty O]
    (D : R → O → ℝ) (d : R → ℝ) (hD : ∀ r, ∑ o, D r o = 0)
    (H : ∀ y : R → ℝ, (∀ r, 0 ≤ y r) → (∀ o, ∑ r, D r o * y r = 0) →
      0 ≤ ∑ r, d r * y r) :
    ∃ w : O → ℝ, (∀ o, 0 ≤ w o) ∧ ∀ r, ∑ o, D r o * w o ≤ d r := by
  classical
  -- The rows of `D`, extended by a zero row at `none`.
  let E : Option R → O → ℝ := fun x o => x.elim 0 (fun r => D r o)
  have hE : ∀ x, ∑ o, E x o = 0 := by
    rintro (_ | r)
    · simp [E]
    · simpa [E] using hD r
  have hn : (0 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.card_pos
  set α : ℝ := 1 / Fintype.card O with hα
  have hα0 : 0 < α := by positivity
  set K : ℝ := 1 + ∑ x, ∑ o, |E x o| with hK
  have hK0 : 0 < K :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set ε : ℝ := α / K with hε
  have hε0 : 0 < ε := by positivity
  have hEK : ∀ x o, |E x o| ≤ K := by
    intro x o
    have h1 : |E x o| ≤ ∑ o, |E x o| :=
      Finset.single_le_sum (f := fun o => |E x o|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
    have h2 : ∑ o, |E x o| ≤ ∑ x, ∑ o, |E x o| :=
      Finset.single_le_sum (f := fun x => ∑ o, |E x o|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    linarith
  have hlaw0 : ∀ x o, 0 ≤ α + ε * E x o := by
    intro x o
    have h1 : ε * |E x o| ≤ α := by
      calc ε * |E x o| ≤ ε * K := mul_le_mul_of_nonneg_left (hEK x o) hε0.le
        _ = α := by rw [hε]; field_simp
    have h2 : -|E x o| ≤ E x o := neg_abs_le _
    nlinarith
  have hlaw1 : ∀ x, ∑ o, (α + ε * E x o) = 1 := by
    intro x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hE, Finset.sum_const, Finset.card_univ, hα,
      nsmul_eq_mul]
    field_simp
    ring
  set Kd : ℝ := ∑ r, |d r| with hKd
  have hcost0 : ∀ x : Option R, 0 ≤ Kd + x.elim 0 d := by
    rintro (_ | r)
    · simp only [Option.elim_none, add_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · simp only [Option.elim_some]
      have h1 : |d r| ≤ Kd :=
        Finset.single_le_sum (f := fun r => |d r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
      linarith [neg_abs_le (d r)]
  let M' : Model (Option R) O :=
    { law := fun x => mkSimplex (fun o => α + ε * E x o) (hlaw0 x) (hlaw1 x)
      cost := fun x => Kd + x.elim 0 d
      cost_nonneg := hcost0
      reward := 0 }
  have hpay : ∀ (w : O → ℝ) (x : Option R),
      M'.payment w x = α * ∑ o, w o + ε * ∑ o, E x o * w o := by
    intro w x
    simp only [Model.payment, expectedUtility, M', mkSimplex_weights, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  obtain ⟨w, hw0, hbr⟩ := (M'.weaklyImplementable_iff_no_cheaperRivalMixture none).mpr (by
    rintro ⟨μ, hlaw, hcost⟩
    let y : R → ℝ := fun r => μ.weights (someEquiv R r)
    -- Stated for any `Fintype` instance on the rivals, so that it rewrites the classical one.
    have hsum : ∀ (_ : Fintype {j : Option R // j ≠ none}) (F : Option R → ℝ),
        expectedUtility (fun j => F j.val) μ = ∑ r, y r * F (some r) := by
      intro _ F
      exact ((someEquiv R).sum_comp (fun j => μ.weights j * F j.val)).symm
    have hy1 : ∑ r, y r = 1 := by
      rw [← μ.total_of_fintype]
      exact (someEquiv R).sum_comp (fun j => μ.weights j)
    have hcol : ∀ o, ∑ r, D r o * y r = 0 := by
      intro o
      have h := hlaw o
      rw [hsum _ (fun x => (M'.law x).weights o)] at h
      simp only [M', mkSimplex_weights, E, Option.elim_some, Option.elim_none, mul_zero,
        add_zero, mul_add, Finset.sum_add_distrib] at h
      rw [← Finset.sum_mul, hy1, one_mul] at h
      have h' : ε * ∑ r, D r o * y r = 0 := by
        rw [Finset.mul_sum]
        have : ∑ r, y r * (ε * D r o) = 0 := by linarith
        rw [← this]
        exact Finset.sum_congr rfl fun r _ => by ring
      exact (mul_eq_zero.mp h').resolve_left hε0.ne'
    have hneg : ∑ r, d r * y r < 0 := by
      have h := hcost
      rw [hsum _ (fun x => M'.cost x)] at h
      simp only [M', Option.elim_some, Option.elim_none, add_zero, mul_add,
        Finset.sum_add_distrib] at h
      rw [← Finset.sum_mul, hy1, one_mul] at h
      have : ∑ r, y r * d r < 0 := by linarith
      simpa only [mul_comm] using this
    exact (H y (fun r => μ.nonneg _) hcol).not_gt hneg)
  refine ⟨fun o => ε * w o, fun o => mul_nonneg hε0.le (hw0 o), fun r => ?_⟩
  have h := (M'.bestResponse_iff w none).mp hbr (some r)
  rw [hpay, hpay] at h
  simp only [M', E, Option.elim_none, Option.elim_some, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero] at h
  have : ∑ o, D r o * (ε * w o) = ε * ∑ o, D r o * w o := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by ring
  rw [this]
  linarith



end Proposition3

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- **Proposition 3** (monotone implementability). An action is implementable by a monotone
contract (up to tie-breaking) iff no convex combination of the other actions has a first-order
stochastically dominating distribution at a lower cost. -/
theorem proposition3 [LinearOrder O] (a : A) :
    MonotonelyImplementable M a ↔ ¬ HasCheaperDominatingRivalMixture M a := by
  classical
  constructor
  · rintro ⟨t, ht0, htm, hbr⟩ ⟨μ, hdom, hcost⟩
    have hle := Proposition3.sum_mul_le_of_firstOrderDominates hdom ht0 htm
    have hmix : ∑ o, expectedUtility (fun j => (M.law j.val).weights o) μ * t o =
        ∑ j, μ.weights j * M.payment t j.val := by
      simp only [expectedUtility, Model.payment, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun o _ => by ring
    have hbr' := (M.bestResponse_iff t a).1 hbr
    have havg : ∑ j, μ.weights j * (M.cost a - M.cost j.val) ≤
        ∑ j, μ.weights j * (M.payment t a - M.payment t j.val) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbr' j.val) (μ.nonneg j)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.total_of_fintype,
      one_mul] at havg
    have hpa : M.payment t a = ∑ o, (M.law a).weights o * t o := rfl
    unfold expectedUtility at hcost
    linarith
  · intro hno
    have hne : Nonempty O := (M.law a).nonempty
    -- Rows: the rival IC constraints, and `t k - t k' ≤ 0` for each pair `k < k'`.
    let D : {j : A // j ≠ a} ⊕ (O × O) → O → ℝ := Sum.elim
      (fun j o => (M.law j.val).weights o - (M.law a).weights o)
      (fun p o => if p.1 < p.2 then (if o = p.1 then 1 else 0) - (if o = p.2 then 1 else 0)
        else 0)
    let d : {j : A // j ≠ a} ⊕ (O × O) → ℝ := Sum.elim (fun j => M.cost j.val - M.cost a) 0
    have hD : ∀ r, ∑ o, D r o = 0 := by
      rintro (j | p)
      · simp [D, Finset.sum_sub_distrib]
      · by_cases hp : p.1 < p.2
        · simp [D, hp, Finset.sum_sub_distrib]
        · simp [D, hp]
    have H : ∀ y : {j : A // j ≠ a} ⊕ (O × O) → ℝ, (∀ r, 0 ≤ y r) →
        (∀ o, ∑ r, D r o * y r = 0) → 0 ≤ ∑ r, d r * y r := by
      intro y hy hcol
      by_contra! hneg
      simp only [Fintype.sum_sum_type, d, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at hneg
      set yl : {j : A // j ≠ a} → ℝ := fun j => y (Sum.inl j) with hyl
      have hyl0 : ∀ j, 0 ≤ yl j := fun j => hy _
      have hs : 0 < ∑ j, yl j := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hyl0 j) ?_
        intro h
        have hzero (j : {j : A // j ≠ a}) : yl j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hyl0 j)).1 h.symm j (Finset.mem_univ j)
        simp only [hyl] at hzero
        simp only [hzero, mul_zero, Finset.sum_const_zero, lt_self_iff_false] at hneg
      obtain ⟨μ, hμ⟩ := Proposition3.exists_stdSimplex_normalize yl hyl0 hs
      refine hno ⟨μ, fun m => ?_, ?_⟩
      · -- Upper tails: the pair rows only move mass downward, so the mixture dominates.
        have hcol' : ∀ o, ∑ i, ((M.law i.val).weights o - (M.law a).weights o) * yl i =
            -∑ p, D (Sum.inr p) o * y (Sum.inr p) := by
          intro o
          have h := hcol o
          rw [Fintype.sum_sum_type] at h
          exact eq_neg_of_add_eq_zero_left h
        have hp : ∀ p : O × O, ∑ o with m ≤ o, D (Sum.inr p) o ≤ 0 := by
          rintro ⟨k, k'⟩
          simp only [D, Sum.elim_inr]
          split_ifs with hkk
          · rw [Finset.sum_sub_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with h1 h2 h2 <;> first | exact absurd (h1.trans hkk.le) h2 | norm_num
          · simp
        have hsum : 0 ≤ ∑ o with m ≤ o,
            ∑ i, ((M.law i.val).weights o - (M.law a).weights o) * yl i := by
          rw [Finset.sum_congr rfl (fun o _ => hcol' o), Finset.sum_neg_distrib, neg_nonneg,
            Finset.sum_comm]
          refine Finset.sum_nonpos fun p _ => ?_
          rw [← Finset.sum_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (hp p) (hy _)
        have hexp : ∀ o, ∑ i, ((M.law i.val).weights o - (M.law a).weights o) * yl i =
            ∑ i, yl i * (M.law i.val).weights o - (M.law a).weights o * ∑ i, yl i := by
          intro o
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [Finset.sum_congr rfl (fun o _ => hexp o), Finset.sum_sub_distrib,
          ← Finset.sum_mul] at hsum
        simp only [hμ, div_eq_mul_inv]
        rw [← Finset.sum_mul, ← div_eq_mul_inv, le_div_iff₀ hs]
        linarith
      · rw [hμ, div_lt_iff₀ hs, Finset.mul_sum]
        have h : ∑ j, (M.cost j.val - M.cost a) * yl j < 0 := hneg
        have e : ∑ j, (M.cost j.val - M.cost a) * yl j =
            ∑ i, yl i * M.cost i.val - ∑ j, M.cost a * yl j := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        linarith
    obtain ⟨w, hw0, hwD⟩ := Proposition3.farkas_of_rowSum_eq_zero D d hD H
    refine ⟨w, hw0, fun k k' hkk' => ?_, (M.bestResponse_iff w a).2 fun j => ?_⟩
    · rcases hkk'.lt_or_eq with hlt | heq
      · have h := hwD (Sum.inr (k, k'))
        simp [D, d, hlt, sub_mul, Finset.sum_sub_distrib, ite_mul] at h
        linarith
      · rw [heq]
    · by_cases hj : j = a
      · subst hj
        simp
      · have h := hwD (Sum.inl ⟨j, hj⟩)
        simp only [D, d, Sum.elim_inl, sub_mul, Finset.sum_sub_distrib] at h
        simp only [Model.payment, expectedUtility]
        linarith

end

end LinearContractTheory
