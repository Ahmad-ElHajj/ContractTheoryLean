/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT Lemma 3: restricting to affine contracts (§4)

Blueprint: `blueprint/Lemma3.md`.
The statement is identical to `lemma3` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory.Lemma3

/-! ### Two-point laws -/

section TwoPoint

variable {O : Type*} [Fintype O]

/-- Under a two-point law on `{o, o'}`, a function that is nonnegative at `o` and `o'` has
nonnegative expectation. -/
theorem expectedUtility_twoPoint_nonneg (d x : O → ℝ) {o o' : O} {R : ℝ} (hlt : x o < x o')
    (h₁ : x o ≤ R) (h₂ : R ≤ x o') (hd : 0 ≤ d o) (hd' : 0 ≤ d o') :
    0 ≤ expectedUtility d (twoPoint x o o' R hlt h₁ h₂) := by
  rw [expectedUtility_twoPoint]
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 h₂) hd)
    (mul_nonneg (sub_nonneg.2 h₁) hd')) (sub_pos.2 hlt).le

/-- Under a two-point law on `{o, o'}`, a function that is nonpositive at `o` and `o'` has
nonpositive expectation. -/
theorem expectedUtility_twoPoint_nonpos (d x : O → ℝ) {o o' : O} {R : ℝ} (hlt : x o < x o')
    (h₁ : x o ≤ R) (h₂ : R ≤ x o') (hd : d o ≤ 0) (hd' : d o' ≤ 0) :
    expectedUtility d (twoPoint x o o' R hlt h₁ h₂) ≤ 0 := by
  rw [expectedUtility_twoPoint]
  exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₂) hd)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) hd')) (sub_pos.2 hlt).le

/-- A two-point law on `{o, o'}` whose first point has `x o = 0`: the expectation of `d` is the
chord `d o + (d o' − d o) / x o' · R`. -/
theorem expectedUtility_twoPoint_of_eq_zero (d x : O → ℝ) {o o' : O} {R : ℝ} (hlt : x o < x o')
    (h₁ : x o ≤ R) (h₂ : R ≤ x o') (hx : x o = 0) :
    expectedUtility d (twoPoint x o o' R hlt h₁ h₂) = d o + (d o' - d o) / x o' * R := by
  have hpos : 0 < x o' := hx ▸ hlt
  rw [expectedUtility_twoPoint, hx, sub_zero, sub_zero]
  field_simp
  ring

/-- DRT's `F''`: the law with mean `R` supported on `{o₁, j}` if `R ≤ x j`, and on `{j, oₘ}`
otherwise. -/
noncomputable def splitLaw (x : O → ℝ) (o₁ j oₘ : O) (R : ℝ) (h1j : x o₁ < x j)
    (hjm : x j < x oₘ) (h₁ : x o₁ ≤ R) (h₂ : R ≤ x oₘ) : StdSimplex ℝ O :=
  if h : R ≤ x j then twoPoint x o₁ j R h1j h₁ h else twoPoint x j oₘ R hjm (not_le.1 h).le h₂

/-- `splitLaw` has mean `R`. -/
theorem expectedUtility_splitLaw_mean (x : O → ℝ) (o₁ j oₘ : O) (R : ℝ) (h1j : x o₁ < x j)
    (hjm : x j < x oₘ) (h₁ : x o₁ ≤ R) (h₂ : R ≤ x oₘ) :
    expectedUtility x (splitLaw x o₁ j oₘ R h1j hjm h₁ h₂) = R := by
  unfold splitLaw
  split_ifs <;> exact expectedUtility_twoPoint_mean _ _ _ _ _ _ _

/-- Under `splitLaw`, a function nonnegative at `o₁`, `j` and `oₘ` has nonnegative
expectation. -/
theorem expectedUtility_splitLaw_nonneg (d x : O → ℝ) (o₁ j oₘ : O) (R : ℝ) (h1j : x o₁ < x j)
    (hjm : x j < x oₘ) (h₁ : x o₁ ≤ R) (h₂ : R ≤ x oₘ) (hd₁ : 0 ≤ d o₁) (hdj : 0 ≤ d j)
    (hdm : 0 ≤ d oₘ) : 0 ≤ expectedUtility d (splitLaw x o₁ j oₘ R h1j hjm h₁ h₂) := by
  unfold splitLaw
  split_ifs
  · exact expectedUtility_twoPoint_nonneg _ _ _ _ _ hd₁ hdj
  · exact expectedUtility_twoPoint_nonneg _ _ _ _ _ hdj hdm

/-- Under `splitLaw`, a function nonpositive at `o₁`, `j` and `oₘ` has nonpositive
expectation. -/
theorem expectedUtility_splitLaw_nonpos (d x : O → ℝ) (o₁ j oₘ : O) (R : ℝ) (h1j : x o₁ < x j)
    (hjm : x j < x oₘ) (h₁ : x o₁ ≤ R) (h₂ : R ≤ x oₘ) (hd₁ : d o₁ ≤ 0) (hdj : d j ≤ 0)
    (hdm : d oₘ ≤ 0) : expectedUtility d (splitLaw x o₁ j oₘ R h1j hjm h₁ h₂) ≤ 0 := by
  unfold splitLaw
  split_ifs
  · exact expectedUtility_twoPoint_nonpos _ _ _ _ _ hd₁ hdj
  · exact expectedUtility_twoPoint_nonpos _ _ _ _ _ hdj hdm

end TwoPoint

/-! ### Ambiguous settings -/

section Ambiguous

variable {A O : Type*} [Fintype A] [Fintype O] {S : AmbiguousSetting A O}

omit [Fintype A] in
/-- Mixing two compatible families action by action gives a compatible family. -/
theorem compatible_ite [DecidableEq A] {F G : A → StdSimplex ℝ O} (hF : S.Compatible F)
    (hG : S.Compatible G) (i : A) : S.Compatible fun k => if k = i then F k else G k := by
  intro k
  dsimp only
  split_ifs
  exacts [hF k, hG k]

/-- A limited-liability affine contract implements the same action under every compatible
family. -/
theorem exists_implements_affineContract (hS : S.IsAmbiguous) {α₀ α₁ : ℝ} (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁) :
    ∃ i, ∀ F, S.Compatible F → Implements (S.toModel F) (S.affineContract α₀ α₁) i := by
  obtain ⟨F₀, hF₀⟩ := hS.2.2.2.1
  obtain ⟨i, hi⟩ := exists_implements (t := S.affineContract α₀ α₁)
    (AmbiguousSetting.isSetting_toModel hS hF₀).hasZeroCostAction
    (fun j => add_nonneg h₀ (mul_nonneg h₁ (hS.2.1 j)))
  exact ⟨i, fun F hF => (AmbiguousSetting.implements_affineContract_congr hF₀ hF α₀ α₁ i).1 hi⟩

/-- Payment-shift comparison with an affine contract (DRT Claims 1, 3, 4): if the affine contract
implements `i` under `F`, and the expectation of `t − affine` under `F` is largest at `i` and
nonnegative there, then `t` gives the principal at most the affine contract's payoff. -/
theorem payoff_le_affineContract (hS : S.IsAmbiguous) {F : A → StdSimplex ℝ O}
    (hF : S.Compatible F) {t : O → ℝ} (ht : Model.LimitedLiability t) {α₀ α₁ : ℝ} {i : A}
    (hi : Implements (S.toModel F) (S.affineContract α₀ α₁) i)
    (hΔ : ∀ k, expectedUtility (t - S.affineContract α₀ α₁) (F k) ≤
      expectedUtility (t - S.affineContract α₀ α₁) (F i))
    (h0 : 0 ≤ expectedUtility (t - S.affineContract α₀ α₁) (F i)) :
    payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineContract α₀ α₁) := by
  have hpay : ∀ k, (S.toModel F).payment t k - (S.toModel F).payment (S.affineContract α₀ α₁) k =
      expectedUtility (t - S.affineContract α₀ α₁) (F k) := fun k => by
    rw [← payment_sub]
    rfl
  refine payoff_le_of_payment_shift (AmbiguousSetting.isSetting_toModel hS hF).hasZeroCostAction
    hi ht (fun k => ?_) ?_
  · rw [hpay, hpay]
    exact hΔ k
  · rw [hpay]
    exact h0

end Ambiguous

end LinearContractTheory.Lemma3

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- **Lemma 3.** In an ambiguous setting, for every limited-liability contract `t` there are
compatible distributions `F` and an affine contract with `α₀, α₁ ≥ 0` whose payoff under `F` is
at least that of `t`. -/
theorem lemma3 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) (t : O → ℝ)
    (ht : Model.LimitedLiability t) :
    ∃ F, S.Compatible F ∧ ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧
      payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.affineContract α₀ α₁) := by
  classical
  obtain ⟨o₁, oₘ, hx₁, hxm, hmax, hRm⟩ := S.exists_extreme_outcomes hS
  have h1m : S.reward o₁ < S.reward oₘ := by rw [hx₁]; exact hxm
  have hR0 : ∀ a, S.reward o₁ ≤ S.expReward a := fun a => by
    rw [hx₁]; exact S.expReward_nonneg a
  -- DRT's `F'`: each `F'_a` is supported on `{o₁, oₘ}` with mean `R_a`
  set F' : A → StdSimplex ℝ O := fun a => twoPoint S.reward o₁ oₘ (S.expReward a) h1m (hR0 a)
    (hRm a)
  have hF' : S.Compatible F' := fun a => expectedUtility_twoPoint_mean _ _ _ _ _ _ _
  have hF'eu : ∀ (d : O → ℝ) a, expectedUtility d (F' a) =
      d o₁ + (d oₘ - d o₁) / S.reward oₘ * S.expReward a := fun d a =>
    Lemma3.expectedUtility_twoPoint_of_eq_zero _ _ _ _ _ hx₁
  rcases lt_or_ge (t oₘ) (t o₁) with hlt | hle
  · -- Claim 1: `t₁ > t_m`; the zero contract does at least as well under `F'`
    refine ⟨F', hF', 0, 0, le_rfl, le_rfl, ?_⟩
    obtain ⟨i, hi⟩ := Lemma3.exists_implements_affineContract hS (le_refl (0 : ℝ)) le_rfl
    have hi' := hi F' hF'
    -- the action implemented by the zero contract has zero cost, hence the lowest reward
    have hci : S.cost i = 0 := by
      obtain ⟨z, hz⟩ := hS.2.2.2.2.1.2.2
      have h := hi'.1.1 z
      simp only [Model.agentUtility, AmbiguousSetting.payment_affineContract hF',
        AmbiguousSetting.cost_toModel, hz] at h
      linarith [S.cost_nonneg i]
    have hRi : ∀ k, S.expReward i ≤ S.expReward k :=
      hS.2.2.2.2.1.1.reward_le_of_cost_eq_zero S.cost_nonneg hci
    have hd : ∀ o, (t - S.affineContract 0 0) o = t o := fun o => by
      simp [AmbiguousSetting.affineContract]
    refine Lemma3.payoff_le_affineContract hS hF' ht hi' (fun k => ?_) ?_
    · rw [hF'eu, hF'eu, hd, hd]
      have hs : (t oₘ - t o₁) / S.reward oₘ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hlt.le) hxm.le
      nlinarith [hRi k]
    · exact le_expectedUtility_of_forall_le (fun o => by rw [hd]; exact ht o) _
  · -- otherwise compare with the line `l₁` through `(x₁, t₁)` and `(x_m, t_m)`
    set α₀ := t o₁
    set α₁ := (t oₘ - t o₁) / S.reward oₘ with hα₁
    have h₀ : 0 ≤ α₀ := ht o₁
    have h₁ : 0 ≤ α₁ := div_nonneg (sub_nonneg.2 hle) hxm.le
    set d := t - S.affineContract α₀ α₁
    have hd : ∀ o, d o = t o - (α₀ + α₁ * S.reward o) := fun o => rfl
    have hd₁ : d o₁ = 0 := by rw [hd, hx₁]; ring
    have hdm : d oₘ = 0 := by
      rw [hd, hα₁]
      field_simp
      ring
    -- `t` and `l₁` agree off the support of `F'`
    have hF'd : ∀ a, expectedUtility d (F' a) = 0 := fun a => by
      rw [hF'eu, hd₁, hdm]; ring
    obtain ⟨i, hi⟩ := Lemma3.exists_implements_affineContract hS h₀ h₁
    -- an outcome off the line `l₁` lies strictly between `o₁` and `oₘ`
    have hbetween : ∀ j, d j ≠ 0 → S.reward o₁ < S.reward j ∧ S.reward j < S.reward oₘ := by
      intro j hj
      have hj₁ : j ≠ o₁ := fun h => hj (h ▸ hd₁)
      have hjm : j ≠ oₘ := fun h => hj (h ▸ hdm)
      have hinj := hS.2.2.1
      refine ⟨?_, lt_of_le_of_ne (hmax j) fun h => hjm (hinj h)⟩
      rw [hx₁]
      exact lt_of_le_of_ne (hS.2.1 j) fun h => hj₁ (hinj (h.symm.trans hx₁.symm))
    by_cases hpos : ∃ j, 0 < d j
    · -- Claim 3: some point lies above `l₁`; use `F''` at `i` and `F'` elsewhere
      obtain ⟨j, hj⟩ := hpos
      obtain ⟨h1j, hjm⟩ := hbetween j hj.ne'
      set F'' : A → StdSimplex ℝ O := fun a =>
        Lemma3.splitLaw S.reward o₁ j oₘ (S.expReward a) h1j hjm (hR0 a) (hRm a)
      have hF'' : S.Compatible F'' := fun a =>
        Lemma3.expectedUtility_splitLaw_mean _ _ _ _ _ _ _ _ _
      set F : A → StdSimplex ℝ O := fun k => if k = i then F'' k else F' k with hF_def
      have hF : S.Compatible F := Lemma3.compatible_ite hF'' hF' i
      have hFi : expectedUtility d (F i) = expectedUtility d (F'' i) := by
        rw [hF_def]; dsimp only; rw [ite_eq_left rfl]
      have h0 : 0 ≤ expectedUtility d (F i) := by
        rw [hFi]
        exact Lemma3.expectedUtility_splitLaw_nonneg _ _ _ _ _ _ _ _ _ _ hd₁.ge hj.le hdm.ge
      refine ⟨F, hF, α₀, α₁, h₀, h₁,
        Lemma3.payoff_le_affineContract hS hF ht (hi F hF) (fun k => ?_) h0⟩
      by_cases hk : k = i
      · rw [hk]
      · have hFk : expectedUtility d (F k) = 0 := by
          rw [hF_def]; dsimp only; rw [ite_eq_right hk]; exact hF'd k
        exact hFk.le.trans h0
    · simp only [not_exists, not_lt] at hpos
      by_cases hneg : ∃ j, d j < 0
      · -- Claim 4: some point lies below `l₁`; use `F'` at `i` and `F''` elsewhere
        obtain ⟨j, hj⟩ := hneg
        obtain ⟨h1j, hjm⟩ := hbetween j hj.ne
        set F'' : A → StdSimplex ℝ O := fun a =>
          Lemma3.splitLaw S.reward o₁ j oₘ (S.expReward a) h1j hjm (hR0 a) (hRm a)
        have hF'' : S.Compatible F'' := fun a =>
          Lemma3.expectedUtility_splitLaw_mean _ _ _ _ _ _ _ _ _
        set F : A → StdSimplex ℝ O := fun k => if k = i then F' k else F'' k with hF_def
        have hF : S.Compatible F := Lemma3.compatible_ite hF' hF'' i
        have hFi : expectedUtility d (F i) = 0 := by
          rw [hF_def]; dsimp only; rw [ite_eq_left rfl]; exact hF'd i
        refine ⟨F, hF, α₀, α₁, h₀, h₁,
          Lemma3.payoff_le_affineContract hS hF ht (hi F hF) (fun k => ?_) hFi.ge⟩
        rw [hFi]
        by_cases hk : k = i
        · rw [hk, hFi]
        · rw [hF_def]; dsimp only; rw [ite_eq_right hk]
          exact Lemma3.expectedUtility_splitLaw_nonpos _ _ _ _ _ _ _ _ _ _ hd₁.le hj.le hdm.le
      · -- `t` is the affine contract `l₁` itself
        simp only [not_exists, not_lt] at hneg
        have hteq : t = S.affineContract α₀ α₁ := by
          funext o
          have h := le_antisymm (hpos o) (hneg o)
          rw [hd] at h
          simp only [AmbiguousSetting.affineContract]
          linarith
        exact ⟨F', hF', α₀, α₁, h₀, h₁, by rw [hteq]⟩

end

end LinearContractTheory
