/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi

/-!
# main.tex Prop 5: curved contracts with few outcomes (§2)

Source: main.tex §2, Proposition 5 (a)–(c) and its last sentence (two readings).
Blueprint: `blueprint/curved/PropSmallM.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_small_m_a`: not flagged (main.tex's claim).
* `prop_small_m_b`: not flagged (main.tex's claim).
* `prop_small_m_c`: not flagged (main.tex's claim).
* `prop_small_m_strict`: not flagged (main.tex's claim).
* `prop_small_m_strict_b`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 5(a) (`m ≤ 3`).** With `m = 2` outcomes and `x_1 = 0 < x_2`: curved contracts
`=` linear contracts `= {t : t_1 = 0, t_2 ≥ 0}`, and `λ` is redundant (each curvature alone gives
the whole family). -/
def prop_small_m_a : Prop :=
  ∀ x : Fin 2 → ℝ, x 0 = 0 → 0 < x 1 →
    curvedContractSet x = linearContractSet x ∧
      linearContractSet x = {t | t 0 = 0 ∧ 0 ≤ t 1} ∧
      ∀ lam : ℝ,
        {t | ∃ α : ℝ, 0 ≤ α ∧ t = fun j => α * curvedTransform lam (x j)} = curvedContractSet x

theorem prop_small_m_a_verdict : prop_small_m_a := by
  intro x hx0 hx1
  have hL : ∀ lam : ℝ, {t : Fin 2 → ℝ | t 0 = 0 ∧ 0 ≤ t 1} ⊆
      {t | ∃ α : ℝ, 0 ≤ α ∧ t = fun j => α * curvedTransform lam (x j)} := by
    rintro lam t ⟨ht0, ht1⟩
    have hφ : 0 < curvedTransform lam (x 1) := curvedTransform_pos hx1
    refine ⟨t 1 / curvedTransform lam (x 1), div_nonneg ht1 hφ.le, funext fun j => ?_⟩
    fin_cases j
    · simp [hx0, ht0, curvedTransform_zero_right]
    · simp only [Fin.mk_one]
      field_simp
  have hC : curvedContractSet x ⊆ {t : Fin 2 → ℝ | t 0 = 0 ∧ 0 ≤ t 1} := by
    rintro t ⟨α, lam, hα, rfl⟩
    exact ⟨by simp [hx0, curvedTransform_zero_right],
      mul_nonneg hα (curvedTransform_nonneg hx1.le)⟩
  have hS : ∀ lam : ℝ, {t | ∃ α : ℝ, 0 ≤ α ∧ t = fun j => α * curvedTransform lam (x j)} ⊆
      curvedContractSet x := by
    rintro lam t ⟨α, hα, rfl⟩
    exact ⟨α, lam, hα, rfl⟩
  have hlin : linearContractSet x = {t : Fin 2 → ℝ | t 0 = 0 ∧ 0 ≤ t 1} := by
    apply Set.Subset.antisymm
    · rintro t ⟨α, hα, rfl⟩
      exact ⟨by simp [hx0], mul_nonneg hα hx1.le⟩
    · intro t ht
      obtain ⟨α, hα, h⟩ := hL 0 ht
      exact ⟨α, hα, by simpa [curvedTransform_zero_left] using h⟩
  refine ⟨?_, hlin, fun lam => Set.Subset.antisymm (hS lam) (hC.trans (hL lam))⟩
  rw [hlin]
  exact Set.Subset.antisymm hC ((hL 0).trans (hS 0))

/-- **main.tex Prop 5(b).** With `m = 2` and `0 < x_1 < x_2`: curved contracts
`= {t : 0 < t_1 < t_2} ∪ {0}`. -/
def prop_small_m_b : Prop :=
  ∀ x : Fin 2 → ℝ, 0 < x 0 → x 0 < x 1 →
    curvedContractSet x = {t | 0 < t 0 ∧ t 0 < t 1} ∪ {0}

theorem prop_small_m_b_verdict : prop_small_m_b := by
  intro x hx0 hx01
  have hx1 : 0 < x 1 := hx0.trans hx01
  apply Set.Subset.antisymm
  · rintro t ⟨α, lam, hα, rfl⟩
    rcases hα.eq_or_lt with rfl | hα
    · right
      funext j
      simp
    · left
      exact ⟨mul_pos hα (curvedTransform_pos hx0),
        mul_lt_mul_of_pos_left (strictMono_curvedTransform lam hx01) hα⟩
  · rintro t (⟨ht0, ht01⟩ | ht)
    · have ht1 : 0 < t 1 := ht0.trans ht01
      obtain ⟨lam, hlam⟩ := exists_curvedTransform_ratio hx0 hx01 (div_pos ht0 ht1)
        ((div_lt_one ht1).2 ht01)
      have hφ : 0 < curvedTransform lam (x 1) := curvedTransform_pos hx1
      refine ⟨t 1 / curvedTransform lam (x 1), lam, div_nonneg ht1.le hφ.le, funext fun j => ?_⟩
      fin_cases j
      · simp only [Fin.zero_eta]
        rw [div_eq_div_iff hφ.ne' ht1.ne'] at hlam
        field_simp
        linarith
      · simp only [Fin.mk_one]
        field_simp
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      exact ⟨0, 0, le_rfl, by funext j; simp⟩

/-- **main.tex Prop 5(c).** With `m = 3` and `0 = x_1 < x_2 < x_3`: curved contracts
`= {t : t_1 = 0 < t_2 < t_3} ∪ {0}`. -/
def prop_small_m_c : Prop :=
  ∀ x : Fin 3 → ℝ, x 0 = 0 → x 0 < x 1 → x 1 < x 2 →
    curvedContractSet x = {t | t 0 = 0 ∧ 0 < t 1 ∧ t 1 < t 2} ∪ {0}

theorem prop_small_m_c_verdict : prop_small_m_c := by
  intro x hx0 hx01 hx12
  have hx1 : 0 < x 1 := hx0 ▸ hx01
  have hx2 : 0 < x 2 := hx1.trans hx12
  apply Set.Subset.antisymm
  · rintro t ⟨α, lam, hα, rfl⟩
    rcases hα.eq_or_lt with rfl | hα
    · right
      funext j
      simp
    · left
      exact ⟨by simp [hx0, curvedTransform_zero_right], mul_pos hα (curvedTransform_pos hx1),
        mul_lt_mul_of_pos_left (strictMono_curvedTransform lam hx12) hα⟩
  · rintro t (⟨ht0, ht1, ht12⟩ | ht)
    · have ht2 : 0 < t 2 := ht1.trans ht12
      obtain ⟨lam, hlam⟩ := exists_curvedTransform_ratio hx1 hx12 (div_pos ht1 ht2)
        ((div_lt_one ht2).2 ht12)
      have hφ : 0 < curvedTransform lam (x 2) := curvedTransform_pos hx2
      refine ⟨t 2 / curvedTransform lam (x 2), lam, div_nonneg ht2.le hφ.le, funext fun j => ?_⟩
      fin_cases j
      · simp [hx0, ht0, curvedTransform_zero_right]
      · simp only [Fin.mk_one]
        rw [div_eq_div_iff hφ.ne' ht2.ne'] at hlam
        field_simp
        linarith
      · simp only [Fin.reduceFinMk]
        field_simp
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      exact ⟨0, 0, le_rfl, by funext j; simp⟩

/-- **main.tex Prop 5, last sentence (literal reading).** With distinct (nonnegative) rewards, for
`m ≥ 4` outcomes, or `m = 3` with `x_1 > 0` (all rewards positive), the curved family is a strict
subset of the monotone contracts.

**Two readings** are stated. This one compares with all monotone contracts
(`monotoneContractSet`: nonnegative and weakly monotone in the reward). It is trivially true, and
for every `m ≥ 2`: the constant contract `1` is monotone but not curved as soon as two rewards
differ, so the hypothesis on `m` does no work. The contextual reading, under which Prop 5(a)–(c)
are exactly the cases of equality, is `prop_small_m_strict_b`. -/
def prop_small_m_strict : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) → curvedContractSet x ⊂ monotoneContractSet x

theorem prop_small_m_strict_verdict : prop_small_m_strict := by
  intro m x hx hinj hm
  have h3 : 3 ≤ m := by omega
  have hsub : curvedContractSet x ⊆ monotoneContractSet x := by
    rintro t ⟨α, lam, hα, rfl⟩
    exact ⟨fun j => mul_nonneg hα (curvedTransform_nonneg (hx j)),
      fun j j' h => mul_le_mul_of_nonneg_left (monotone_curvedTransform lam h) hα⟩
  refine (Set.ssubset_iff_of_subset hsub).2
    ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun _ _ _ => le_rfl⟩, ?_⟩
  rintro ⟨α, lam, -, h⟩
  have e0 := congrFun h ⟨0, by omega⟩
  have e1 := congrFun h ⟨1, by omega⟩
  have hα : α ≠ 0 := by rintro rfl; simp at e0
  have hφ := mul_left_cancel₀ hα (e0.symm.trans e1)
  have := hinj ((strictMono_curvedTransform lam).injective hφ)
  simp [Fin.ext_iff] at this

/-- **main.tex Prop 5, last sentence (contextual reading).** With distinct (nonnegative) rewards,
for `m ≥ 4` outcomes, or `m = 3` with `x_1 > 0` (all rewards positive), the curved family is a
strict subset of the contracts that are **strictly** monotone in the reward, pay `0` at
reward `0` and a positive amount at every positive reward, together with the zero contract.

**Two readings** are stated; the literal one is `prop_small_m_strict`. This one follows the
context (auditor D, round 1): Prop 5 is titled "curved contracts are *everything* when `m ≤ 3`",
its parts (a)–(c) identify the curved family with exactly this class (`{t_1 = 0 < t_2 < t_3} ∪ {0}`
and so on), and the §9 summary says curved contracts "coincide with (strictly) monotone contracts
when `m ≤ 3` with a zero outcome". So "a strict subset" contrasts with those cases of equality.
The class requires a positive payment at every positive reward (audit round 2, auditors B, D, E):
without it, `(−1, 0, 1)` at `x = (1, 2, 3)` would witness the strict inclusion trivially, and
Prop 5(b) would not be a case of equality. With it, Prop 5(a)–(c) are exactly the equality
cases. -/
def prop_small_m_strict_b : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) →
      curvedContractSet x ⊂
        {t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
          ∀ j j', x j < x j' → t j < t j'} ∪ {0}

theorem prop_small_m_strict_b_verdict : prop_small_m_strict_b := by
  intro m x hx hinj hm
  have h3 : 3 ≤ m := by omega
  have hsub : curvedContractSet x ⊆
      {t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
        ∀ j j', x j < x j' → t j < t j'} ∪ {0} := by
    rintro t ⟨α, lam, hα, rfl⟩
    rcases hα.eq_or_lt with rfl | hα
    · right
      funext j
      simp
    · left
      refine ⟨fun j hj => by simp [hj, curvedTransform_zero_right],
        fun j hj => mul_pos hα (curvedTransform_pos hj),
        fun j j' h => mul_lt_mul_of_pos_left (strictMono_curvedTransform lam h) hα⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, hc⟩ := Finite.exists_max x
  -- the top reward is positive
  have hxc : 0 < x c := by
    have hne : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := fun h => by
      have := hinj h
      simp [Fin.ext_iff] at this
    rcases (hx ⟨0, by omega⟩).eq_or_lt with h0 | h0
    · exact lt_of_lt_of_le (lt_of_le_of_ne (hx _) (fun h => hne (h0.symm.trans h)))
        (hc ⟨1, by omega⟩)
    · exact h0.trans_le (hc _)
  set t : Fin m → ℝ := fun j => x j + if j = c then 1 else 0 with ht
  have htj : ∀ j, j ≠ c → t j = x j := fun j hj => by simp [ht, hj]
  have htc : t c = x c + 1 := by simp [ht]
  have hxt : ∀ j, x j ≤ t j := fun j => by
    simp only [ht]
    split_ifs <;> linarith
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨t, Or.inl ⟨fun j hj => ?_, fun j hj => ?_,
    fun j j' h => ?_⟩, ?_⟩
  · have hjc : j ≠ c := fun h => by rw [h] at hj; linarith
    rw [htj j hjc, hj]
  · exact hj.trans_le (hxt j)
  · have hjc : j ≠ c := fun h' => by rw [h'] at h; linarith [hc j']
    rw [htj j hjc]
    exact h.trans_le (hxt j')
  -- two distinct positive rewards off the top index
  classical
  have hZ : (Finset.univ.filter fun j => x j = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hinj (ha.trans hb.symm)
  have hP : 3 ≤ (Finset.univ.filter fun j => ¬ x j = 0).card := by
    rcases hm with hm | ⟨rfl, hpos⟩
    · have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun j => x j = 0)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    · rw [Finset.filter_true_of_mem fun j _ => (hpos j).ne', Finset.card_univ, Fintype.card_fin]
  have hP' : 1 < ((Finset.univ.filter fun j => ¬ x j = 0).erase c).card := by
    have := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun j => ¬ x j = 0) (a := c)
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hP'
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have hxa : 0 < x a := lt_of_le_of_ne (hx a) (Ne.symm ha.2)
  have hxb : 0 < x b := lt_of_le_of_ne (hx b) (Ne.symm hb.2)
  -- `t` is not curved
  rintro ⟨α, lam, -, h⟩
  have key : ∀ j, j ≠ c → 0 < x j → α * curvedTransform (lam * x j) 1 = 1 := by
    intro j hjc hj
    have e := congrFun h j
    rw [htj j hjc, curvedTransform_eq_mul_one lam (x j)] at e
    have : x j * (α * curvedTransform (lam * x j) 1 - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hj.ne'
    · linarith
  have ka := key a ha.1 hxa
  have kb := key b hb.1 hxb
  have hα : α ≠ 0 := by rintro rfl; simp at ka
  have hg := strictMono_curvedTransform_one.injective (mul_left_cancel₀ hα (ka.trans kb.symm))
  have hlam : lam = 0 := by
    rcases mul_eq_mul_left_iff.1 hg with h' | h'
    · exact absurd (hinj h') hab
    · exact h'
  subst hlam
  simp only [zero_mul, curvedTransform_zero_left, mul_one] at ka
  have ec := congrFun h c
  rw [htc, ka, one_mul, curvedTransform_zero_left] at ec
  linarith

end CurvedContracts
