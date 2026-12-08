/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Phi

/-!
# main.tex Thm 17: deterministic outcomes (§5)

Source: main.tex §5, Theorem 17: main statement, equal spacing, (a)–(d).
Blueprint: `blueprint/curved/ThmDet.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_det`: not flagged (main.tex's claim).
* `thm_det_equal_spacing`: not flagged (main.tex's claim).
* `thm_det_a`: not flagged (main.tex's claim).
* `thm_det_b`: not flagged (main.tex's claim).
* `thm_det_c`: not flagged (main.tex's claim).
* `thm_det_d`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace ThmDet

/-! ### Helpers -/

/-- `ρ(λ) = φ_λ(d₁)/φ_{−λ}(d₂)` (the left-hand side of eq. (2)) is strictly increasing, for
`d₁, d₂ > 0`. -/
theorem strictMono_rho {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    StrictMono fun lam => curvedTransform lam d₁ / curvedTransform (-lam) d₂ := by
  intro a b hab
  have n1 := strictMono_curvedTransform_lam hd₁ hab
  have n2 := strictMono_curvedTransform_lam hd₂ (neg_lt_neg hab)
  have pa : 0 < curvedTransform a d₁ := curvedTransform_pos hd₁
  have pb : 0 < curvedTransform (-b) d₂ := curvedTransform_pos hd₂
  simp only at n1 n2 ⊢
  rw [div_lt_div_iff₀ (curvedTransform_pos hd₂) (curvedTransform_pos hd₂)]
  nlinarith [mul_lt_mul_of_pos_right n1 pb, mul_lt_mul_of_pos_left n2 (pa.trans n1)]

/-- Eq. (2) has a unique solution: `ρ` is continuous, strictly increasing, below any `C > 0` near
`−∞` and above it near `+∞`. -/
theorem existsUnique_rho {d₁ d₂ C : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hC : 0 < C) :
    ∃! lam : ℝ, curvedTransform lam d₁ / curvedTransform (-lam) d₂ = C := by
  have hcont : Continuous fun lam => curvedTransform lam d₁ / curvedTransform (-lam) d₂ :=
    (continuous_curvedTransform_lam d₁).div
      ((continuous_curvedTransform_lam d₂).comp continuous_neg)
      fun lam => (curvedTransform_pos hd₂).ne'
  have hlo : ∃ a, curvedTransform a d₁ / curvedTransform (-a) d₂ ≤ C := by
    have h1 : ∀ᶠ l in atBot, curvedTransform l d₁ ≤ C :=
      (tendsto_curvedTransform_atBot hd₁).eventually (ge_mem_nhds hC)
    have h2 : ∀ᶠ l in atBot, 1 ≤ curvedTransform (-l) d₂ :=
      ((tendsto_curvedTransform_atTop hd₂).comp tendsto_neg_atBot_atTop).eventually
        (eventually_ge_atTop 1)
    obtain ⟨a, ha1, ha2⟩ := (h1.and h2).exists
    refine ⟨a, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hhi : ∃ b, C ≤ curvedTransform b d₁ / curvedTransform (-b) d₂ := by
    have h1 : ∀ᶠ l in atTop, C ≤ curvedTransform l d₁ :=
      (tendsto_curvedTransform_atTop hd₁).eventually (eventually_ge_atTop C)
    have h2 : ∀ᶠ l in atTop, curvedTransform (-l) d₂ ≤ 1 :=
      ((tendsto_curvedTransform_atBot hd₂).comp tendsto_neg_atTop_atBot).eventually
        (ge_mem_nhds one_pos)
    obtain ⟨b, hb1, hb2⟩ := (h1.and h2).exists
    refine ⟨b, ?_⟩
    have hp : 0 < curvedTransform (-b) d₂ := curvedTransform_pos hd₂
    rw [le_div_iff₀ hp]
    nlinarith
  obtain ⟨lam, hlam⟩ := mem_range_of_exists_le_of_exists_ge hcont hlo hhi
  exact ⟨lam, hlam, fun μ hμ => (strictMono_rho hd₁ hd₂).injective (hμ.trans hlam.symm)⟩

/-- Equal spacing: `φ_λ(d)/φ_{−λ}(d) = e^{λ d}` for `d ≠ 0`. -/
theorem ratio_self {d : ℝ} (hd : d ≠ 0) (lam : ℝ) :
    curvedTransform lam d / curvedTransform (-lam) d = Real.exp (lam * d) := by
  have h := curvedTransform_add lam (-d) d
  rw [neg_add_cancel, curvedTransform_zero_right, curvedTransform_neg_right] at h
  have hne : curvedTransform (-lam) d ≠ 0 := curvedTransform_eq_zero_iff.not.2 hd
  rw [div_eq_iff hne]
  linear_combination -h

/-- `r(λ) = φ_λ(a)/φ_λ(b) ∈ [0, 1)` for `0 ≤ a < b`. -/
theorem ratio_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (lam : ℝ) :
    0 ≤ curvedTransform lam a / curvedTransform lam b ∧
      curvedTransform lam a / curvedTransform lam b < 1 := by
  have hb : 0 < curvedTransform lam b := curvedTransform_pos (ha.trans_lt hab)
  exact ⟨div_nonneg (curvedTransform_nonneg ha) hb.le,
    (div_lt_one hb).2 (strictMono_curvedTransform lam hab)⟩

/-- `λ ↦ φ_λ(a)/φ_λ(b)` is antitone for `0 ≤ a < b` (constant `0` if `a = 0`; Prop 2(h)). -/
theorem ratio_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Antitone fun lam => curvedTransform lam a / curvedTransform lam b := by
  rcases ha.eq_or_lt with rfl | hpos
  · intro l l' _
    simp [curvedTransform_zero_right]
  · exact (strictAnti_curvedTransform_ratio hpos hab).antitone

/-- The term `C/(1 − φ_λ(a)/φ_λ(b))` of `detPayment` is antitone in `λ` (`C ≥ 0`, `0 ≤ a < b`). -/
theorem term_antitone {a b C : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hab : a < b) :
    Antitone fun lam => C / (1 - curvedTransform lam a / curvedTransform lam b) := by
  intro l l' hll'
  exact div_le_div_of_nonneg_left hC (sub_pos.2 (ratio_mem ha hab l).2)
    (by linarith [ratio_antitone ha hab hll'])

/-- The term `C/(1 − φ_λ(a)/φ_λ(b))` is strictly decreasing in `λ` (`C > 0`, `0 < a < b`). -/
theorem term_strictAnti {a b C : ℝ} (hC : 0 < C) (ha : 0 < a) (hab : a < b) :
    StrictAnti fun lam => C / (1 - curvedTransform lam a / curvedTransform lam b) := by
  intro l l' hll'
  exact div_lt_div_of_pos_left hC (sub_pos.2 (ratio_mem ha.le hab l).2)
    (by linarith [strictAnti_curvedTransform_ratio ha hab hll'])

variable {n : ℕ} {O : Type*} [Fintype O] {M : Model (Fin (n + 1)) O} {y : Fin (n + 1) → ℝ}

/-- Under a deterministic technology, the expectation of `f(x)` under `a` is `f(y_a)`. -/
theorem payment_comp (hdet : IsDeterministic M y) (f : ℝ → ℝ) (a : Fin (n + 1)) :
    M.payment (fun j => f (M.reward j)) a = f (y a) := by
  simp only [Model.payment, expectedUtility]
  calc ∑ j, (M.law a).weights j * f (M.reward j) = ∑ j, (M.law a).weights j * f (y a) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hw : (M.law a).weights j = 0
          · rw [hw, zero_mul, zero_mul]
          · rw [hdet a j hw]
    _ = f (y a) := by rw [← Finset.sum_mul, (M.law a).total_of_fintype, one_mul]

theorem expTransfer_eq (hdet : IsDeterministic M y) (lam : ℝ) (a : Fin (n + 1)) :
    expTransfer M lam a = curvedTransform lam (y a) :=
  payment_comp hdet (curvedTransform lam) a

theorem expReward_eq (hdet : IsDeterministic M y) (a : Fin (n + 1)) : expReward M a = y a :=
  payment_comp hdet (fun x => x) a

theorem y_nonneg (h : IsDetSetting M y) (a : Fin (n + 1)) : 0 ≤ y a := by
  rw [← expReward_eq h.2.1]
  exact h.1.expReward_nonneg a

theorem cost_zero (h : IsDetSetting M y) : M.cost 0 = 0 := by
  obtain ⟨z, hz⟩ := h.1.hasZeroCostAction
  exact le_antisymm ((h.2.2.2.monotone (Fin.zero_le z)).trans hz.le) (M.cost_nonneg 0)

theorem cost_pos (h : IsDetSetting M y) {i : Fin (n + 1)} (hi : 0 < i) : 0 < M.cost i := by
  have := h.2.2.2 hi
  rwa [cost_zero h] at this

theorem y_pos (h : IsDetSetting M y) {i : Fin (n + 1)} (hi : 0 < i) : 0 < y i :=
  (y_nonneg h 0).trans_lt (h.2.2.1 hi)

theorem strictMono_expTransfer (h : IsDetSetting M y) (lam : ℝ) :
    StrictMono fun i => expTransfer M lam i := by
  simp only [expTransfer_eq h.2.1]
  exact (strictMono_curvedTransform lam).comp h.2.2.1

/-- The ratio of transfer differences is eq. (2)'s left-hand side:
`(Φ_l − Φ_i)/(Φ_i − Φ_k) = φ_λ(y_l − y_i)/φ_{−λ}(y_i − y_k)` (translation, `P1`, `P2`). -/
theorem ratio_eq (hdet : IsDeterministic M y) (lam : ℝ) (k i l : Fin (n + 1)) :
    (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) =
      curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) := by
  rw [expTransfer_eq hdet, expTransfer_eq hdet, expTransfer_eq hdet]
  have h1 := curvedTransform_add lam (y l - y i) (y i)
  have h2 := curvedTransform_add lam (-(y i - y k)) (y i)
  rw [sub_add_cancel] at h1
  rw [show -(y i - y k) + y i = y k by ring, curvedTransform_neg_right] at h2
  rw [show curvedTransform lam (y l) - curvedTransform lam (y i) =
      Real.exp (lam * y i) * curvedTransform lam (y l - y i) by linear_combination h1,
    show curvedTransform lam (y i) - curvedTransform lam (y k) =
      Real.exp (lam * y i) * curvedTransform (-lam) (y i - y k) by linear_combination -h2,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Action `0` (cost `0`) is a best response to the zero contract. -/
theorem bestResponse_zero (h : IsDetSetting M y) (lam : ℝ) :
    M.BestResponse (curvedWage M 0 lam) 0 :=
  (bestResponse_curvedWage_iff M lam).2 fun b => by
    rw [cost_zero h]
    linarith [M.cost_nonneg b]

/-- The first action is implemented at no cost: `P_1(λ) = 0`. -/
theorem minCurvedPayment_zero (h : IsDetSetting M y) (lam : ℝ) : minCurvedPayment M lam 0 = 0 := by
  have hleast : IsLeast {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) 0} 0 :=
    ⟨⟨le_rfl, bestResponse_zero h lam⟩, fun α hα => hα.1⟩
  rw [(minCurvedPayment_eq_of_isLeast M h.1.1 hleast).2, zero_mul]

end ThmDet

/-- **main.tex Thm 17 (deterministic outcomes), main statement.** If action `i` yields reward `y_i`
surely, `y_1 < ⋯ < y_n` and `0 = c_1 < ⋯ < c_n`, then `Λ_1 = Λ_n = ℝ`, and for `1 < i < n`,
`Λ_i = (−∞, λ̄_i]` with `λ̄_i = min_{k<i<l} λ_{kil}`, where `λ_{kil}` is the unique solution of
`φ_λ(y_l − y_i)/φ_{−λ}(y_i − y_k) = (c_l − c_i)/(c_i − c_k)` (eq. (2)). Actions are `Fin (n + 1)`:
`Λ_1` is `curvatureSet M 0` and `Λ_n` is `curvatureSet M (Fin.last n)`. -/
def thm_det : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      curvatureSet M 0 = Set.univ ∧ curvatureSet M (Fin.last n) = Set.univ ∧
      ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
        (∀ k l : Fin (n + 1), k < i → i < l → ∃! lam : ℝ,
          curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
            (M.cost l - M.cost i) / (M.cost i - M.cost k)) ∧
        ∃ lbar : ℝ, curvatureSet M i = Set.Iic lbar ∧
          IsLeast {lam | ∃ k l : Fin (n + 1), k < i ∧ i < l ∧
            curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
              (M.cost l - M.cost i) / (M.cost i - M.cost k)} lbar

theorem thm_det_verdict : thm_det := by
  intro n O _ M y h
  have hpair : ∀ lam i, lam ∈ curvatureSet M i ↔ ∀ k l : Fin (n + 1), k < i → i < l →
      curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) ≤
        (M.cost l - M.cost i) / (M.cost i - M.cost k) := by
    intro lam i
    rw [mem_curvatureSet_iff_pairwise M lam (ThmDet.strictMono_expTransfer h lam) h.2.2.2 i]
    simp only [ThmDet.ratio_eq h.2.1]
  refine ⟨?_, ?_, fun i hi0 hil => ?_⟩
  · exact Set.eq_univ_of_forall fun lam =>
      (hpair lam 0).2 fun k _ hk _ => absurd hk (Fin.not_lt_zero k)
  · exact Set.eq_univ_of_forall fun lam =>
      (hpair lam _).2 fun _ l _ hl => absurd hl (not_lt.2 (Fin.le_last l))
  · have hd : ∀ k l : Fin (n + 1), k < i → i < l → 0 < y l - y i ∧ 0 < y i - y k :=
      fun k l hk hl => ⟨sub_pos.2 (h.2.2.1 hl), sub_pos.2 (h.2.2.1 hk)⟩
    have hC : ∀ k l : Fin (n + 1), k < i → i < l →
        0 < (M.cost l - M.cost i) / (M.cost i - M.cost k) :=
      fun k l hk hl => div_pos (sub_pos.2 (h.2.2.2 hl)) (sub_pos.2 (h.2.2.2 hk))
    have hmono : ∀ k l : Fin (n + 1), k < i → i < l → StrictMono fun lam =>
        curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) :=
      fun k l hk hl => ThmDet.strictMono_rho (hd k l hk hl).1 (hd k l hk hl).2
    have hex : ∀ k l : Fin (n + 1), k < i → i < l → ∃! lam : ℝ,
        curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
          (M.cost l - M.cost i) / (M.cost i - M.cost k) :=
      fun k l hk hl => ThmDet.existsUnique_rho (hd k l hk hl).1 (hd k l hk hl).2 (hC k l hk hl)
    refine ⟨hex, ?_⟩
    have hfin : {lam | ∃ k l : Fin (n + 1), k < i ∧ i < l ∧
        curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
          (M.cost l - M.cost i) / (M.cost i - M.cost k)}.Finite := by
      refine (Set.finite_iUnion fun p : Fin (n + 1) × Fin (n + 1) =>
        Set.Subsingleton.finite (s := {lam | p.1 < i ∧ i < p.2 ∧
          curvedTransform lam (y p.2 - y i) / curvedTransform (-lam) (y i - y p.1) =
            (M.cost p.2 - M.cost i) / (M.cost i - M.cost p.1)}) ?_).subset ?_
      · intro a ha b hb
        exact (hmono _ _ ha.1 ha.2.1).injective (ha.2.2.trans hb.2.2.symm)
      · rintro lam ⟨k, l, hk, hl, he⟩
        exact Set.mem_iUnion.2 ⟨(k, l), hk, hl, he⟩
    obtain ⟨μ₀, hμ₀, -⟩ := hex 0 (Fin.last n) hi0 hil
    obtain ⟨lbar, hlbar, hmin⟩ :=
      Set.exists_min_image _ id hfin ⟨μ₀, 0, Fin.last n, hi0, hil, hμ₀⟩
    refine ⟨lbar, ?_, hlbar, fun x hx => hmin x hx⟩
    ext lam
    rw [hpair lam i, Set.mem_Iic]
    constructor
    · intro hall
      obtain ⟨k, l, hk, hl, heq⟩ := hlbar
      have := hall k l hk hl
      rw [← heq] at this
      exact (hmono k l hk hl).le_iff_le.1 this
    · intro hle k l hk hl
      obtain ⟨μ, hμ, -⟩ := hex k l hk hl
      have : lbar ≤ μ := hmin μ ⟨k, l, hk, hl, hμ⟩
      rw [← hμ]
      exact (hmono k l hk hl).monotone (hle.trans this)

/-- **main.tex Thm 17, equal spacing.** If `y_l − y_i = y_i − y_k = d`, then
`λ_{kil} = (1/d) log((c_l − c_i)/(c_i − c_k))`: it is the unique solution of eq. (2). -/
def thm_det_equal_spacing : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ k i l : Fin (n + 1), k < i → i < l → ∀ d : ℝ,
      y l - y i = d → y i - y k = d → ∀ lam : ℝ,
        (curvedTransform lam (y l - y i) / curvedTransform (-lam) (y i - y k) =
            (M.cost l - M.cost i) / (M.cost i - M.cost k) ↔
          lam = 1 / d * Real.log ((M.cost l - M.cost i) / (M.cost i - M.cost k)))

theorem thm_det_equal_spacing_verdict : thm_det_equal_spacing := by
  intro n O _ M y h k i l hki hil d hd1 hd2 lam
  have hd : 0 < d := hd2 ▸ sub_pos.2 (h.2.2.1 hki)
  have hC : 0 < (M.cost l - M.cost i) / (M.cost i - M.cost k) :=
    div_pos (sub_pos.2 (h.2.2.2 hil)) (sub_pos.2 (h.2.2.2 hki))
  rw [hd1, hd2, ThmDet.ratio_self hd.ne' lam]
  constructor
  · intro he
    rw [← he, Real.log_exp]
    field_simp
  · intro he
    rw [he, show 1 / d * Real.log ((M.cost l - M.cost i) / (M.cost i - M.cost k)) * d =
      Real.log ((M.cost l - M.cost i) / (M.cost i - M.cost k)) by field_simp, Real.exp_log hC]

/-- **main.tex Thm 17(a).** Every action is implementable by a sufficiently concave curved
contract, and the set of implementable actions shrinks monotonically as `λ` increases, down to
`{1, n}`. -/
def thm_det_a : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      (∃ L : ℝ, ∀ lam ≤ L, ∀ i, lam ∈ curvatureSet M i) ∧
      Antitone (fun lam => {i | lam ∈ curvatureSet M i}) ∧
      ∃ L : ℝ, ∀ lam ≥ L, {i | lam ∈ curvatureSet M i} = {0, Fin.last n}

theorem thm_det_a_verdict : thm_det_a := by
  intro n O _ M y h
  obtain ⟨h0, hlast, hint⟩ := thm_det_verdict M y h
  -- each `Λ_i` is `ℝ` (first and last action) or `(−∞, λ̄_i]` (interior)
  have hcases : ∀ i : Fin (n + 1), i = 0 ∨ i = Fin.last n ∨
      ∃ lbar, curvatureSet M i = Set.Iic lbar ∧ i ≠ 0 ∧ i ≠ Fin.last n := by
    intro i
    by_cases hi0 : i = 0
    · exact Or.inl hi0
    by_cases hil : i = Fin.last n
    · exact Or.inr (Or.inl hil)
    obtain ⟨-, lbar, hset, -⟩ :=
      hint i (Fin.pos_iff_ne_zero.2 hi0) (lt_of_le_of_ne (Fin.le_last i) hil)
    exact Or.inr (Or.inr ⟨lbar, hset, hi0, hil⟩)
  have hdown : ∀ i lam lam', lam ≤ lam' → lam' ∈ curvatureSet M i → lam ∈ curvatureSet M i := by
    intro i lam lam' hle hmem
    rcases hcases i with rfl | rfl | ⟨lbar, hset, -, -⟩
    · rw [h0]; trivial
    · rw [hlast]; trivial
    · rw [hset] at hmem ⊢
      exact hle.trans hmem
  have hL : ∀ i : Fin (n + 1), ∃ L : ℝ, ∀ lam ≤ L, lam ∈ curvatureSet M i := by
    intro i
    rcases hcases i with rfl | rfl | ⟨lbar, hset, -, -⟩
    · exact ⟨0, fun lam _ => by rw [h0]; trivial⟩
    · exact ⟨0, fun lam _ => by rw [hlast]; trivial⟩
    · exact ⟨lbar, fun lam hlam => by rw [hset]; exact hlam⟩
  choose L hL using hL
  have hU : ∀ i : Fin (n + 1), ∃ U : ℝ, ∀ lam ≥ U,
      (lam ∈ curvatureSet M i ↔ i = 0 ∨ i = Fin.last n) := by
    intro i
    rcases hcases i with rfl | rfl | ⟨lbar, hset, hi0, hil⟩
    · exact ⟨0, fun lam _ => by simp [h0]⟩
    · exact ⟨0, fun lam _ => by simp [hlast]⟩
    · refine ⟨lbar + 1, fun lam hlam => ?_⟩
      rw [hset, Set.mem_Iic]
      constructor
      · intro hle
        linarith
      · rintro (h' | h') <;> contradiction
  choose U hU using hU
  refine ⟨⟨⨅ i, L i, fun lam hlam i =>
      hL i lam (hlam.trans (ciInf_le (Finite.bddBelow_range L) i))⟩,
    fun lam lam' hle i hi => hdown i lam lam' hle hi, ⟨⨆ i, U i, fun lam hlam => ?_⟩⟩
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact hU i lam ((le_ciSup (Finite.bddAbove_range U) i).trans hlam)

/-- **main.tex Thm 17(b).** Action `i` (`1 < i < n`) is linearly implementable iff `λ̄_i ≥ 0`. -/
def thm_det_b : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
      (0 ∈ curvatureSet M i ↔ 0 ≤ curvatureThreshold M i)

theorem thm_det_b_verdict : thm_det_b := by
  intro n O _ M y h i hi0 hil
  obtain ⟨-, -, hint⟩ := thm_det_verdict M y h
  obtain ⟨-, lbar, hset, -⟩ := hint i hi0 hil
  have hth : curvatureThreshold M i = lbar := by
    rw [curvatureThreshold_coe M (by rw [hset]; exact Set.nonempty_Iic)
      (by rw [hset]; exact bddAbove_Iic), hset, csSup_Iic]
  rw [hth, hset, Set.mem_Iic, EReal.coe_nonneg]

/-- **main.tex Thm 17(c).** For `i > 1`, the minimal payment implementing `i` at `λ ∈ Λ_i` is
`P_i(λ) = max_{k<i} (c_i − c_k)/(1 − φ_λ(y_k)/φ_λ(y_i))` (`detPayment`); this formula is
non-increasing in `λ`, strictly decreasing if (at every `λ`) the maximum is attained at some `k`
with `y_k > 0`; it tends to `∞` as `λ → −∞` when `y_1 > 0`, and to `c_i` (first best) as
`λ → +∞`.

The monotonicity and the limits are stated for the formula on all of `ℝ` (for an interior `i`,
`Λ_i` is bounded above, so `λ → +∞` only makes sense for the formula). -/
def thm_det_c : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y → ∀ i : Fin (n + 1), 0 < i →
      (∀ lam ∈ curvatureSet M i, minCurvedPayment M lam i = detPayment M y i lam) ∧
      Antitone (detPayment M y i) ∧
      ((∀ lam : ℝ, ∃ k : Fin (n + 1), k < i ∧ 0 < y k ∧
          detPayment M y i lam =
            (M.cost i - M.cost k) / (1 - curvedTransform lam (y k) / curvedTransform lam (y i))) →
        StrictAnti (detPayment M y i)) ∧
      (0 < y 0 → Tendsto (detPayment M y i) atBot atTop) ∧
      Tendsto (detPayment M y i) atTop (𝓝 (M.cost i))

theorem thm_det_c_verdict : thm_det_c := by
  intro n O _ M y h i hi
  have hM := h.1
  have hy := h.2.2.1
  have hc := h.2.2.2
  have hyi := ThmDet.y_pos h hi
  have hne : Nonempty {k : Fin (n + 1) // k < i} := ⟨⟨0, hi⟩⟩
  have hck : ∀ k : Fin (n + 1), k < i → 0 < M.cost i - M.cost k := fun k hk => sub_pos.2 (hc hk)
  have hT : ∀ k : Fin (n + 1), k < i → Antitone fun lam =>
      (M.cost i - M.cost k) / (1 - curvedTransform lam (y k) / curvedTransform lam (y i)) :=
    fun k hk => ThmDet.term_antitone (hck k hk).le (ThmDet.y_nonneg h k) (hy hk)
  have hle : ∀ (lam : ℝ) (k : Fin (n + 1)) (hk : k < i),
      (M.cost i - M.cost k) / (1 - curvedTransform lam (y k) / curvedTransform lam (y i)) ≤
        detPayment M y i lam :=
    fun lam k hk => le_ciSup (Finite.bddAbove_range (fun k : {k : Fin (n + 1) // k < i} =>
      (M.cost i - M.cost k) / (1 - curvedTransform lam (y k) / curvedTransform lam (y i))))
      ⟨k, hk⟩
  have hanti : Antitone (detPayment M y i) := fun a b hab =>
    ciSup_le fun k => (hT k k.2 hab).trans (hle a k k.2)
  refine ⟨fun lam hlam => ?_, hanti, fun hyp a b hab => ?_, fun hy0 => ?_, ?_⟩
  · -- `P_i = detPayment` on `Λ_i`
    rw [minCurvedPayment_eq M hM.1 hlam,
      minCurvedShare_eq_sup_of_strictMono M lam (ThmDet.strictMono_expTransfer h lam) hc ⟨0, hi⟩
        hlam,
      Real.iSup_mul_of_nonneg (expTransfer_nonneg M hM.1 lam i)]
    unfold detPayment
    refine iSup_congr fun k => ?_
    rw [ThmDet.expTransfer_eq h.2.1, ThmDet.expTransfer_eq h.2.1]
    have h1 : 0 < curvedTransform lam (y i) := curvedTransform_pos hyi
    rw [one_sub_div h1.ne', div_div_eq_mul_div, div_mul_eq_mul_div]
  · -- strict decrease
    obtain ⟨k, hk, hyk, hPk⟩ := hyp b
    rw [hPk]
    exact (ThmDet.term_strictAnti (hck k hk) hyk (hy hk) hab).trans_le (hle a k hk)
  · -- `λ → −∞`
    have hr : Tendsto (fun l => 1 - curvedTransform l (y 0) / curvedTransform l (y i)) atBot
        (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun l => ?_⟩
      · have := (tendsto_const_nhds (x := (1 : ℝ)) (f := atBot)).sub
          (tendsto_curvedTransform_ratio_atBot hy0 (hy hi))
        rwa [sub_self] at this
      · exact sub_pos.2 (ThmDet.ratio_mem (ThmDet.y_nonneg h 0) (hy hi) l).2
    have hT0 : Tendsto (fun l => (M.cost i - M.cost 0) /
        (1 - curvedTransform l (y 0) / curvedTransform l (y i))) atBot atTop := by
      have := hr.inv_tendsto_nhdsGT_zero.const_mul_atTop (hck 0 hi)
      simpa [div_eq_mul_inv] using this
    exact tendsto_atTop_mono (fun l => hle l 0 hi) hT0
  · -- `λ → +∞`: squeeze between `c_i` and `c_i/(1 − φ_λ(y_{i−1})/φ_λ(y_i))`
    obtain ⟨p, hpi, hp⟩ : ∃ p : Fin (n + 1), p < i ∧ ∀ k : Fin (n + 1), k < i → k ≤ p := by
      have hi' : 0 < i.val := hi
      refine ⟨⟨i.val - 1, by omega⟩, ?_, fun k hk => ?_⟩
      · show i.val - 1 < i.val
        omega
      · have hk' : k.val < i.val := hk
        show k.val ≤ i.val - 1
        omega
    have hyp0 := ThmDet.y_nonneg h p
    have hrp : Tendsto (fun l => curvedTransform l (y p) / curvedTransform l (y i)) atTop
        (𝓝 0) := by
      rcases hyp0.eq_or_lt with h0 | h0
      · rw [← h0]
        simp [curvedTransform_zero_right]
      · exact tendsto_curvedTransform_ratio_atTop h0 (hy hpi)
    have hg : Tendsto (fun l => M.cost i / (1 - curvedTransform l (y p) / curvedTransform l (y i)))
        atTop (𝓝 (M.cost i)) := by
      have := (tendsto_const_nhds (x := M.cost i)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hrp) (by norm_num)
      rw [sub_zero, div_one] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun l => ?_)
      (fun l => ?_)
    · refine le_trans ?_ (hle l 0 hi)
      rw [ThmDet.cost_zero h, sub_zero]
      have hr := ThmDet.ratio_mem (ThmDet.y_nonneg h 0) (hy hi) l
      exact le_div_self (ThmDet.cost_pos h hi).le (by linarith [hr.2]) (by linarith [hr.1])
    · refine ciSup_le fun k => ?_
      have hrk := ThmDet.ratio_mem (ThmDet.y_nonneg h k) (hy k.2) l
      have hrp' := ThmDet.ratio_mem hyp0 (hy hpi) l
      have hkp : curvedTransform l (y k) / curvedTransform l (y i) ≤
          curvedTransform l (y p) / curvedTransform l (y i) :=
        div_le_div_of_nonneg_right
          (monotone_curvedTransform l (hy.monotone (hp k k.2))) (curvedTransform_pos hyi).le
      calc (M.cost i - M.cost k) / (1 - curvedTransform l (y k) / curvedTransform l (y i))
          ≤ M.cost i / (1 - curvedTransform l (y k) / curvedTransform l (y i)) :=
            div_le_div_of_nonneg_right (by linarith [M.cost_nonneg k]) (by linarith [hrk.2])
        _ ≤ M.cost i / (1 - curvedTransform l (y p) / curvedTransform l (y i)) :=
            div_le_div_of_nonneg_left (ThmDet.cost_pos h hi).le (by linarith [hrp'.2])
              (by linarith)

/-- **main.tex Thm 17(d).** The best curvature for implementing an interior action `i` is exactly
the threshold `λ̄_i`, and `CUR = max {y_1, max_{1<i<n} (y_i − P_i(λ̄_i)), y_n − c_n}`, where the last
value is a supremum approached as `λ → ∞` (`U_n(λ) → y_n − c_n`). (With no interior action the
empty maximum is Lean's `0 ≤ y_1`, which does not change the outer maximum.) -/
def thm_det_d : Prop :=
  ∀ {n : ℕ} {O : Type} [Fintype O] (M : Model (Fin (n + 1)) O) (y : Fin (n + 1) → ℝ),
    IsDetSetting M y →
      (∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
        (curvatureThreshold M i).toReal ∈ curvatureSet M i ∧
        ∀ lam ∈ curvatureSet M i,
          curvedUtility M lam i ≤ curvedUtility M (curvatureThreshold M i).toReal i) ∧
      CUR M = max (y 0) (max
        (⨆ i : {i : Fin (n + 1) // 0 < i ∧ i < Fin.last n},
          (y i - minCurvedPayment M (curvatureThreshold M i).toReal i))
        (y (Fin.last n) - M.cost (Fin.last n))) ∧
      Tendsto (fun lam => curvedUtility M lam (Fin.last n)) atTop
        (𝓝 (y (Fin.last n) - M.cost (Fin.last n)))

theorem thm_det_d_verdict : thm_det_d := by
  intro n O _ M y h
  have hM := h.1
  have hdet := h.2.1
  obtain ⟨-, hΛl, hint⟩ := thm_det_verdict M y h
  have hcd := thm_det_c_verdict M y h
  -- interior thresholds are finite: `Λ_i = (−∞, λ̄_i]` with `λ̄_i = (curvatureThreshold M i).toReal`
  have hthr : ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
      curvatureSet M i = Set.Iic (curvatureThreshold M i).toReal := by
    intro i hi0 hil
    obtain ⟨-, lbar, hset, -⟩ := hint i hi0 hil
    rw [curvatureThreshold_coe M (by rw [hset]; exact Set.nonempty_Iic)
      (by rw [hset]; exact bddAbove_Iic), hset, csSup_Iic, EReal.toReal_coe]
  have hU : ∀ i : Fin (n + 1), 0 < i → ∀ lam ∈ curvatureSet M i,
      curvedUtility M lam i = y i - detPayment M y i lam := by
    intro i hi lam hlam
    rw [curvedUtility, ThmDet.expReward_eq hdet, (hcd i hi).1 lam hlam]
  have hpart1 : ∀ i : Fin (n + 1), 0 < i → i < Fin.last n →
      (curvatureThreshold M i).toReal ∈ curvatureSet M i ∧
      ∀ lam ∈ curvatureSet M i,
        curvedUtility M lam i ≤ curvedUtility M (curvatureThreshold M i).toReal i := by
    intro i hi0 hil
    have hmem : (curvatureThreshold M i).toReal ∈ curvatureSet M i := by
      rw [hthr i hi0 hil]
      exact Set.mem_Iic.2 le_rfl
    refine ⟨hmem, fun lam hlam => ?_⟩
    rw [hU i hi0 lam hlam, hU i hi0 _ hmem]
    have hle : lam ≤ (curvatureThreshold M i).toReal := by
      rw [hthr i hi0 hil] at hlam
      exact hlam
    have := (hcd i hi0).2.1 hle
    linarith
  have hpart3 : Tendsto (fun lam => curvedUtility M lam (Fin.last n)) atTop
      (𝓝 (y (Fin.last n) - M.cost (Fin.last n))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine tendsto_const_nhds.congr fun lam => ?_
      rw [Fin.last_zero, curvedUtility, ThmDet.expReward_eq hdet, ThmDet.minCurvedPayment_zero h,
        ThmDet.cost_zero h]
    · have hpos : 0 < Fin.last n := Fin.pos_iff_ne_zero.2 fun h0 => by
        rw [Fin.ext_iff, Fin.val_last, Fin.val_zero] at h0
        omega
      refine ((tendsto_const_nhds (x := y (Fin.last n))).sub (hcd _ hpos).2.2.2.2).congr
        fun lam => ?_
      rw [hU _ hpos lam (by rw [hΛl]; trivial)]
  refine ⟨hpart1, ?_, hpart3⟩
  apply le_antisymm
  · -- every curved contract pays at most the right-hand side
    apply (isLUB_CUR M).2
    rintro _ ⟨α, lam, hα, rfl⟩
    obtain ⟨b, hb⟩ := exists_implements_curvedWage hM hα lam
    rw [payoff_curvedWage_of_implements hb, ThmDet.expReward_eq hdet]
    have hbr := hb.1.1
    have hmemb : lam ∈ curvatureSet M b := ⟨α, hα, hbr⟩
    by_cases hb0 : b = 0
    · subst hb0
      have := mul_nonneg hα (expTransfer_nonneg M hM.1 lam 0)
      exact le_max_of_le_left (by linarith)
    by_cases hbl : b = Fin.last n
    · subst hbl
      have h0 := (bestResponse_curvedWage_iff M lam).1 hbr 0
      rw [ThmDet.cost_zero h] at h0
      have := mul_nonneg hα (expTransfer_nonneg M hM.1 lam 0)
      refine le_max_of_le_right (le_max_of_le_right ?_)
      linarith
    · have hb0' : 0 < b := Fin.pos_iff_ne_zero.2 hb0
      have hbl' : b < Fin.last n := lt_of_le_of_ne (Fin.le_last b) hbl
      refine le_max_of_le_right (le_max_of_le_left (le_trans ?_ (le_ciSup
        (f := fun i : {i : Fin (n + 1) // 0 < i ∧ i < Fin.last n} =>
          y i - minCurvedPayment M (curvatureThreshold M i).toReal i)
        (Finite.bddAbove_range _) ⟨b, hb0', hbl'⟩)))
      have hαge : minCurvedShare M lam b ≤ α := (isLeast_minCurvedShare M hmemb).2 ⟨hα, hbr⟩
      have hlamle : lam ≤ (curvatureThreshold M b).toReal := by
        rw [hthr b hb0' hbl'] at hmemb
        exact hmemb
      have e1 := minCurvedPayment_eq M hM.1 hmemb
      have e2 := (hcd b hb0').1 lam hmemb
      have e3 := (hcd b hb0').1 _ (hpart1 b hb0' hbl').1
      have hmono := (hcd b hb0').2.1 hlamle
      have := mul_le_mul_of_nonneg_right hαge (expTransfer_nonneg M hM.1 lam b)
      show y b - α * expTransfer M lam b ≤
        y b - minCurvedPayment M (curvatureThreshold M b).toReal b
      linarith
  · -- each value on the right-hand side is attained or approached
    have hy0 : y 0 ≤ CUR M := by
      have := profit_le_payoff_curvedWage M 0 hM le_rfl (ThmDet.bestResponse_zero h 0)
      rw [ThmDet.expReward_eq hdet, zero_mul, sub_zero] at this
      exact this.trans (payoff_le_CUR M 0 le_rfl)
    refine max_le hy0 (max_le ?_ ?_)
    · refine Real.iSup_le (fun i => ?_) (CUR_nonneg M hM.1)
      have := curvedUtility_le_CUR hM (hpart1 i i.2.1 i.2.2).1
      rwa [curvedUtility, ThmDet.expReward_eq hdet] at this
    · exact le_of_tendsto' hpart3 fun lam => curvedUtility_le_CUR hM (by rw [hΛl]; trivial)

end CurvedContracts
