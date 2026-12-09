/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Results.EqPayment
public import CurvedContracts.Results.ThmMlrp

/-!
# main.tex Cor 27: a finite candidate set under TP₃ (§6)

Source: main.tex §6, Corollary 27.
Blueprint: `blueprint/curved/CorCandidates.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_candidates`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace CorCandidates

/-! ### Helpers

Only TP₂ (through `thm_mlrp`, `P-TP2-MONO`, `P-TP2-TOP`) and the pairwise description of `Λ_i`
(`mem_curvatureSet_iff_pairwise`) are used. `Λ_i` is closed (finitely many non-strict
inequalities between continuous functions), and when `Λ_i` is unbounded above it contains a
half-line `[a, ∞)`: each pairwise constraint is the sign of an exponential polynomial
`∑ w_j e^{λ x_j}`, which has an eventual sign (`eventually_pos_or_nonpos`). -/

theorem ereal_cases (x : EReal) : x = ⊥ ∨ (∃ r : ℝ, x = r) ∨ x = ⊤ := by
  induction x using EReal.rec with
  | bot => exact Or.inl rfl
  | coe r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | top => exact Or.inr (Or.inr rfl)

/-- An exponential polynomial has an eventual sign: for strictly increasing `x` and weights `w`
summing to `0`, `∑ w_j φ_λ(x_j)` is eventually positive or eventually nonpositive as `λ → ∞`. -/
theorem eventually_pos_or_nonpos {p : ℕ} {x : Fin p → ℝ} (hx : StrictMono x) (w : Fin p → ℝ)
    (hw : ∑ j, w j = 0) :
    (∀ᶠ lam in atTop, 0 < ∑ j, w j * curvedTransform lam (x j)) ∨
      ∀ᶠ lam in atTop, ∑ j, w j * curvedTransform lam (x j) ≤ 0 := by
  by_cases hz : ∀ j, w j = 0
  · exact Or.inr (Filter.Eventually.of_forall fun lam => by simp [hz])
  push Not at hz
  obtain ⟨j₀, hj₀⟩ := hz
  have hJ : (Finset.univ.filter fun j => w j ≠ 0).Nonempty := ⟨j₀, by simp [hj₀]⟩
  obtain ⟨js, hjsdef⟩ : ∃ js, js = (Finset.univ.filter fun j => w j ≠ 0).max' hJ := ⟨_, rfl⟩
  have hjs : w js ≠ 0 := by
    have := (Finset.univ.filter fun j => w j ≠ 0).max'_mem hJ
    rw [← hjsdef] at this
    exact (Finset.mem_filter.1 this).2
  have hgt : ∀ j, js < j → w j = 0 := fun j hj => by
    by_contra h
    have := (Finset.univ.filter fun j => w j ≠ 0).le_max' j (by simp [h])
    rw [← hjsdef] at this
    exact absurd this (not_le.2 hj)
  have hT : Tendsto (fun lam => ∑ j, w j * Real.exp (lam * (x j - x js))) atTop (𝓝 (w js)) := by
    have e : w js = ∑ j, (if j = js then w js else 0) := by simp
    rw [e]
    refine tendsto_finsetSum _ fun j _ => ?_
    rcases lt_trichotomy j js with h | rfl | h
    · simp only [h.ne, ↓reduceIte]
      have hneg : x j - x js < 0 := sub_neg.2 (hx h)
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)).const_mul
        (w j)
      simpa using this
    · simp
    · simp only [h.ne', ↓reduceIte, hgt j h, zero_mul]
      exact tendsto_const_nhds
  have hrel : ∀ lam, 0 < lam → ∑ j, w j * curvedTransform lam (x j) =
      Real.exp (lam * x js) / lam * ∑ j, w j * Real.exp (lam * (x j - x js)) := by
    intro lam hlam
    have hne := hlam.ne'
    rw [Finset.mul_sum]
    have key : ∀ j, w j * curvedTransform lam (x j) =
        Real.exp (lam * x js) / lam * (w j * Real.exp (lam * (x j - x js))) - w j / lam := by
      intro j
      have he : Real.exp (lam * x j) = Real.exp (lam * x js) * Real.exp (lam * (x j - x js)) := by
        rw [← Real.exp_add]; ring_nf
      rw [curvedTransform_of_ne hne, he]
      field_simp
    simp only [key, Finset.sum_sub_distrib, ← Finset.sum_div, hw, zero_div, sub_zero]
  rcases hjs.lt_or_gt with hneg | hpos
  · right
    filter_upwards [hT.eventually (gt_mem_nhds hneg), eventually_gt_atTop 0] with lam h1 h2
    rw [hrel lam h2]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1.le
  · left
    filter_upwards [hT.eventually (lt_mem_nhds hpos), eventually_gt_atTop 0] with lam h1 h2
    rw [hrel lam h2]
    exact mul_pos (by positivity) h1

section TP3

variable {n m : ℕ} {M : Model (Fin (n + 1)) (Fin (m + 1))}

theorem isTP2Setting (hS : IsTP3Setting M) : IsTP2Setting M :=
  ⟨hS.1, hS.2.1, hS.2.2.1.1, hS.2.2.2.1⟩

theorem expTransfer_strictMono (hS : IsTP3Setting M) (lam : ℝ) :
    StrictMono fun i => expTransfer M lam i :=
  expTransfer_strictMono_of_isTP2 hS.2.1 hS.2.2.1.1 hS.2.2.2.1 lam

theorem mem_curvatureSet_iff (hS : IsTP3Setting M) (lam : ℝ) (i : Fin (n + 1)) :
    lam ∈ curvatureSet M i ↔ ∀ k l : Fin (n + 1), k < i → i < l →
      (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
        (M.cost l - M.cost i) / (M.cost i - M.cost k) :=
  mem_curvatureSet_iff_pairwise M lam (expTransfer_strictMono hS lam) hS.2.2.2.2 i

theorem isClosed_curvatureSet (hS : IsTP3Setting M) (i : Fin (n + 1)) :
    IsClosed (curvatureSet M i) := by
  have hset : curvatureSet M i = {lam | ∀ k l : Fin (n + 1), k < i → i < l →
      (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
        (M.cost l - M.cost i) / (M.cost i - M.cost k)} :=
    Set.ext fun lam => mem_curvatureSet_iff hS lam i
  rw [hset, Set.ofPred_forall]
  refine isClosed_iInter fun k => ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun l => ?_
  by_cases h : k < i ∧ i < l
  · have e : {lam : ℝ | k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)} = {lam : ℝ |
        (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)} :=
      Set.ext fun lam => ⟨fun hq => hq h.1 h.2, fun hq _ _ => hq⟩
    rw [e]
    refine isClosed_le (((continuous_expTransfer M l).sub (continuous_expTransfer M i)).div
      ((continuous_expTransfer M i).sub (continuous_expTransfer M k)) fun lam => ?_)
      continuous_const
    exact (sub_pos.2 (expTransfer_strictMono hS lam h.1)).ne'
  · have e : {lam : ℝ | k < i → i < l →
        (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)} = Set.univ :=
      Set.eq_univ_of_forall fun lam h1 h2 => absurd ⟨h1, h2⟩ h
    rw [e]
    exact isClosed_univ

theorem mem_curvatureSet_last (hS : IsTP3Setting M) (lam : ℝ) :
    lam ∈ curvatureSet M (Fin.last n) :=
  (mem_curvatureSet_iff hS lam _).2 fun _ l _ h => absurd h (not_lt.2 (Fin.le_last l))

theorem curvedUtility_le_expReward (hr : ∀ j, 0 ≤ M.reward j) (lam : ℝ) (i : Fin (n + 1)) :
    curvedUtility M lam i ≤ expReward M i := by
  have : 0 ≤ minCurvedPayment M lam i := Real.sInf_nonneg (by
    rintro _ ⟨α, ⟨hα, -⟩, rfl⟩
    exact mul_nonneg hα (expTransfer_nonneg M hr lam i))
  rw [curvedUtility]
  linarith

theorem m_pos_of_ne (hinj : Function.Injective M.law) {a b : Fin (n + 1)} (hab : a ≠ b) :
    0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · exfalso
    apply hab
    apply hinj
    refine StdSimplex.ext (Finsupp.ext fun j => ?_)
    have h0 := (M.law a).total_of_fintype
    have h1 := (M.law b).total_of_fintype
    rw [Fin.sum_univ_one] at h0 h1
    rw [Fin.fin_one_eq_zero j, h0, h1]
  · exact h

/-- Part (1): a finite threshold is attained, and is the best curvature for `i`. -/
theorem threshold_spec (hS : IsTP3Setting M) (i : Fin (n + 1)) (r : ℝ)
    (hr : curvatureThreshold M i = r) :
    r ∈ curvatureSet M i ∧
      ∀ lam ∈ curvatureSet M i, curvedUtility M lam i ≤ curvedUtility M r i := by
  have hne : (curvatureSet M i).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have := (curvatureThreshold_eq_bot_iff M).2 h
    rw [hr] at this
    exact EReal.coe_ne_bot r this
  have hbdd : BddAbove (curvatureSet M i) := ⟨r, fun l hl => by
    have := le_curvatureThreshold M hl
    rw [hr] at this
    exact_mod_cast this⟩
  have hsup : sSup (curvatureSet M i) = r := by
    have := curvatureThreshold_coe M hne hbdd
    rw [hr] at this
    exact_mod_cast this.symm
  have hmem : r ∈ curvatureSet M i := hsup ▸ (isClosed_curvatureSet hS i).csSup_mem hne hbdd
  refine ⟨hmem, fun l hl => ((thm_mlrp_verdict M (isTP2Setting hS)).2 i).2 hl hmem ?_⟩
  exact hsup ▸ le_csSup hbdd hl

/-- An unbounded `Λ_i` contains a half-line. -/
theorem eventually_mem_curvatureSet (hS : IsTP3Setting M) {i : Fin (n + 1)}
    (htop : curvatureThreshold M i = ⊤) : ∀ᶠ lam in atTop, lam ∈ curvatureSet M i := by
  have hx := hS.2.1
  have hc := hS.2.2.2.2
  have hne : (curvatureSet M i).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have := (curvatureThreshold_eq_bot_iff M).2 h
    rw [htop] at this
    exact top_ne_bot this
  have hnb : ¬ BddAbove (curvatureSet M i) := fun hb => by
    rw [curvatureThreshold_coe M hne hb] at htop
    exact EReal.coe_ne_top _ htop
  have hfreq : ∃ᶠ lam in atTop, lam ∈ curvatureSet M i := by
    rw [Filter.frequently_atTop]
    intro b
    by_contra h
    push Not at h
    exact hnb ⟨b, fun l hl => le_of_not_gt fun hlt => h l hlt.le hl⟩
  have hpair : ∀ k l : Fin (n + 1), k < i → i < l → ∀ᶠ lam in atTop,
      (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
        (M.cost l - M.cost i) / (M.cost i - M.cost k) := by
    intro k l hki hil
    obtain ⟨w, hwdef⟩ : ∃ w : Fin (m + 1) → ℝ, w = fun j =>
        ((M.law l).weights j - (M.law i).weights j) * (M.cost i - M.cost k) -
          (M.cost l - M.cost i) * ((M.law i).weights j - (M.law k).weights j) := ⟨_, rfl⟩
    have hwsum : ∑ j, w j = 0 := by
      simp only [hwdef, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        (M.law l).total_of_fintype, (M.law i).total_of_fintype, (M.law k).total_of_fintype]
      ring
    have hG : ∀ lam, (expTransfer M lam l - expTransfer M lam i) * (M.cost i - M.cost k) -
        (M.cost l - M.cost i) * (expTransfer M lam i - expTransfer M lam k) =
          ∑ j, w j * curvedTransform lam (M.reward j) := by
      intro lam
      simp only [expTransfer_eq_sum, hwdef, ← Finset.sum_sub_distrib, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hiff : ∀ lam, ((expTransfer M lam l - expTransfer M lam i) /
        (expTransfer M lam i - expTransfer M lam k) ≤
          (M.cost l - M.cost i) / (M.cost i - M.cost k)) ↔
        ∑ j, w j * curvedTransform lam (M.reward j) ≤ 0 := by
      intro lam
      rw [div_le_div_iff₀ (sub_pos.2 (expTransfer_strictMono hS lam hki)) (sub_pos.2 (hc hki)),
        ← hG]
      constructor <;> intro h <;> linarith
    rcases eventually_pos_or_nonpos hx w hwsum with hpos | hnp
    · exfalso
      obtain ⟨lam, hmem, hp⟩ := (hfreq.and_eventually hpos).exists
      have := (hiff lam).1 ((mem_curvatureSet_iff hS lam i).1 hmem k l hki hil)
      linarith
    · exact hnp.mono fun lam h => (hiff lam).2 h
  have hall : ∀ k l : Fin (n + 1), ∀ᶠ lam in atTop, k < i → i < l →
      (expTransfer M lam l - expTransfer M lam i) / (expTransfer M lam i - expTransfer M lam k) ≤
        (M.cost l - M.cost i) / (M.cost i - M.cost k) := fun k l => by
    by_cases h : k < i ∧ i < l
    · exact (hpair k l h.1 h.2).mono fun _ hq _ _ => hq
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [Filter.eventually_all.2 fun k => Filter.eventually_all.2 (hall k)] with lam h
  exact (mem_curvatureSet_iff hS lam i).2 h

/-- The value `L i = sup_{λ ∈ Λ_i} U_i(λ)`; for an unbounded `Λ_i` it is `lim_{λ→∞} U_i(λ)`. -/
noncomputable def limU (M : Model (Fin (n + 1)) (Fin (m + 1))) (i : Fin (n + 1)) : ℝ :=
  sSup ((fun lam => curvedUtility M lam i) '' curvatureSet M i)

theorem bddAbove_curvedUtility (hr : ∀ j, 0 ≤ M.reward j) (i : Fin (n + 1)) :
    BddAbove ((fun lam => curvedUtility M lam i) '' curvatureSet M i) :=
  ⟨expReward M i, by rintro _ ⟨l, -, rfl⟩; exact curvedUtility_le_expReward hr l i⟩

theorem tendsto_curvedUtility (hS : IsTP3Setting M) {i : Fin (n + 1)}
    (htop : curvatureThreshold M i = ⊤) :
    Tendsto (fun lam => curvedUtility M lam i) atTop (𝓝 (limU M i)) := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (eventually_mem_curvatureSet hS htop)
  have hmono := ((thm_mlrp_verdict M (isTP2Setting hS)).2 i).2
  have hf : Monotone fun lam => curvedUtility M (max lam a) i := fun l l' h =>
    hmono (ha _ (le_max_right _ _)) (ha _ (le_max_right _ _)) (max_le_max h le_rfl)
  have hbdd := bddAbove_curvedUtility hS.1.1 (M := M) i
  have hlub : IsLUB (Set.range fun lam => curvedUtility M (max lam a) i) (limU M i) := by
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact le_csSup hbdd ⟨max l a, ha _ (le_max_right _ _), rfl⟩
    · refine csSup_le ⟨_, ⟨a, ha a le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨l, hl, rfl⟩
      exact (hmono hl (ha _ (le_max_right l a)) (le_max_left l a)).trans (hb ⟨l, rfl⟩)
  refine (tendsto_atTop_isLUB hf hlub).congr' ?_
  filter_upwards [eventually_ge_atTop a] with l hl
  simp [max_eq_left hl]

/-- Part (2): the value of `CUR`. -/
theorem CUR_eq (hS : IsTP3Setting M) :
    CUR M = max
      (⨆ i : {i : Fin (n + 1) // ∃ r : ℝ, curvatureThreshold M i = r},
        curvedUtility M (curvatureThreshold M i).toReal i)
      (⨆ i : {i : Fin (n + 1) // curvatureThreshold M i = ⊤}, limU M i) := by
  have hM := hS.1
  apply le_antisymm
  · refine (isLUB_CUR M).2 ?_
    rintro _ ⟨α, lam, hα, rfl⟩
    obtain ⟨a, ha⟩ := exists_implements_curvedWage hM hα lam
    obtain ⟨hmem, hle⟩ := payoff_le_curvedUtility hM.1 hα ha
    refine hle.trans ?_
    rcases ereal_cases (curvatureThreshold M a) with hb | ⟨r, hr⟩ | ht
    · rw [(curvatureThreshold_eq_bot_iff M).1 hb] at hmem
      exact absurd hmem (Set.notMem_empty lam)
    · refine le_max_of_le_left ?_
      calc curvedUtility M lam a ≤ curvedUtility M r a := (threshold_spec hS a r hr).2 lam hmem
        _ = curvedUtility M (curvatureThreshold M a).toReal a := by rw [hr, EReal.toReal_coe]
        _ ≤ _ := le_ciSup (f := fun i : {i : Fin (n + 1) // ∃ r : ℝ, curvatureThreshold M i = r} =>
            curvedUtility M (curvatureThreshold M i).toReal i) (Finite.bddAbove_range _)
            ⟨a, r, hr⟩
    · refine le_max_of_le_right ?_
      exact (le_csSup (bddAbove_curvedUtility hM.1 a) ⟨lam, hmem, rfl⟩).trans
        (le_ciSup (f := fun i : {i : Fin (n + 1) // curvatureThreshold M i = ⊤} => limU M i)
          (Finite.bddAbove_range _) ⟨a, ht⟩)
  · refine max_le (Real.iSup_le ?_ (CUR_nonneg M hM.1)) (Real.iSup_le ?_ (CUR_nonneg M hM.1))
    · rintro ⟨i, r, hr⟩
      simp only [hr, EReal.toReal_coe]
      exact curvedUtility_le_CUR hM (threshold_spec hS i r hr).1
    · rintro ⟨i, ht⟩
      obtain ⟨l, hl⟩ := (eventually_mem_curvatureSet hS ht).exists
      exact csSup_le ⟨_, l, hl, rfl⟩ fun _ ⟨l, hl, e⟩ => e ▸ curvedUtility_le_CUR hM hl

/-- `P_last(λ)`, with the index set `{k | Φ_k < Φ_last}` replaced by `{k | k < last}`. -/
theorem minCurvedPayment_last (hS : IsTP3Setting M) (lam : ℝ) :
    minCurvedPayment M lam (Fin.last n) =
      max (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
        (M.cost (Fin.last n) - M.cost k) / (1 - transferRatio M lam k (Fin.last n))) 0 := by
  have hΦ := expTransfer_strictMono hS lam
  rw [eq_payment_verdict M hS.1 _ lam (mem_curvatureSet_last hS lam)]
  apply le_antisymm
  · rw [max_iSup_le_iff]
    refine ⟨le_max_right _ _, fun ⟨k, hk⟩ => le_max_of_le_left ?_⟩
    exact le_ciSup (f := fun k : {k : Fin (n + 1) // k < Fin.last n} =>
      (M.cost (Fin.last n) - M.cost k) / (1 - transferRatio M lam k (Fin.last n)))
      (Finite.bddAbove_range _) ⟨k, hΦ.lt_iff_lt.1 hk⟩
  · rw [max_iSup_le_iff]
    refine ⟨le_max_right _ _, fun ⟨k, hk⟩ => le_max_of_le_left ?_⟩
    exact le_ciSup (f := fun k : {k : Fin (n + 1) //
        expTransfer M lam k < expTransfer M lam (Fin.last n)} =>
      (M.cost (Fin.last n) - M.cost k) / (1 - transferRatio M lam k (Fin.last n)))
      (Finite.bddAbove_range _) ⟨k, hΦ hk⟩

/-- Part (3), the limit of `P_last`. -/
theorem tendsto_minCurvedPayment_last (hS : IsTP3Setting M)
    (hpos : 0 < (M.law (Fin.last n)).weights (Fin.last m)) :
    Tendsto (fun lam => minCurvedPayment M lam (Fin.last n)) atTop
      (𝓝 (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
        (M.cost (Fin.last n) - M.cost k) /
          (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)))) := by
  simp only [minCurvedPayment_last hS]
  rcases isEmpty_or_nonempty {k : Fin (n + 1) // k < Fin.last n} with he | hne
  · simp only [Real.iSup_of_isEmpty, max_self]
    exact tendsto_const_nhds
  · obtain ⟨⟨k₀, hk₀⟩⟩ := hne
    have hm : 0 < m := m_pos_of_ne hS.2.2.2.1 hk₀.ne
    have hθ : ∀ k : {k : Fin (n + 1) // k < Fin.last n},
        (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m) < 1 :=
      fun k => (div_lt_one hpos).2 (weights_last_lt_of_isTP2 hS.2.2.1.1 hS.2.2.2.1 k.2 hpos)
    have hv : ∀ k : {k : Fin (n + 1) // k < Fin.last n}, 0 < (M.cost (Fin.last n) - M.cost k) /
        (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)) :=
      fun k => div_pos (sub_pos.2 (hS.2.2.2.2 k.2)) (sub_pos.2 (hθ k))
    have hg : ∀ k : {k : Fin (n + 1) // k < Fin.last n}, Tendsto
        (fun lam => (M.cost (Fin.last n) - M.cost k) / (1 - transferRatio M lam k (Fin.last n)))
        atTop (𝓝 ((M.cost (Fin.last n) - M.cost k) /
          (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)))) :=
      fun k => tendsto_const_nhds.div (tendsto_const_nhds.sub
        (tendsto_transferRatio_top hS.1.1 hS.2.1 hm hpos)) (sub_pos.2 (hθ k)).ne'
    have hne' : Nonempty {k : Fin (n + 1) // k < Fin.last n} := ⟨⟨k₀, hk₀⟩⟩
    have hsup := Tendsto.finset_sup'_nhds_apply (Finset.univ_nonempty (α := {k : Fin (n + 1) //
      k < Fin.last n})) (fun k _ => hg k)
    simp only [Finset.sup'_univ_eq_ciSup] at hsup
    have hV : 0 ≤ ⨆ k : {k : Fin (n + 1) // k < Fin.last n}, (M.cost (Fin.last n) - M.cost k) /
        (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)) :=
      Real.iSup_nonneg fun k => (hv k).le
    have := hsup.max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_eq_left hV] at this

/-- Part (3): the limit is the cheapest top-only contract implementing the top action. -/
theorem iSup_eq_sInf (hS : IsTP3Setting M)
    (hpos : 0 < (M.law (Fin.last n)).weights (Fin.last m)) :
    (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
        (M.cost (Fin.last n) - M.cost k) /
          (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m))) =
      sInf {M.payment (Pi.single (Fin.last m) β) (Fin.last n) | (β : ℝ)
        (_ : 0 ≤ β ∧ M.BestResponse (Pi.single (Fin.last m) β) (Fin.last n))} := by
  have hpay : ∀ β a, M.payment (Pi.single (Fin.last m) β) a =
      (M.law a).weights (Fin.last m) * β := fun β a => payment_single M _ _ a
  have hF : (M.law (Fin.last n)).weights (Fin.last m) ≠ 0 := hpos.ne'
  have hθ : ∀ k, k < Fin.last n →
      0 < 1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m) :=
    fun k hk => sub_pos.2 ((div_lt_one hpos).2
      (weights_last_lt_of_isTP2 hS.2.2.1.1 hS.2.2.2.1 hk hpos))
  have hV : 0 ≤ ⨆ k : {k : Fin (n + 1) // k < Fin.last n}, (M.cost (Fin.last n) - M.cost k) /
      (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)) :=
    Real.iSup_nonneg fun k => (div_pos (sub_pos.2 (hS.2.2.2.2 k.2)) (hθ k k.2)).le
  obtain ⟨V, hVdef⟩ : ∃ V, V = ⨆ k : {k : Fin (n + 1) // k < Fin.last n},
      (M.cost (Fin.last n) - M.cost k) /
        (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)) :=
    ⟨_, rfl⟩
  rw [← hVdef] at hV ⊢
  have hBR : M.BestResponse (Pi.single (Fin.last m) (V / (M.law (Fin.last n)).weights (Fin.last m)))
      (Fin.last n) := by
    intro j
    simp only [Model.agentUtility, hpay]
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · exact le_rfl
    · have hjl : j < Fin.last n := Fin.lt_last_iff_ne_last.2 hj
      have hle : (M.cost (Fin.last n) - M.cost j) /
          (1 - (M.law j).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)) ≤ V := by
        rw [hVdef]
        exact le_ciSup (f := fun k : {k : Fin (n + 1) // k < Fin.last n} =>
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)))
          (Finite.bddAbove_range _) ⟨j, hjl⟩
      rw [div_le_iff₀ (hθ j hjl)] at hle
      have e : V * (1 - (M.law j).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)) =
          (M.law (Fin.last n)).weights (Fin.last m) * (V / (M.law (Fin.last n)).weights (Fin.last m)) -
            (M.law j).weights (Fin.last m) * (V / (M.law (Fin.last n)).weights (Fin.last m)) := by
        field_simp
      linarith
  have lb : ∀ β, 0 ≤ β → M.BestResponse (Pi.single (Fin.last m) β) (Fin.last n) →
      V ≤ M.payment (Pi.single (Fin.last m) β) (Fin.last n) := by
    intro β hβ hbr
    rw [hpay, hVdef]
    refine Real.iSup_le (fun ⟨k, hk⟩ => ?_) (mul_nonneg hpos.le hβ)
    have := hbr k
    simp only [Model.agentUtility, hpay] at this
    rw [div_le_iff₀ (hθ k hk)]
    have e : (M.law (Fin.last n)).weights (Fin.last m) * β *
        (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)) =
          (M.law (Fin.last n)).weights (Fin.last m) * β - (M.law k).weights (Fin.last m) * β := by
      field_simp
    linarith
  have hleast : IsLeast {M.payment (Pi.single (Fin.last m) β) (Fin.last n) | (β : ℝ)
      (_ : 0 ≤ β ∧ M.BestResponse (Pi.single (Fin.last m) β) (Fin.last n))} V := by
    refine ⟨⟨V / (M.law (Fin.last n)).weights (Fin.last m),
      ⟨div_nonneg hV hpos.le, hBR⟩, by rw [hpay]; field_simp⟩, ?_⟩
    rintro _ ⟨β, ⟨hβ, hbr⟩, rfl⟩
    exact lb β hβ hbr
  exact hleast.csInf_eq.symm

end TP3

end CorCandidates

/-- **main.tex Cor 27 (finite candidate set under TP₃).** Under the assumptions of Thm 18, the best
curvature for implementing `i` is the threshold `λ̄_i` (when it is finite). Thus
`CUR = max {max_{i : |λ̄_i| < ∞} U_i(λ̄_i), max_{i : λ̄_i = +∞} lim_{λ→∞} U_i(λ)}` (the limits
exist). For the top action `n` with `F_{nm} > 0`,
`lim_{λ→∞} P_n(λ) = max_{k<n} (c_n − c_k)/(1 − F_{km}/F_{nm})`, the cost of the best contract
that pays only on the top outcome. Actions are `Fin (n + 1)` and outcomes `Fin (m + 1)`, so that
the top ones are `Fin.last`. (The root-finding remark is not stated.) -/
def cor_candidates : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin (n + 1)) (Fin (m + 1))), IsTP3Setting M →
    (∀ (i : Fin (n + 1)) (r : ℝ), curvatureThreshold M i = r →
      r ∈ curvatureSet M i ∧ ∀ lam ∈ curvatureSet M i, curvedUtility M lam i ≤ curvedUtility M r i) ∧
    (∃ L : Fin (n + 1) → ℝ,
      (∀ i, curvatureThreshold M i = ⊤ →
        Tendsto (fun lam => curvedUtility M lam i) atTop (𝓝 (L i))) ∧
      CUR M = max
        (⨆ i : {i : Fin (n + 1) // ∃ r : ℝ, curvatureThreshold M i = r},
          curvedUtility M (curvatureThreshold M i).toReal i)
        (⨆ i : {i : Fin (n + 1) // curvatureThreshold M i = ⊤}, L i)) ∧
    (0 < (M.law (Fin.last n)).weights (Fin.last m) →
      Tendsto (fun lam => minCurvedPayment M lam (Fin.last n)) atTop
        (𝓝 (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m)))) ∧
      (⨆ k : {k : Fin (n + 1) // k < Fin.last n},
          (M.cost (Fin.last n) - M.cost k) /
            (1 - (M.law k).weights (Fin.last m) / (M.law (Fin.last n)).weights (Fin.last m))) =
        sInf {M.payment (Pi.single (Fin.last m) β) (Fin.last n) | (β : ℝ)
          (_ : 0 ≤ β ∧ M.BestResponse (Pi.single (Fin.last m) β) (Fin.last n))})

theorem cor_candidates_verdict : cor_candidates := by
  intro n m M hS
  exact ⟨fun i r hr => CorCandidates.threshold_spec hS i r hr,
    ⟨CorCandidates.limU M, fun _ ht => CorCandidates.tendsto_curvedUtility hS ht,
      CorCandidates.CUR_eq hS⟩,
    fun hpos => ⟨CorCandidates.tendsto_minCurvedPayment_last hS hpos,
      CorCandidates.iSup_eq_sInf hS hpos⟩⟩

end CurvedContracts
