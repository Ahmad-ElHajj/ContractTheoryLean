/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Theorem2
public import LinearContractTheory.Results.Theorem3
public import LinearContractTheory.Results.Theorem6

/-!
# main.tex Thm 31: gaps between linear, curved and optimal contracts (§7)

Source: main.tex §7, Theorem 31: main chain and (a)–(c).
Blueprint: `blueprint/curved/ThmGaps.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_gaps`: not flagged (main.tex's claim).
* `thm_gaps_a`: not flagged (main.tex's claim).
* `thm_gaps_b`: not flagged (main.tex's claim).
* `thm_gaps_c`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace ThmGaps

/-! ### Two-action settings on the rewards `(0, 1, H)` (for `thm_gaps_c`) -/

/-- The law `(1 − p, 0, p)` on three outcomes. -/
noncomputable def risky (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : StdSimplex ℝ (Fin 3) :=
  simplexOfFun ![1 - p, 0, p] (fun x => by fin_cases x <;> simp [h0, h1])
    (by simp [Fin.sum_univ_three])

theorem expectedUtility_risky (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (u : Fin 3 → ℝ) :
    expectedUtility u (risky p h0 h1) = (1 - p) * u 0 + p * u 2 := by
  rw [risky, expectedUtility_simplexOfFun, Fin.sum_univ_three]
  simp

/-- Two actions with laws `L0`, `L1`, costs `(0, c)`, rewards `(0, 1, H)`. -/
noncomputable def gapModel (L0 L1 : StdSimplex ℝ (Fin 3)) (c H : ℝ) (hc : 0 ≤ c) :
    Model (Fin 2) (Fin 3) where
  law := ![L0, L1]
  cost := ![0, c]
  cost_nonneg i := by fin_cases i <;> simp [hc]
  reward := ![0, 1, H]

/-- A two-action setting: nonnegative rewards, the costly action `1` has the higher mean and the
higher welfare, and action `0` is free. -/
theorem isSetting_fin2 {O : Type*} [Fintype O] (M : Model (Fin 2) O) (hr : ∀ j, 0 ≤ M.reward j)
    (hR : expReward M 0 < expReward M 1) (hc0 : M.cost 0 = 0) (hc1 : 0 < M.cost 1)
    (hw : expReward M 0 - M.cost 0 < expReward M 1 - M.cost 1) : IsSetting M := by
  refine ⟨hr, ⟨fun i j h => ?_, fun i j h => ?_⟩, ⟨1, fun a => ?_, fun a ha => ?_⟩, ⟨0, hc0⟩⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hR.ne
    · exact absurd h hR.ne'
    · rfl
  · fin_cases i <;> fin_cases j
    · exact absurd h (lt_irrefl _)
    · simpa [hc0] using hc1
    · exact absurd h (not_lt.2 hR.le)
    · exact absurd h (lt_irrefl _)
  · fin_cases a
    · exact hw.le
    · exact le_rfl
  · fin_cases a
    · exact absurd (ha 1) (not_le.2 hw)
    · rfl

/-- If the costly action `1` gets no more expected transfer than action `0` at curvature `λ`, it is
never a best response, so `CURat M λ ≤ R_0`. -/
theorem CURat_le_fin2 {O : Type*} [Fintype O] (M : Model (Fin 2) O) (hM : IsSetting M)
    {lam : ℝ} (hc : M.cost 0 < M.cost 1) (hΦ : expTransfer M lam 1 ≤ expTransfer M lam 0) :
    CURat M lam ≤ expReward M 0 := by
  refine (isLUB_CURat M lam).2 ?_
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨a, ha⟩ := exists_implements_curvedWage hM hα lam
  rw [payoff_curvedWage_of_implements ha]
  fin_cases a
  · have := mul_nonneg hα (expTransfer_nonneg M hM.1 lam 0)
    simp only [Fin.zero_eta]
    linarith
  · have hbr := (bestResponse_curvedWage_iff M lam).1 ha.1.1 0
    have := mul_le_mul_of_nonneg_left hΦ hα
    simp only [Fin.mk_one] at hbr
    linarith

/-- The linear contract at which the agent is indifferent between the two actions implements the
costly one (ties go to the principal, who prefers the higher welfare). -/
theorem ALG_ge_fin2 {O : Type*} [Fintype O] (M : Model (Fin 2) O) (hc0 : M.cost 0 = 0)
    (hR : expReward M 0 < expReward M 1) (hR0 : 0 ≤ expReward M 0) (hc1 : 0 ≤ M.cost 1)
    (hw : expReward M 0 - M.cost 0 ≤ expReward M 1 - M.cost 1) :
    (1 - M.cost 1 / (expReward M 1 - expReward M 0)) * expReward M 1 ≤ ALG M := by
  have hd : 0 < expReward M 1 - expReward M 0 := by linarith
  set α := M.cost 1 / (expReward M 1 - expReward M 0) with hα_def
  have hα : 0 ≤ α := div_nonneg hc1 hd.le
  have htie : α * expReward M 1 - M.cost 1 = α * expReward M 0 - M.cost 0 := by
    rw [hc0, hα_def]
    field_simp
    ring
  have himp : Implements M (linearWage M α) 1 := by
    refine (implements_linearWage_iff_onUpperEnvelopeWelfare M α 1).2
      ⟨?_, Fin.forall_fin_two.2 ⟨htie.ge, le_rfl⟩, Fin.forall_fin_two.2 ⟨fun _ => hw, fun _ => le_rfl⟩⟩
    rw [htie, hc0]
    exact sub_nonneg.2 (by simpa using mul_nonneg hα hR0)
  have := payoff_le_ALG (M := M) hα
  rwa [payoff_linearWage_of_implements himp] at this

/-- `φ_λ(y_k) ≤ e^{−λ g} φ_λ(y_N)` once `y_N − y_k ≥ g` and `λ ≥ 0`. -/
theorem curvedTransform_le_exp_gap {lam g a b : ℝ} (hl : 0 ≤ lam) (hab : a ≤ b) (hg : g ≤ b - a)
    (hb : 0 ≤ curvedTransform lam b) :
    curvedTransform lam a ≤ Real.exp (-(lam * g)) * curvedTransform lam b := by
  refine (curvedTransform_le_exp_mul hab).trans (mul_le_mul_of_nonneg_right ?_ hb)
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hg hl))

end ThmGaps

open ThmGaps

/-- **main.tex Thm 31 (gaps), main chain.** For every instance with `n` actions,
`LIN ≤ CUR ≤ OPT ≤ W ≤ n · LIN`. -/
def thm_gaps : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ALG M ≤ CUR M ∧ CUR M ≤ OPT M ∧ OPT M ≤ maxWelfare M ∧
      maxWelfare M ≤ Fintype.card A * ALG M

theorem thm_gaps_verdict : thm_gaps := by
  intro A O _ _ M hM
  obtain ⟨h1, h2⟩ := ALG_le_CUR_le_OPT M hM
  have : Nonempty A := ⟨hM.2.2.2.choose⟩
  refine ⟨h1, h2, OPT_le_of_welfare_le hM.2.2.2 fun a => le_ciSup (Finite.bddAbove_range _) a,
    ciSup_le fun a => (theorem2_welfare M hM a).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (N_le_card M)) (ALG_nonneg hM.1)

/-- **main.tex Thm 31(a) (curved versus linear is tight).** For every `n` and `δ > 0` there is an
instance with `CUR ≥ (n − δ) · LIN`. As in Stage B, a ratio claim is stated with `0 < LIN`
(otherwise any instance with `LIN = 0` satisfies it). -/
def thm_gaps_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ →
    ∃ (m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧ 0 < ALG M ∧ (n - δ) * ALG M ≤ CUR M

theorem thm_gaps_a_verdict : thm_gaps_a := by
  intro n hn δ hδ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hq0 : 0 < min (1/2 : ℝ) (δ / (2 * n)) := lt_min (by norm_num) (by positivity)
  have hq1 : min (1/2 : ℝ) (δ / (2 * n)) < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hqδ : min (1/2 : ℝ) (δ / (2 * n)) ≤ δ / (2 * n) := min_le_right _ _
  generalize min (1/2 : ℝ) (δ / (2 * n)) = q at hq0 hq1 hqδ
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
  have hMset : IsSetting (Theorem3.ladderModel n 0 hq le_rfl) :=
    (Theorem3.isMLRPSetting_ladderModel n hq hn).1.1
  have hALG : ALG (Theorem3.ladderModel n 0 hq le_rfl) = 1 :=
    Theorem3.ALG_ladderModel_eq_one n 0 hq le_rfl ⟨0, hn⟩ (by simp)
  refine ⟨n, Theorem3.ladderModel n 0 hq le_rfl, hMset, by rw [hALG]; norm_num, ?_⟩
  rw [hALG, mul_one]
  generalize hM : Theorem3.ladderModel n 0 hq le_rfl = M at hMset
  -- the data of the ladder
  have hpay : ∀ t i, M.payment t i = t i := fun t i => by
    rw [← hM]; exact Theorem3.payment_pointMassModel _ _ _ t i
  have hrew : ∀ i : Fin n, M.reward i = q⁻¹ ^ (i : ℕ) := fun i => by
    rw [← hM]; rfl
  have hΦ : ∀ lam (i : Fin n), expTransfer M lam i = curvedTransform lam (q⁻¹ ^ (i : ℕ)) :=
    fun lam i => by simp only [expTransfer, hpay, hrew]
  have hR : ∀ i : Fin n, expReward M i = q⁻¹ ^ (i : ℕ) := fun i => by
    rw [expReward, hpay, hrew]
  have hz : M.cost ⟨0, hn⟩ = 0 := by
    rw [← hM]; exact Theorem3.ladderCost_zero 0
  -- the top action `N`, its welfare `1 + (n − 1)(1 − q)`
  set N : Fin n := ⟨n - 1, by omega⟩ with hN
  have hwN : expReward M N - M.cost N = 1 + ((n : ℝ) - 1) * (1 - q) := by
    have := Theorem3.welfare_ladderModel n 0 hq le_rfl N
    rw [hM] at this
    rw [← welfare, this, hN]
    simp [Nat.cast_pred hn]
  have hq1' : 1 < q⁻¹ := one_lt_inv₀ hq0 |>.2 hq1
  set yN : ℝ := q⁻¹ ^ (n - 1) with hyN
  have hyN1 : 1 ≤ yN := one_le_pow₀ hq1'.le
  set C : ℝ := M.cost N with hC_def
  have hC : 0 ≤ C := M.cost_nonneg N
  have hr : (0 : ℝ) < δ / 2 := by positivity
  set g : ℝ := yN - q⁻¹ ^ (n - 2) with hg_def
  set lam : ℝ := (C + δ / 2) / (δ / 2 * g) with hlam_def
  have hφN : 0 < curvedTransform lam yN := curvedTransform_pos (by linarith)
  set α : ℝ := (C + δ / 2) / curvedTransform lam yN with hα_def
  have hα : 0 ≤ α := div_nonneg (by linarith) hφN.le
  have hΦN : α * expTransfer M lam N = C + δ / 2 := by
    rw [hΦ]
    show α * curvedTransform lam yN = C + δ / 2
    rw [hα_def, div_mul_cancel₀ _ hφN.ne']
  -- `N` is the agent's strict best response
  have hstrict : ∀ j, j ≠ N → M.agentUtility (curvedWage M α lam) j <
      M.agentUtility (curvedWage M α lam) N := by
    intro j hj
    have hjN : (j : ℕ) < n - 1 := by
      have := j.isLt
      have : (j : ℕ) ≠ n - 1 := fun h => hj (Fin.ext h)
      omega
    have hj2 : (j : ℕ) ≤ n - 2 := by omega
    have hg : 0 < g := by
      rw [hg_def, hyN, sub_pos]
      exact pow_lt_pow_right₀ hq1' (by omega)
    have hlam : 0 < lam := by positivity
    have hlg : lam * g = (C + δ / 2) / (δ / 2) := by
      rw [hlam_def]; field_simp
    have hyj : q⁻¹ ^ (j : ℕ) ≤ q⁻¹ ^ (n - 2) := pow_le_pow_right₀ hq1'.le hj2
    have hyjN : q⁻¹ ^ (j : ℕ) ≤ yN := hyj.trans (by rw [hg_def] at hg; linarith)
    have hφj := curvedTransform_le_exp_gap (g := g) hlam.le hyjN (by rw [hg_def]; linarith) hφN.le
    have hexp : (C + δ / 2) * Real.exp (-(lam * g)) < δ / 2 := by
      have h1 := Real.add_one_le_exp (lam * g)
      rw [hlg] at h1
      have h2 : C + δ / 2 < δ / 2 * Real.exp (lam * g) := by
        rw [hlg]
        have := (div_lt_iff₀' hr).1 (show (C + δ / 2) / (δ / 2) < (C + δ / 2) / (δ / 2) + 1 by
          linarith)
        nlinarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      linarith
    rw [agentUtility_curvedWage, agentUtility_curvedWage, hΦN, hΦ]
    have hcj := M.cost_nonneg j
    have : α * curvedTransform lam (q⁻¹ ^ (j : ℕ)) ≤ (C + δ / 2) * Real.exp (-(lam * g)) := by
      calc α * curvedTransform lam (q⁻¹ ^ (j : ℕ))
          ≤ α * (Real.exp (-(lam * g)) * curvedTransform lam yN) :=
            mul_le_mul_of_nonneg_left hφj hα
        _ = (C + δ / 2) * Real.exp (-(lam * g)) := by
            rw [hα_def]; field_simp
    linarith
  have himp : Implements M (curvedWage M α lam) N :=
    implements_of_strict_of_zero_cost (limitedLiability_curvedWage M lam hα hMset.1) hz hstrict
  have hpayoff := payoff_curvedWage_of_implements himp
  rw [hΦN] at hpayoff
  have hle := payoff_le_CUR M lam hα
  have hnq : ((n : ℝ) - 1) * q ≤ δ / 2 := by
    have : (n : ℝ) * q ≤ δ / 2 := by
      calc (n : ℝ) * q ≤ n * (δ / (2 * n)) := mul_le_mul_of_nonneg_left hqδ hn'.le
        _ = δ / 2 := by field_simp
    nlinarith
  rw [hpayoff] at hle
  nlinarith

/-- **main.tex Thm 31(b) (curved versus optimal).** `sup OPT/CUR ≤ n`; and, since curved contracts
are monotone (`CUR ≤ MON`), the worst case is at least that of monotone contracts, which by DRT
approaches `n − 1`: for every `n` and `ε > 0` some instance has `OPT ≥ (n − 1 − ε) CUR`. -/
def thm_gaps_b : Prop :=
  (∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    OPT M ≤ Fintype.card A * CUR M) ∧
  (∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O), IsSetting M →
    Monotone M.reward → CUR M ≤ MON M) ∧
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧ 0 < CUR M ∧
      (n - 1 - ε) * CUR M ≤ OPT M

theorem thm_gaps_b_verdict : thm_gaps_b := by
  refine ⟨fun {A O} _ _ M hM => ?_, fun {A O} _ _ _ M hM hmono => CUR_le_MON M hM.1 hmono,
    fun n hn ε hε => ?_⟩
  · obtain ⟨h, hN⟩ := theorem2 M hM
    calc OPT M ≤ N M * ALG M := h
      _ ≤ Fintype.card A * ALG M :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (ALG_nonneg hM.1)
      _ ≤ Fintype.card A * CUR M :=
          mul_le_mul_of_nonneg_left (ALG_le_CUR M) (Nat.cast_nonneg _)
  · obtain ⟨M, hM, hMON, hle⟩ := theorem6 n hn ε hε
    have hset : IsSetting M := hM.1.1
    have hCM : CUR M ≤ MON M := CUR_le_MON M hset.1 hM.1.2.1
    have hMO : MON M ≤ OPT M := MON_le_OPT M
    have hALG : 0 < ALG M := by
      by_contra h
      push Not at h
      have := (theorem2 M hset).1
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (N M) : (0 : ℝ) ≤ N M) h
      linarith
    refine ⟨4, M, hset, hALG.trans_le (ALG_le_CUR M), ?_⟩
    by_cases hs : 0 ≤ (n : ℝ) - 1 - ε
    · exact (mul_le_mul_of_nonneg_left hCM hs).trans hle
    · have h0 := OPT_nonneg (M := M) hset.1
      have := CUR_nonneg M hset.1
      nlinarith

/-- **main.tex Thm 31(c) (no universal curvature).** For every fixed `λ ≠ 0` and every `K` there is
a two-action instance on which the best contract of curvature `λ` earns less than `LIN/K`.
(`0 < K` is assumed: for `K ≤ 0` the bound `LIN/K ≤ 0` cannot be beaten, and `K = 0` is a junk
division.) -/
def thm_gaps_c : Prop :=
  ∀ lam : ℝ, lam ≠ 0 → ∀ K : ℝ, 0 < K →
    ∃ (m : ℕ) (M : Model (Fin 2) (Fin m)), IsSetting M ∧ CURat M lam < ALG M / K

theorem thm_gaps_c_verdict : thm_gaps_c := by
  intro lam hlam K hK
  rcases hlam.lt_or_gt with hneg | hpos
  · -- `λ < 0`: the costly action is a risky one, which concave contracts underpay
    have he1 : Real.exp lam < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hneg
    have he0 := Real.exp_pos lam
    have hp0 : 0 < 1 - Real.exp lam := by linarith
    have hp1 : 1 - Real.exp lam ≤ 1 := by linarith
    have hK2 : 0 ≤ K + 2 := by linarith
    set M := gapModel (StdSimplex.single 1) (risky (1 - Real.exp lam) hp0.le hp1) (K + 2)
      (2 * (K + 2) / (1 - Real.exp lam)) hK2 with hM_def
    have hpay0 : ∀ t, M.payment t 0 = t 1 := fun t => payment_eq_of_law_eq_single rfl t
    have hpay1 : ∀ t, M.payment t 1 = (1 - (1 - Real.exp lam)) * t 0 +
        (1 - Real.exp lam) * t 2 := fun t => expectedUtility_risky (1 - Real.exp lam) hp0.le hp1 t
    have hR0 : expReward M 0 = 1 := by rw [expReward, hpay0]; rfl
    have hR1 : expReward M 1 = 2 * (K + 2) := by
      rw [expReward, hpay1]
      show (1 - (1 - Real.exp lam)) * 0 + (1 - Real.exp lam) * (2 * (K + 2) / (1 - Real.exp lam))
        = _
      field_simp
      ring
    have hc0 : M.cost 0 = 0 := rfl
    have hc1 : M.cost 1 = K + 2 := rfl
    have hr : ∀ j, 0 ≤ M.reward j := fun j => by
      fin_cases j
      · simp [hM_def, gapModel]
      · simp [hM_def, gapModel]
      · simp only [hM_def, gapModel]; simp; positivity
    have hset : IsSetting M :=
      isSetting_fin2 M hr (by rw [hR0, hR1]; linarith) hc0 (by rw [hc1]; linarith)
        (by rw [hR0, hR1, hc0, hc1]; linarith)
    have hΦ : expTransfer M lam 1 ≤ expTransfer M lam 0 := by
      rw [expTransfer, expTransfer, hpay0, hpay1]
      show (1 - (1 - Real.exp lam)) * curvedTransform lam 0 +
          (1 - Real.exp lam) * curvedTransform lam (2 * (K + 2) / (1 - Real.exp lam)) ≤
        curvedTransform lam 1
      have hcap := curvedTransform_lt_inv_abs hneg (2 * (K + 2) / (1 - Real.exp lam))
      rw [abs_of_neg hneg] at hcap
      have h1eq : curvedTransform lam 1 = (1 - Real.exp lam) * (1 / -lam) := by
        rw [curvedTransform_of_ne hneg.ne, mul_one, div_eq_mul_one_div,
          show 1 / lam = -(1 / -lam) by rw [one_div_neg_eq_neg_one_div, neg_neg]]
        ring
      have : (1 - Real.exp lam) * curvedTransform lam (2 * (K + 2) / (1 - Real.exp lam)) ≤
          (1 - Real.exp lam) * (1 / -lam) := mul_le_mul_of_nonneg_left hcap.le hp0.le
      rw [curvedTransform_zero_right, h1eq]
      linarith
    have hCUR := CURat_le_fin2 M hset (by rw [hc0, hc1]; linarith) hΦ
    have hALG := ALG_ge_fin2 M hc0 (by rw [hR0, hR1]; linarith) (by rw [hR0]; norm_num)
      (by rw [hc1]; linarith) (by rw [hR0, hR1, hc0, hc1]; linarith)
    rw [hR0, hR1, hc1] at hALG
    rw [hR0] at hCUR
    have hgt : K < ALG M := by
      refine lt_of_lt_of_le ?_ hALG
      have ha : (K + 2) / (2 * (K + 2) - 1) * (2 * (K + 2) - 1) = K + 2 :=
        div_mul_cancel₀ _ (by linarith)
      generalize (K + 2) / (2 * (K + 2) - 1) = a at ha ⊢
      have ha2 : 1/2 < a := by nlinarith
      nlinarith
    refine ⟨3, M, hset, hCUR.trans_lt ?_⟩
    rw [lt_div_iff₀ hK]
    linarith
  · -- `λ > 0`: the free action is a long-shot gamble, which convex contracts overpay
    have hf1 : 0 < curvedTransform lam 1 := curvedTransform_pos one_pos
    have hη0 : 0 < min (1/8 : ℝ) (1 / (2 * K)) := lt_min (by norm_num) (by positivity)
    have hη8 : min (1/8 : ℝ) (1 / (2 * K)) ≤ 1/8 := min_le_left _ _
    have hηK : min (1/8 : ℝ) (1 / (2 * K)) ≤ 1 / (2 * K) := min_le_right _ _
    generalize min (1/8 : ℝ) (1 / (2 * K)) = η at hη0 hη8 hηK
    have hH2 : (2 : ℝ) ≤ max 2 (4 * curvedTransform lam 1 / (lam * η)) := le_max_left _ _
    have hHb : 4 * curvedTransform lam 1 / (lam * η) ≤ max 2 (4 * curvedTransform lam 1 / (lam * η)) :=
      le_max_right _ _
    generalize max 2 (4 * curvedTransform lam 1 / (lam * η)) = H at hH2 hHb
    have hH0 : 0 < H := by linarith
    have hφH := curvedTransform_ge_sq hpos hH0.le
    have hφH0 : 0 < curvedTransform lam H := lt_of_lt_of_le (by positivity) hφH
    have hb : 4 * curvedTransform lam 1 ≤ lam * η * H := by
      rwa [div_le_iff₀' (by positivity)] at hHb
    -- `p = 2 φ_λ(1)/φ_λ(H)` and `u = p H ≤ η`
    have hu : 2 * curvedTransform lam 1 / curvedTransform lam H * H ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hφH0]
      have : η * (lam * H ^ 2 / 2) ≤ η * curvedTransform lam H :=
        mul_le_mul_of_nonneg_left hφH hη0.le
      nlinarith
    have hp0 : 0 ≤ 2 * curvedTransform lam 1 / curvedTransform lam H := by positivity
    have hp1 : 2 * curvedTransform lam 1 / curvedTransform lam H ≤ 1 := by nlinarith
    generalize hp : 2 * curvedTransform lam 1 / curvedTransform lam H = p at hp0 hp1 hu
    have hpφ : p * curvedTransform lam H = 2 * curvedTransform lam 1 := by
      rw [← hp]; field_simp
    set M := gapModel (risky p hp0 hp1) (StdSimplex.single 1) (1/4) H (by norm_num) with hM_def
    have hpay0 : ∀ t, M.payment t 0 = (1 - p) * t 0 + p * t 2 :=
      fun t => expectedUtility_risky p hp0 hp1 t
    have hpay1 : ∀ t, M.payment t 1 = t 1 := fun t => payment_eq_of_law_eq_single rfl t
    have hR0 : expReward M 0 = p * H := by
      rw [expReward, hpay0]
      show (1 - p) * 0 + p * H = _
      ring
    have hR1 : expReward M 1 = 1 := by rw [expReward, hpay1]; rfl
    have hc0 : M.cost 0 = 0 := rfl
    have hc1 : M.cost 1 = 1/4 := rfl
    have hr : ∀ j, 0 ≤ M.reward j := fun j => by
      fin_cases j
      · simp [hM_def, gapModel]
      · simp [hM_def, gapModel]
      · simp only [hM_def, gapModel]; simp; linarith
    have hset : IsSetting M :=
      isSetting_fin2 M hr (by rw [hR0, hR1]; linarith) hc0 (by rw [hc1]; norm_num)
        (by rw [hR0, hR1, hc0, hc1]; linarith)
    have hΦ : expTransfer M lam 1 ≤ expTransfer M lam 0 := by
      rw [expTransfer, expTransfer, hpay0, hpay1]
      show curvedTransform lam 1 ≤
        (1 - p) * curvedTransform lam 0 + p * curvedTransform lam H
      rw [curvedTransform_zero_right, hpφ]
      linarith
    have hCUR := CURat_le_fin2 M hset (by rw [hc0, hc1]; norm_num) hΦ
    have hALG := ALG_ge_fin2 M hc0 (by rw [hR0, hR1]; linarith) (by rw [hR0]; positivity)
      (by rw [hc1]; norm_num) (by rw [hR0, hR1, hc0, hc1]; linarith)
    rw [hR0, hR1, hc1] at hALG
    rw [hR0] at hCUR
    have h57 : 5/7 ≤ ALG M := by
      refine le_trans ?_ hALG
      have h1 : 0 < 1 - p * H := by linarith
      rw [mul_one, show (1 : ℝ) - 1/4 / (1 - p * H) = (3/4 - p * H) / (1 - p * H) by
        field_simp; ring, le_div_iff₀ h1]
      linarith
    refine ⟨3, M, hset, ?_⟩
    calc CURat M lam ≤ 1 / (2 * K) := hCUR.trans (hu.trans hηK)
      _ < 5/7 / K := by rw [div_lt_div_iff₀ (by positivity) hK]; nlinarith
      _ ≤ ALG M / K := div_le_div_of_nonneg_right h57 hK.le

end CurvedContracts
