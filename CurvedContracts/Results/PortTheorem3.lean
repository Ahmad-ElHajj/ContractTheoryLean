/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Results.MlrpGap
public import LinearContractTheory.Results.Theorem3

/-!
# Port of DRT Theorem 3

Source: DRT Thm 3 (PORTING #29, group G1); with the variant `port_theorem3_a_ge3` (fix pass 2, not
in DRT).
Blueprint: `blueprint/curved/PortTheorem3.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem3_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_theorem3_a_ge3`: **false** (by `mlrp_gap_upper`) (companion/variant table; auditors'
  analysis); see the `-- EXPECTED FALSE` comment.
* `port_theorem3_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- EXPECTED FALSE: at `n = 2`, `ε = 1/2` (PORTING §4, CT): by main.tex Cor 28 (`cor_two`),
-- `CUR = OPT` on every two-action MLRP setting, so `0 < CUR ∧ (3/2) CUR ≤ OPT` is impossible.
-- The refutation needs `cor_two_value` (or `OPT < (3/2) CUR` for `n = 2`). It also fails at every
-- `n ≥ 2` by `mlrp_gap_upper` (auditor E, round 2; see `port_theorem3_a_ge3`).
/-- **Port of DRT Thm 3 (sup over λ).** (PORTING #29(a).) For every `n` and `ε > 0` there is an
MLRP setting with `n` actions and `n` outcomes where curved contracts lose a factor of at least
`n − ε` (`0 < CUR` and `(n − ε) CUR ≤ OPT`), and `MON = OPT`. -/
def port_theorem3_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_a_verdict : ¬ port_theorem3_a := by
  intro h
  obtain ⟨M, hM, hpos, hle, -⟩ := h 3 (by norm_num) (1 / 2) (by norm_num)
  have hb := mlrp_gap_upper_verdict M hM (by norm_num)
  norm_num at hle hb
  linarith

-- EXPECTED FALSE: by `mlrp_gap_upper` (auditor E, round 2): on every MLRP setting with
-- `n ≥ 2` actions, `OPT ≤ (n − 1)·CUR`, so `(n − ε)·CUR ≤ OPT` fails for `ε < 1` (take `n = 3`,
-- `ε = 1/2`). The implication "bound ⇒ ¬ this claim" is kernel-checked in auditor E's scratch.
/-- **Variant of port `port_theorem3_a`; not in DRT.** As `port_theorem3_a`, but only for
`n ≥ 3` actions. The original is refuted at `n = 2` (auditors C and E, round 1: on every
two-action MLRP setting `CUR = OPT`, so `0 < CUR ∧ (3/2) CUR ≤ OPT` is impossible). For `n ≥ 3`
it is expected false too, by `mlrp_gap_upper` (auditor E, round 2); main.tex Open question 1
stays open beyond MLRP settings. -/
def port_theorem3_a_ge3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CUR M ∧ (n - ε) * CUR M ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_a_ge3_verdict : ¬ port_theorem3_a_ge3 := by
  intro h
  obtain ⟨M, hM, hpos, hle, -⟩ := h 3 (by norm_num) (1 / 2) (by norm_num)
  have hb := mlrp_gap_upper_verdict M hM (by norm_num)
  norm_num at hle hb
  linarith

namespace PortTheorem3

/-! ### `port_theorem3_b`: the rescaled ladder

DRT's Theorem 3 ladder, with rewards and costs scaled by a small `σ > 0`. A curved contract of
curvature `λ` on it behaves like one of curvature `σ λ` on the unscaled ladder, and the ratio bound
`curvedTransform_ratio_bound` shows that it then earns at most `σ (1 + |λ| σ B²)`, against
`ALG = σ` for linear contracts and `OPT = MON = σ (1 + k (1 − δ))`. This is self-contained: it uses
no scaling API, only Stage B's point-mass and ladder lemmas. -/

open Theorem3

/-- The key ratio bound for `φ_μ`: for `0 ≤ y ≤ y'`,
`y' e^{−|μ| y'} (φ_μ(y') − φ_μ(y)) ≤ (y' − y) φ_μ(y')`. At `μ = 0` it is an equality. -/
theorem curvedTransform_ratio_bound (μ : ℝ) {y y' : ℝ} (hy : 0 ≤ y) (hyy' : y ≤ y') :
    y' * Real.exp (-(|μ| * y')) * (curvedTransform μ y' - curvedTransform μ y) ≤
      (y' - y) * curvedTransform μ y' := by
  have hy' : 0 ≤ y' := hy.trans hyy'
  rcases lt_trichotomy μ 0 with h | h | h
  · rw [abs_of_neg h, neg_mul, neg_neg]
    simp only [curvedTransform, h.ne, ↓reduceIte]
    -- (a) `φ(y') − φ(y) ≤ y' − y`
    have ha : (Real.exp (μ * y') - 1) / μ - (Real.exp (μ * y) - 1) / μ ≤ y' - y := by
      rw [div_sub_div_same, div_le_iff_of_neg h]
      have h1 : Real.exp (μ * y') = Real.exp (μ * y) * Real.exp (μ * (y' - y)) := by
        rw [← Real.exp_add]; ring_nf
      have h2 := Real.add_one_le_exp (μ * (y' - y))
      have h3 : Real.exp (μ * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h4 : 0 < Real.exp (μ * y) := Real.exp_pos _
      have h5 : μ * (y' - y) ≤ 0 := by nlinarith
      have h6 : Real.exp (μ * y) * (μ * (y' - y)) ≥ μ * (y' - y) := by nlinarith
      nlinarith
    -- (b) `y' e^{μ y'} ≤ φ(y')`
    have hb : y' * Real.exp (μ * y') ≤ (Real.exp (μ * y') - 1) / μ := by
      rw [le_div_iff_of_neg h]
      have h1 := Real.add_one_le_exp (-(μ * y'))
      have h2 : Real.exp (-(μ * y')) * Real.exp (μ * y') = 1 := by
        rw [← Real.exp_add]; simp
      have h3 : 0 < Real.exp (μ * y') := Real.exp_pos _
      nlinarith
    have hpos : 0 ≤ y' * Real.exp (μ * y') := mul_nonneg hy' (Real.exp_pos _).le
    calc y' * Real.exp (μ * y') * ((Real.exp (μ * y') - 1) / μ - (Real.exp (μ * y) - 1) / μ)
        ≤ y' * Real.exp (μ * y') * (y' - y) := mul_le_mul_of_nonneg_left ha hpos
      _ = (y' - y) * (y' * Real.exp (μ * y')) := by ring
      _ ≤ (y' - y) * ((Real.exp (μ * y') - 1) / μ) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
  · subst h
    simp [curvedTransform]
    nlinarith
  · rw [abs_of_pos h]
    simp only [curvedTransform, h.ne', ↓reduceIte]
    -- (a) `φ(y') − φ(y) ≤ (y' − y) e^{μ y'}`
    have ha : (Real.exp (μ * y') - 1) / μ - (Real.exp (μ * y) - 1) / μ ≤
        (y' - y) * Real.exp (μ * y') := by
      rw [div_sub_div_same, div_le_iff₀ h]
      have h1 : Real.exp (μ * y) = Real.exp (μ * y') * Real.exp (-(μ * (y' - y))) := by
        rw [← Real.exp_add]; ring_nf
      have h2 := Real.add_one_le_exp (-(μ * (y' - y)))
      have h4 : 0 < Real.exp (μ * y') := Real.exp_pos _
      nlinarith
    -- (b) `y' ≤ φ(y')`
    have hb : y' ≤ (Real.exp (μ * y') - 1) / μ := by
      rw [le_div_iff₀ h]
      have := Real.add_one_le_exp (μ * y')
      linarith
    have he : Real.exp (-(μ * y')) * Real.exp (μ * y') = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 ≤ y' * Real.exp (-(μ * y')) := mul_nonneg hy' (Real.exp_pos _).le
    calc y' * Real.exp (-(μ * y')) * ((Real.exp (μ * y') - 1) / μ - (Real.exp (μ * y) - 1) / μ)
        ≤ y' * Real.exp (-(μ * y')) * ((y' - y) * Real.exp (μ * y')) :=
          mul_le_mul_of_nonneg_left ha hpos
      _ = (y' - y) * y' := by
          rw [show y' * Real.exp (-(μ * y')) * ((y' - y) * Real.exp (μ * y')) =
            (y' - y) * y' * (Real.exp (-(μ * y')) * Real.exp (μ * y')) by ring, he, mul_one]
      _ ≤ (y' - y) * ((Real.exp (μ * y') - 1) / μ) :=
          mul_le_mul_of_nonneg_left hb (by linarith)

private theorem curvedTransform_nonneg' {lam y : ℝ} (hy : 0 ≤ y) : 0 ≤ curvedTransform lam y := by
  have h0 := curvedTransform_ratio_bound lam le_rfl hy
  rcases lt_trichotomy lam 0 with h | h | h
  · simp only [curvedTransform, h.ne, ↓reduceIte]
    rw [div_nonneg_iff]; right
    exact ⟨by linarith [Real.exp_le_one_iff.2 (by nlinarith : lam * y ≤ 0)], h.le⟩
  · subst h; simpa [curvedTransform] using hy
  · simp only [curvedTransform, h.ne', ↓reduceIte]
    exact div_nonneg (by linarith [Real.one_le_exp (by positivity : 0 ≤ lam * y)]) h.le

section ScaledLadder

variable (n : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ} (hσ : 0 < σ)

/-- DRT's Theorem 3 ladder (`ladderModel n 0`), with rewards and costs scaled by `σ > 0`:
action `i` leads to outcome `i` surely, `x_i = σ δ⁻ⁱ`, `c_i = σ c^{ladder}_i`. -/
noncomputable def scaledLadder : Model (Fin n) (Fin n) :=
  pointMassModel (fun i => σ * δ⁻¹ ^ (i : ℕ)) (fun i => σ * ladderCost δ 0 i)
    (fun i => mul_nonneg hσ.le (ladderCost_nonneg hδ.1 hδ.2 le_rfl i))

theorem payment_scaledLadder (t : Fin n → ℝ) (i : Fin n) :
    (scaledLadder n hδ hσ).payment t i = t i :=
  payment_pointMassModel _ _ _ t i

theorem expReward_scaledLadder (i : Fin n) :
    expReward (scaledLadder n hδ hσ) i = σ * δ⁻¹ ^ (i : ℕ) :=
  expReward_pointMassModel _ _ _ i

theorem welfare_scaledLadder (i : Fin n) :
    welfare (scaledLadder n hδ hσ) i = σ * (1 + (i : ℕ) * (1 - δ)) := by
  rw [welfare, expReward_scaledLadder]
  change σ * _ - σ * ladderCost δ 0 i = _
  rw [← mul_sub, ladder_welfare, sub_zero]

theorem strictMono_reward_scaledLadder : StrictMono (scaledLadder n hδ hσ).reward :=
  fun _ _ hij => mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ((one_lt_inv₀ hδ.1).mpr hδ.2) hij) hσ

theorem strictMono_cost_scaledLadder : StrictMono (scaledLadder n hδ hσ).cost :=
  fun _ _ hij => mul_lt_mul_of_pos_left (ladderCost_strictMono hδ.1 hδ.2 0 hij) hσ

theorem isMLRPSetting_scaledLadder (hn : 0 < n) : IsMLRPSetting (scaledLadder n hδ hσ) := by
  have hR : StrictMono (expReward (scaledLadder n hδ hσ)) := by
    intro i j hij
    rw [expReward_scaledLadder, expReward_scaledLadder]
    exact strictMono_reward_scaledLadder n hδ hσ hij
  have hW : StrictMono fun i =>
      expReward (scaledLadder n hδ hσ) i - (scaledLadder n hδ hσ).cost i := by
    intro i j hij
    have h := welfare_scaledLadder n hδ hσ i
    have h' := welfare_scaledLadder n hδ hσ j
    rw [welfare] at h h'
    dsimp only
    rw [h, h']
    have hij' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have : 0 < 1 - δ := by linarith [hδ.2]
    have : 0 < ((j : ℕ) - (i : ℕ) : ℝ) * (1 - δ) := mul_pos (by linarith) this
    nlinarith
  refine ⟨⟨⟨fun j => mul_nonneg hσ.le (pow_nonneg (inv_nonneg.mpr hδ.1.le) _),
    noDominatedActions_of_strictMono hR (strictMono_cost_scaledLadder n hδ hσ),
    uniqueWelfareMaximizer_of_strictMono hn hW, ⟨⟨0, hn⟩, ?_⟩⟩,
    (strictMono_reward_scaledLadder n hδ hσ).monotone,
    everyOutcomeReachable_pointMassModel _ _ _⟩,
    strictMono_reward_scaledLadder n hδ hσ,
    mlrp_pointMassModel _ _ _ (strictMono_cost_scaledLadder n hδ hσ)⟩
  change σ * ladderCost δ 0 0 = 0
  rw [ladderCost_zero, mul_zero]

/-- `OPT = MON = σ (1 + k (1 − δ))` on the scaled ladder with `k + 1` actions. -/
theorem OPT_scaledLadder (k : ℕ) :
    OPT (scaledLadder (k + 1) hδ hσ) = σ * (1 + k * (1 - δ)) ∧
      MON (scaledLadder (k + 1) hδ hσ) = OPT (scaledLadder (k + 1) hδ hσ) := by
  set M := scaledLadder (k + 1) hδ hσ
  have htop : ∀ j : Fin (k + 1), j ≤ Fin.last k := Fin.le_last
  have hmax : ∀ j : Fin (k + 1), σ * δ⁻¹ ^ (j : ℕ) - σ * ladderCost δ 0 j ≤
      σ * δ⁻¹ ^ ((Fin.last k : Fin (k + 1)) : ℕ) - σ * ladderCost δ 0 (Fin.last k : Fin (k + 1)) :=
    fun j => by
      rw [← mul_sub, ← mul_sub, ladder_welfare, ladder_welfare]
      have hj : ((j : ℕ) : ℝ) ≤ (Fin.last k : ℕ) := by
        exact_mod_cast Fin.le_iff_val_le_val.mp (htop j)
      have : 0 < 1 - δ := by linarith [hδ.2]
      have : ((j : ℕ) : ℝ) * (1 - δ) ≤ (Fin.last k : ℕ) * (1 - δ) :=
        mul_le_mul_of_nonneg_right hj this.le
      nlinarith
  obtain ⟨-, hpay⟩ := implements_single_pointMassModel (fun i : Fin (k + 1) => σ * δ⁻¹ ^ (i : ℕ))
    (fun i => σ * ladderCost δ 0 i)
    (fun i => mul_nonneg hσ.le (ladderCost_nonneg hδ.1 hδ.2 le_rfl i)) hmax
  rw [← mul_sub, ladder_welfare, Fin.val_last, sub_zero] at hpay
  obtain ⟨hLL, hmono⟩ := single_top_limitedLiability_monotone htop
    (mul_nonneg hσ.le (ladderCost_nonneg hδ.1 hδ.2 le_rfl (Fin.last k : ℕ)))
  have hOPT : OPT M ≤ σ * (1 + k * (1 - δ)) := by
    refine OPT_le_of_welfare_le ⟨0, ?_⟩ fun j => ?_
    · change σ * ladderCost δ 0 0 = 0
      rw [ladderCost_zero, mul_zero]
    · rw [welfare_scaledLadder]
      have hj : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      have : 0 < 1 - δ := by linarith [hδ.2]
      have : ((j : ℕ) : ℝ) * (1 - δ) ≤ k * (1 - δ) := mul_le_mul_of_nonneg_right hj this.le
      nlinarith
  have hMON : σ * (1 + k * (1 - δ)) ≤ MON M := hpay ▸ payoff_le_MON hLL hmono
  have hMO := MON_le_OPT M
  exact ⟨le_antisymm hOPT (hMON.trans hMO), le_antisymm hMO (hOPT.trans hMON)⟩

/-- **Small-curvature bound on the scaled ladder.** Every curved contract `(α, λ)` with `α ≥ 0`
earns at most `σ (1 + |λ| σ B²)`, where `B = δ⁻ⁿ` bounds the unscaled rewards. -/
theorem payoff_curvedWage_scaledLadder_le (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    payoff (scaledLadder n hδ hσ) (curvedWage (scaledLadder n hδ hσ) α lam) ≤
      σ * (1 + |lam| * σ * (δ⁻¹ ^ n) ^ 2) := by
  set M := scaledLadder n hδ hσ
  have hx : ∀ j : Fin n, M.reward j = σ * δ⁻¹ ^ (j : ℕ) := fun _ => rfl
  have hc : ∀ j : Fin n, M.cost j = σ * ladderCost δ 0 j := fun _ => rfl
  have hLL : Model.LimitedLiability (curvedWage M α lam) := fun j =>
    mul_nonneg hα (curvedTransform_nonneg' (by
      rw [hx]; exact mul_nonneg hσ.le (pow_nonneg (inv_nonneg.mpr hδ.1.le) _)))
  have hz : HasZeroCostAction M.cost := ⟨⟨0, hn⟩, by rw [hc]; simp [ladderCost_zero]⟩
  obtain ⟨i, hi⟩ := exists_implements hz hLL
  rw [payoff_eq hi]
  have hU : ∀ j, M.agentUtility (curvedWage M α lam) j =
      α * curvedTransform lam (σ * δ⁻¹ ^ (j : ℕ)) - σ * ladderCost δ 0 j := fun j => by
    rw [Model.agentUtility, payment_scaledLadder]
    rfl
  have hprof : M.profit (curvedWage M α lam) i =
      σ * δ⁻¹ ^ (i : ℕ) - α * curvedTransform lam (σ * δ⁻¹ ^ (i : ℕ)) := by
    rw [Model.profit, payment_scaledLadder, payment_scaledLadder]
    rfl
  rw [hprof]
  have hB1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ.1).mpr hδ.2.le
  have hsq : 0 ≤ |lam| * σ * (δ⁻¹ ^ n) ^ 2 := by positivity
  obtain ⟨i, hi'⟩ := i
  cases i with
  | zero =>
    have : 0 ≤ α * curvedTransform lam (σ * δ⁻¹ ^ 0) :=
      mul_nonneg hα (curvedTransform_nonneg' (by simp [hσ.le]))
    simp only [pow_zero, mul_one] at this ⊢
    nlinarith
  | succ j =>
    have hbr := hi.1.1 ⟨j, by omega⟩
    rw [hU, hU] at hbr
    simp only at hbr
    set X := δ⁻¹ ^ (j + 1) with hX
    have hxj : δ⁻¹ ^ j = δ * X := inv_pow_eq_mul_inv_pow_succ hδ.1.ne' j
    have hD := ladderCost_succ_sub hδ.1.ne' 0 j
    rw [hxj] at hbr
    have hX1 : 1 < X := one_lt_inv_pow hδ.1 hδ.2 (Nat.succ_ne_zero j)
    have h1δ : 0 < 1 - δ := by linarith [hδ.2]
    -- IC against `j`: `α (φ(σX) − φ(σδX)) ≥ σ (1 − δ)(X − 1)`
    have hIC : σ * ((1 - δ) * (X - 1)) ≤
        α * (curvedTransform lam (σ * X) - curvedTransform lam (σ * (δ * X))) := by
      have : σ * ladderCost δ 0 (j + 1) - σ * ladderCost δ 0 j = σ * ((1 - δ) * (X - 1)) := by
        rw [← mul_sub, hD]
      linarith
    -- the ratio bound, at `y = σ δ X ≤ y' = σ X`
    set a := |lam| * (σ * X) with ha
    have hσX : 0 < σ * X := mul_pos hσ (by linarith)
    have hratio := curvedTransform_ratio_bound lam (y := σ * (δ * X)) (y' := σ * X)
      (by have := hδ.1; positivity) (by nlinarith [hδ.2])
    -- multiply by `α ≥ 0` and combine with IC
    have hE : 0 < Real.exp (-a) := Real.exp_pos _
    have key : σ * X * Real.exp (-a) * (σ * ((1 - δ) * (X - 1))) ≤
        σ * X * (1 - δ) * (α * curvedTransform lam (σ * X)) := by
      have h1 : σ * X * Real.exp (-a) * (σ * ((1 - δ) * (X - 1))) ≤
          σ * X * Real.exp (-a) *
            (α * (curvedTransform lam (σ * X) - curvedTransform lam (σ * (δ * X)))) :=
        mul_le_mul_of_nonneg_left hIC (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hratio hα
      calc _ ≤ _ := h1
        _ = α * (σ * X * Real.exp (-(|lam| * (σ * X))) *
              (curvedTransform lam (σ * X) - curvedTransform lam (σ * (δ * X)))) := by
            rw [ha]; ring
        _ ≤ α * ((σ * X - σ * (δ * X)) * curvedTransform lam (σ * X)) := h2
        _ = σ * X * (1 - δ) * (α * curvedTransform lam (σ * X)) := by ring
    have hpos : 0 < σ * X * (1 - δ) := mul_pos hσX h1δ
    have key' : Real.exp (-a) * (σ * (X - 1)) ≤ α * curvedTransform lam (σ * X) := by
      have : σ * X * (1 - δ) * (Real.exp (-a) * (σ * (X - 1))) ≤
          σ * X * (1 - δ) * (α * curvedTransform lam (σ * X)) := by
        calc _ = σ * X * Real.exp (-a) * (σ * ((1 - δ) * (X - 1))) := by ring
          _ ≤ _ := key
      exact le_of_mul_le_mul_left this hpos
    -- `1 − e^{−a} ≤ a`
    have hexp : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
    have hXB : X ≤ δ⁻¹ ^ n := pow_le_pow_right₀ hB1 (by omega)
    have hXB2 : X ^ 2 ≤ (δ⁻¹ ^ n) ^ 2 := pow_le_pow_left₀ (by linarith) hXB 2
    have ha0 : 0 ≤ a := by positivity
    have hfin : σ * X - α * curvedTransform lam (σ * X) ≤ σ * (1 + |lam| * σ * X ^ 2) := by
      have : σ * (X - 1) * (1 - Real.exp (-a)) ≤ σ * (X - 1) * a :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      have : σ * (X - 1) * a ≤ σ * X * a := by nlinarith
      rw [ha] at this
      nlinarith
    have : σ * (1 + |lam| * σ * X ^ 2) ≤ σ * (1 + |lam| * σ * (δ⁻¹ ^ n) ^ 2) := by
      have : |lam| * σ * X ^ 2 ≤ |lam| * σ * (δ⁻¹ ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left hXB2 (by positivity)
      nlinarith
    linarith

end ScaledLadder

/-- `port_theorem3_b`, proved: the scaled ladder `scaledLadder (k + 1) hδ hσ`, with `δ` as in DRT's
Theorem 3 and `σ` small enough that the effective curvature `σ λ` costs at most a factor
`1 + ε/(2n)`. -/
theorem port_theorem3_b_proof (lam : ℝ) (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ MON M = OPT M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  set δ : ℝ := min (1 / 2) (ε / (2 * (k + 1))) with hδdef
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδε : δ * (k + 1) ≤ ε / 2 := by
    have := min_le_right (1 / 2 : ℝ) (ε / (2 * (k + 1)))
    rw [← hδdef] at this
    calc δ * (k + 1) ≤ ε / (2 * (k + 1)) * (k + 1) := by gcongr
      _ = ε / 2 := by field_simp
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0, hδ1⟩
  set B : ℝ := δ⁻¹ ^ (k + 1) with hBdef
  set η : ℝ := ε / (2 * (k + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hB : 0 < B := by positivity
  set σ : ℝ := η / ((|lam| + 1) * B ^ 2) with hσdef
  have hσ : 0 < σ := by positivity
  have hsmall : |lam| * σ * B ^ 2 ≤ η := by
    have h1 : |lam| * σ * B ^ 2 = η * (|lam| / (|lam| + 1)) := by
      rw [hσdef]; field_simp
    rw [h1]
    exact mul_le_of_le_one_right hη.le
      (div_le_one_of_le₀ (by linarith) (by positivity))
  set M := scaledLadder (k + 1) hδ hσ with hMdef
  obtain ⟨hOPT, hMON⟩ := OPT_scaledLadder hδ hσ k
  have hbdd : BddAbove {payoff M (curvedWage M α lam) | (α : ℝ) (_ : 0 ≤ α)} :=
    ⟨∑ a, |welfare M a|, by rintro _ ⟨α, -, rfl⟩; exact payoff_le _⟩
  have hup : CURat M lam ≤ σ * (1 + η) := by
    refine csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    have h := payoff_curvedWage_scaledLadder_le (k + 1) hδ hσ (by omega) hα lam
    have : σ * (1 + |lam| * σ * B ^ 2) ≤ σ * (1 + η) :=
      mul_le_mul_of_nonneg_left (by linarith) hσ.le
    exact h.trans this
  have hlow : σ ≤ CURat M lam := by
    have h1 : payoff M (curvedWage M 0 lam) ≤ CURat M lam := le_csSup hbdd ⟨0, le_rfl, rfl⟩
    have hzero : curvedWage M 0 lam = 0 := by funext j; simp [curvedWage]
    have hc0 : M.cost ⟨0, by omega⟩ = 0 := by
      change σ * ladderCost δ 0 0 = 0
      rw [ladderCost_zero, mul_zero]
    have hbr : M.BestResponse (curvedWage M 0 lam) ⟨0, by omega⟩ := by
      intro j
      rw [hzero, Model.agentUtility, Model.agentUtility, payment_scaledLadder, payment_scaledLadder,
        hc0]
      simp only [Pi.zero_apply, zero_sub, sub_zero, neg_nonpos]
      exact M.cost_nonneg j
    have hLL0 : Model.LimitedLiability (curvedWage M 0 lam) := by
      rw [hzero]; intro j; exact le_rfl
    have h2 := profit_le_payoff ⟨_, hc0⟩ hLL0 hbr
    have h3 : M.profit (curvedWage M 0 lam) ⟨0, by omega⟩ = σ := by
      rw [Model.profit, payment_scaledLadder, payment_scaledLadder, hzero]
      change σ * δ⁻¹ ^ 0 - 0 = σ
      simp
    linarith
  refine ⟨M, isMLRPSetting_scaledLadder (k + 1) hδ hσ (by omega), by linarith, ?_, hMON⟩
  rw [hOPT]
  push_cast
  have hOPT0 : 0 ≤ σ * (1 + k * (1 - δ)) := by
    have : 0 ≤ (k : ℝ) * (1 - δ) := mul_nonneg k.cast_nonneg (by linarith)
    positivity
  rcases le_or_gt ((k : ℝ) + 1 - ε) 0 with hneg | hpos
  · have : ((k : ℝ) + 1 - ε) * CURat M lam ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith
  · calc ((k : ℝ) + 1 - ε) * CURat M lam ≤ ((k : ℝ) + 1 - ε) * (σ * (1 + η)) :=
          mul_le_mul_of_nonneg_left hup hpos.le
      _ ≤ σ * (1 + k * (1 - δ)) := by
        have h1 : ((k : ℝ) + 1 - ε) * η ≤ (k + 1) * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη.le
        have h2 : ((k : ℝ) + 1) * η = ε / 2 := by rw [hηdef]; field_simp
        have h3 : (k : ℝ) * δ ≤ ε / 2 := by nlinarith
        have h4 : ((k : ℝ) + 1 - ε) * (1 + η) ≤ 1 + k * (1 - δ) := by nlinarith
        calc ((k : ℝ) + 1 - ε) * (σ * (1 + η)) = σ * (((k : ℝ) + 1 - ε) * (1 + η)) := by ring
          _ ≤ σ * (1 + k * (1 - δ)) := mul_le_mul_of_nonneg_left h4 hσ.le

end PortTheorem3

/-- **Port of DRT Thm 3 (fixed λ).** (PORTING #29(b).) For every curvature `λ`, `n` and `ε > 0`
there is an MLRP setting with `n` actions and `n` outcomes where curved contracts of curvature
`λ` lose a factor of at least `n − ε` (`0 < CURat λ` and `(n − ε) CURat λ ≤ OPT`), and
`MON = OPT`.

Note (auditor C, round 1): with the binder order `∀ λ ∃ M`, this follows from DRT Thm 3 by
rescaling (`G_k = (k c, F, k x)` has effective curvature `k λ → 0`) together with upper
semicontinuity of the payoff at `λ = 0`, so it carries little information beyond DRT. The order
`∃ M ∀ λ` would coincide with the sup port `port_theorem3_a`. -/
def port_theorem3_b : Prop :=
  ∀ lam : ℝ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin n),
      IsMLRPSetting M ∧ 0 < CURat M lam ∧ (n - ε) * CURat M lam ≤ OPT M ∧ MON M = OPT M

theorem port_theorem3_b_verdict : port_theorem3_b := by
  intro lam n hn ε hε
  exact PortTheorem3.port_theorem3_b_proof lam n hn ε hε

end CurvedContracts
