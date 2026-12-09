/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import CurvedContracts.Prelims.Transfer

/-!
# main.tex Prop 10: extreme curvatures (§3)

Source: main.tex §3, Proposition 10; with the companion `prop_extreme_top_pos` (fix pass 2, not in
main.tex).
Blueprint: `blueprint/curved/PropExtreme.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_extreme_top`: **suspect**: probably false (see the `-- SUSPECT` comment).
* `prop_extreme_top_pos`: true (companion/variant table; auditors' analysis).
* `prop_extreme_bottom`: not flagged (main.tex's claim).
* `prop_extreme_ranking`: not flagged (main.tex's claim).
* `prop_extreme_positive`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropExtreme

/-! ### Helpers for the refutation of `prop_extreme_top`

Ported from auditor B (`blueprint/curved/audit/lean/B_Refute1.lean`). -/

/-- One action, one outcome, reward `0`, cost `0`. -/
noncomputable def unitModel : Model Unit Unit where
  law _ := StdSimplex.single ()
  cost _ := 0
  cost_nonneg _ := le_rfl
  reward _ := 0

theorem unitModel_setting : IsSetting unitModel := by
  refine ⟨fun _ => le_rfl, ⟨fun _ _ _ => Subsingleton.elim _ _, fun a a' h => ?_⟩,
    ⟨(), fun _ => le_rfl, fun _ _ => Subsingleton.elim _ _⟩, ⟨(), rfl⟩⟩
  exact absurd h (by rw [Subsingleton.elim a a']; exact lt_irrefl _)

theorem curvedTransform_zero_right (lam : ℝ) : curvedTransform lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [curvedTransform, h]

theorem unit_payment (t : Unit → ℝ) : unitModel.payment t () = t () :=
  payment_eq_of_law_eq_single rfl t

theorem unit_expTransfer (lam : ℝ) : expTransfer unitModel lam () = 0 := by
  rw [expTransfer, unit_payment]; exact curvedTransform_zero_right lam

theorem unit_topReward : topReward unitModel () = 0 := by
  unfold topReward
  have hne : ({j | 0 < (unitModel.law ()).weights j} : Set Unit).Nonempty :=
    ⟨(), by simp [unitModel]⟩
  have : (unitModel.reward '' {j | 0 < (unitModel.law ()).weights j}) = {0} :=
    hne.image_const 0
  rw [this, csSup_singleton]

theorem unit_topProb : topProb unitModel () = 1 := by
  unfold topProb
  rw [unit_topReward]
  simp [unitModel]

/-! ### Helpers for the proofs -/

section Helpers

variable {A O : Type*} [Fintype O] (M : Model A O)

/-- `e^{−λc} → 0` as `λ → +∞`, for `c > 0`. -/
theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun l : ℝ => Real.exp (-(l * c))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)

/-- `e^{λc} → 0` as `λ → −∞`, for `c > 0`. -/
theorem tendsto_exp_mul_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun l : ℝ => Real.exp (l * c)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hc)

/-- For `λ ≠ 0`, `λ Φ_a(λ) = M_a(λ) − 1`. -/
theorem mul_expTransfer {lam : ℝ} (hl : lam ≠ 0) (a : A) :
    lam * expTransfer M lam a = mgf M lam a - 1 := by
  rw [expTransfer_eq_mgf M hl, mul_div_cancel₀ _ hl]

/-- For `λ > 0`, `M_b(λ) < M_a(λ)` gives `Φ_b(λ) < Φ_a(λ)`. -/
theorem expTransfer_lt_of_mgf_lt_of_pos {lam : ℝ} (hl : 0 < lam) {a b : A}
    (h : mgf M lam b < mgf M lam a) : expTransfer M lam b < expTransfer M lam a := by
  rw [expTransfer_eq_mgf M hl.ne', expTransfer_eq_mgf M hl.ne']
  exact div_lt_div_of_pos_right (by linarith) hl

/-- For `λ < 0`, `M_a(λ) < M_b(λ)` gives `Φ_b(λ) < Φ_a(λ)`. -/
theorem expTransfer_lt_of_mgf_lt_of_neg {lam : ℝ} (hl : lam < 0) {a b : A}
    (h : mgf M lam a < mgf M lam b) : expTransfer M lam b < expTransfer M lam a := by
  rw [expTransfer_eq_mgf M hl.ne, expTransfer_eq_mgf M hl.ne]
  exact div_lt_div_of_neg_of_lt hl (by linarith)

/-- If every reward is positive, `M_a(λ) → 0` as `λ → −∞`. -/
theorem tendsto_mgf_atBot_of_pos (hr : ∀ j, 0 < M.reward j) (a : A) :
    Tendsto (fun l => mgf M l a) atBot (𝓝 0) := by
  obtain ⟨j, _, hj⟩ := exists_bottomReward M a
  have hx : 0 < bottomReward M a := hj ▸ hr j
  have h := (tendsto_mgf_mul_exp_bottomReward M a).mul (tendsto_exp_mul_atBot hx)
  rw [mul_zero] at h
  refine h.congr fun l => ?_
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end Helpers

end PropExtreme

-- SUSPECT: false for an action whose reward is `0` surely (`x̄_a = 0`, `p̄_a = 1`; possible under
-- `IsSetting`, e.g. a zero-cost action with no reward): then `Φ_a ≡ 0`, while
-- `p̄_a e^{λ x̄_a}/λ = 1/λ`, and `0 ∼ 1/λ` fails. True whenever `x̄_a > 0`.
/-- **main.tex Prop 10 (extreme curvatures), `λ → +∞`.** `Φ_a(λ) ∼ p̄_a e^{λ x̄_a}/λ`, where `x̄_a`
is the largest reward in the support of `F_a` and `p̄_a` its probability. -/
def prop_extreme_top : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    IsEquivalent atTop (fun l => expTransfer M l a)
      (fun l => topProb M a * Real.exp (l * topReward M a) / l)

theorem prop_extreme_top_verdict : ¬ prop_extreme_top := by
  -- Witness (auditor B): one action whose reward is `0` surely (`IsSetting` holds). Then
  -- `Φ ≡ 0`, `x̄ = 0`, `p̄ = 1`, and `0 ∼ 1/λ` fails.
  intro h
  have h1 := h PropExtreme.unitModel PropExtreme.unitModel_setting ()
  simp only [PropExtreme.unit_expTransfer, PropExtreme.unit_topProb, PropExtreme.unit_topReward,
    mul_zero, Real.exp_zero, one_mul] at h1
  have h2 := isEquivalent_zero_iff_eventually_zero.1 h1.symm
  obtain ⟨l, hl⟩ := (h2.and (eventually_gt_atTop (0 : ℝ))).exists
  exact one_div_ne_zero hl.2.ne' hl.1

/-- **Companion (repaired variant) of `prop_extreme_top`; not in main.tex.** As
`prop_extreme_top`, for the actions whose top reward is positive (`0 < x̄_a`). It excludes the
counterexample of auditors B, D and E (round 1, F3): an action whose reward is `0` surely, where
`Φ_a ≡ 0` while `p̄_a e^{λ x̄_a}/λ = 1/λ`. -/
def prop_extreme_top_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    0 < topReward M a →
      IsEquivalent atTop (fun l => expTransfer M l a)
        (fun l => topProb M a * Real.exp (l * topReward M a) / l)

theorem prop_extreme_top_pos_verdict : prop_extreme_top_pos := by
  intro A O _ _ M _ a hX
  have hp := topProb_pos M a
  refine isEquivalent_of_tendsto_one ?_
  have h1 := (tendsto_mgf_mul_exp_topReward M a).sub (PropExtreme.tendsto_exp_neg_mul_atTop hX)
  have h2 := h1.div_const (topProb M a)
  rw [sub_zero, div_self hp.ne'] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  have hl0 := hl.ne'
  have hp0 := hp.ne'
  rw [Pi.div_apply, expTransfer_eq_mgf M hl0, Real.exp_neg]
  have he := (Real.exp_pos (l * topReward M a)).ne'
  field_simp

/-- **main.tex Prop 10, `λ → −∞`.** `Φ_a(λ) = (1 − p̲_a e^{−|λ| x̲_a}(1 + o(1)))/|λ|`, where `x̲_a`
is the smallest reward in the support of `F_a` and `p̲_a` its probability. Equivalently (since
`p̲_a e^{−|λ| x̲_a} > 0`), `1 − |λ| Φ_a(λ) ∼ p̲_a e^{−|λ| x̲_a}`. -/
def prop_extreme_bottom : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    IsEquivalent atBot (fun l => 1 - |l| * expTransfer M l a)
      (fun l => bottomProb M a * Real.exp (-(|l| * bottomReward M a)))

theorem prop_extreme_bottom_verdict : prop_extreme_bottom := by
  intro A O _ _ M _ a
  have hp := bottomProb_pos M a
  refine isEquivalent_of_tendsto_one ?_
  have h2 := (tendsto_mgf_mul_exp_bottomReward M a).div_const (bottomProb M a)
  rw [div_self hp.ne'] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with l hl
  have hl0 := hl.ne
  have hp0 := hp.ne'
  rw [Pi.div_apply, abs_of_neg hl, expTransfer_eq_mgf M hl0]
  have he := (Real.exp_pos (l * bottomReward M a)).ne'
  have h3 : 1 - -l * ((mgf M l a - 1) / l) = mgf M l a := by
    field_simp
    ring
  rw [h3, neg_mul, neg_neg, Real.exp_neg]
  field_simp

/-- **main.tex Prop 10, rankings.** For large `λ` actions are ranked lexicographically by
`(x̄_a, p̄_a)`, and for very negative `λ` by `(x̲_a, −p̲_a)`: if `a` is lexicographically larger
than `b`, then eventually `Φ_b(λ) < Φ_a(λ)`. -/
def prop_extreme_ranking : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a b : A,
    ((topReward M b < topReward M a ∨
        (topReward M b = topReward M a ∧ topProb M b < topProb M a)) →
      ∀ᶠ l in atTop, expTransfer M l b < expTransfer M l a) ∧
    ((bottomReward M b < bottomReward M a ∨
        (bottomReward M b = bottomReward M a ∧ bottomProb M a < bottomProb M b)) →
      ∀ᶠ l in atBot, expTransfer M l b < expTransfer M l a)

theorem prop_extreme_ranking_verdict : prop_extreme_ranking := by
  intro A O _ _ M _ a b
  constructor
  · intro h
    -- `M_b(λ) e^{−λ x̄_a}` tends to a limit below `p̄_a`.
    have hlim : ∃ q < topProb M a, Tendsto (fun l => mgf M l b * Real.exp (-(l * topReward M a)))
        atTop (𝓝 q) := by
      rcases h with h | ⟨h, hp⟩
      · refine ⟨0, topProb_pos M a, ?_⟩
        have h1 := (tendsto_mgf_mul_exp_topReward M b).mul
          (PropExtreme.tendsto_exp_neg_mul_atTop (sub_pos.2 h))
        rw [mul_zero] at h1
        refine h1.congr fun l => ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · refine ⟨topProb M b, hp, ?_⟩
        rw [← h]
        exact tendsto_mgf_mul_exp_topReward M b
    obtain ⟨q, hq, hlim⟩ := hlim
    filter_upwards [hlim.eventually_lt (tendsto_mgf_mul_exp_topReward M a) hq,
      eventually_gt_atTop (0 : ℝ)] with l h1 h2
    exact PropExtreme.expTransfer_lt_of_mgf_lt_of_pos M h2
      (lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le)
  · intro h
    -- `M_a(λ) e^{−λ x̲_b}` tends to a limit below `p̲_b`.
    have hlim : ∃ q < bottomProb M b,
        Tendsto (fun l => mgf M l a * Real.exp (-(l * bottomReward M b))) atBot (𝓝 q) := by
      rcases h with h | ⟨h, hp⟩
      · refine ⟨0, bottomProb_pos M b, ?_⟩
        have h1 := (tendsto_mgf_mul_exp_bottomReward M a).mul
          (PropExtreme.tendsto_exp_mul_atBot (sub_pos.2 h))
        rw [mul_zero] at h1
        refine h1.congr fun l => ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · refine ⟨bottomProb M a, hp, ?_⟩
        rw [h]
        exact tendsto_mgf_mul_exp_bottomReward M a
    obtain ⟨q, hq, hlim⟩ := hlim
    filter_upwards [hlim.eventually_lt (tendsto_mgf_mul_exp_bottomReward M b) hq,
      eventually_lt_atBot (0 : ℝ)] with l h1 h2
    exact PropExtreme.expTransfer_lt_of_mgf_lt_of_neg M h2
      (lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le)

/-- **main.tex Prop 10, last sentence.** If all rewards are positive, then `|λ| Φ_a(λ) → 1` as
`λ → −∞` for every `a`, and "the `α` needed for any incentive constraint, and with it the
payment, blows up": for actions `k`, `i` with `c_k < c_i` and every bound `C`, eventually (as
`λ → −∞`) every `α ≥ 0` satisfying the constraint "`i` against `k`" has `α ≥ C` and pays
`α Φ_i(λ) ≥ C`. -/
def prop_extreme_positive : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → (∀ j, 0 < M.reward j) →
    (∀ a : A, Tendsto (fun l => |l| * expTransfer M l a) atBot (𝓝 1)) ∧
    ∀ i k : A, M.cost k < M.cost i → ∀ C : ℝ, ∀ᶠ l in atBot, ∀ α : ℝ, 0 ≤ α →
      α * expTransfer M l k - M.cost k ≤ α * expTransfer M l i - M.cost i →
        C ≤ α ∧ C ≤ α * expTransfer M l i

theorem prop_extreme_positive_verdict : prop_extreme_positive := by
  intro A O _ _ M _ hr
  -- for `λ < 0`, `|λ| Φ_a(λ) = 1 − M_a(λ)`
  have habs : ∀ (a : A) (l : ℝ), l < 0 → |l| * expTransfer M l a = 1 - mgf M l a := by
    intro a l hl
    rw [abs_of_neg hl, neg_mul, PropExtreme.mul_expTransfer M hl.ne]
    ring
  refine ⟨fun a => ?_, fun i k hc C => ?_⟩
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (PropExtreme.tendsto_mgf_atBot_of_pos M hr a)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with l hl
    exact (habs a l hl).symm
  · set δ := M.cost i - M.cost k with hδ
    have hδ0 : 0 < δ := sub_pos.2 hc
    set K := |C| + 1 with hK
    have hK0 : 0 < K := by positivity
    have hCK : C ≤ K := by linarith [le_abs_self C]
    set η := δ / (2 * K) with hη
    have hη0 : 0 < η := by positivity
    have hev_i := (PropExtreme.tendsto_mgf_atBot_of_pos M hr i).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hev_k := (PropExtreme.tendsto_mgf_atBot_of_pos M hr k).eventually (ge_mem_nhds hη0)
    filter_upwards [hev_i, hev_k, eventually_le_atBot (-1 : ℝ)] with l hi hk hl α hα hcon
    have hl0 : l < 0 := by linarith
    set L := -l with hL
    have hL1 : 1 ≤ L := by linarith
    have hLi : L * expTransfer M l i = 1 - mgf M l i := by
      rw [hL, ← abs_of_neg hl0]; exact habs i l hl0
    have hLk : L * expTransfer M l k = 1 - mgf M l k := by
      rw [hL, ← abs_of_neg hl0]; exact habs k l hl0
    have hMi := mgf_pos M l i
    -- the constraint, multiplied by `L > 0`: `α (M_k − M_i) ≥ L δ`
    have h1 : L * δ ≤ α * (mgf M l k - mgf M l i) := by
      have : L * (α * expTransfer M l k - M.cost k) ≤ L * (α * expTransfer M l i - M.cost i) :=
        mul_le_mul_of_nonneg_left hcon (by linarith)
      have e1 : L * (α * expTransfer M l k - M.cost k) = α * (1 - mgf M l k) - L * M.cost k := by
        rw [← hLk]; ring
      have e2 : L * (α * expTransfer M l i - M.cost i) = α * (1 - mgf M l i) - L * M.cost i := by
        rw [← hLi]; ring
      rw [e1, e2] at this
      rw [hδ]
      linarith
    -- so `α η ≥ L δ`, i.e. `α ≥ 2 K L`
    have h2 : L * δ ≤ α * η := by
      have : α * (mgf M l k - mgf M l i) ≤ α * η :=
        mul_le_mul_of_nonneg_left (by linarith) hα
      linarith
    have h3 : 2 * K * L ≤ α := by
      have e : α * η = α / (2 * K) * δ := by rw [hη]; ring
      rw [e] at h2
      have h4 : L ≤ α / (2 * K) := le_of_mul_le_mul_right (by linarith) hδ0
      rwa [le_div_iff₀ (by positivity), mul_comm] at h4
    refine ⟨by nlinarith, ?_⟩
    -- `α Φ_i ≥ K`: `L (α Φ_i) = α (1 − M_i) ≥ α / 2 ≥ K L`
    have h5 : K * L ≤ L * (α * expTransfer M l i) := by
      have : L * (α * expTransfer M l i) = α * (1 - mgf M l i) := by rw [← hLi]; ring
      rw [this]
      nlinarith
    have h6 : K ≤ α * expTransfer M l i :=
      le_of_mul_le_mul_left (by linarith [h5]) (by linarith : (0 : ℝ) < L)
    linarith

end CurvedContracts
