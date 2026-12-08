/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import LinearContractTheory.Prelims
public import CurvedContracts.Prelims.Reduction

/-!
# main.tex Prop 13: what carries over at a fixed curvature (§4)

Source: main.tex §4, Proposition 13 (a)–(f); (d) is merged with the port of DRT Prop 2 (PORTING #36,
group G3); with the companion `prop_carry_e_pos` (fix pass 2, not in main.tex).
Blueprint: `blueprint/curved/PropCarry.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_carry_a`: not flagged (main.tex's claim).
* `prop_carry_b`: not flagged (main.tex's claim).
* `prop_carry_c`: not flagged (main.tex's claim).
* `prop_carry_d`: not flagged (main.tex's claim).
* `prop_carry_e`: **suspect**, the first conjunct only, under the strict reading: probably false
  (see the `-- SUSPECT` comment).
* `prop_carry_e_pos`: true (companion/variant table; auditors' analysis).
* `prop_carry_f`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropCarry

/-! ### Helpers for the refutation of `prop_carry_e` (strict reading)

Ported from auditor B (`blueprint/curved/audit/lean/B_Refute2.lean`). -/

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

theorem unit_expReward : expReward unitModel () = 0 := unit_payment _

/-- The only action is a best response to every contract. -/
theorem unit_br (w : Unit → ℝ) : unitModel.BestResponse w () := fun j => by
  rw [Subsingleton.elim j ()]

/-! ### Helpers for the proved claims -/

/-- The line of slope `Φ'` is below the line of slope `Φ < Φ'` at `α` iff `α` is at most their
crossing point. -/
theorem sub_le_sub_iff_le_div {α Φ Φ' c c' : ℝ} (h : Φ < Φ') :
    α * Φ' - c' ≤ α * Φ - c ↔ α ≤ (c' - c) / (Φ' - Φ) := by
  rw [le_div_iff₀ (sub_pos.2 h)]
  constructor <;> intro h' <;> nlinarith

/-- The line of slope `Φ < Φ'` is below the line of slope `Φ'` at `α` iff `α` is at least their
crossing point. -/
theorem sub_le_sub_iff_div_le {α Φ Φ' c c' : ℝ} (h : Φ < Φ') :
    α * Φ - c ≤ α * Φ' - c' ↔ (c' - c) / (Φ' - Φ) ≤ α := by
  rw [div_le_iff₀ (sub_pos.2 h)]
  constructor <;> intro h' <;> nlinarith

/-- An affine function of `α` is convex. -/
theorem convexOn_affine (s : Set ℝ) (hs : Convex ℝ s) (k d : ℝ) :
    ConvexOn ℝ s (fun α => α * k - d) := by
  refine ⟨hs, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination d * hab

end PropCarry

/-- **main.tex Prop 13(a) (envelope geometry).** For fixed `λ`, the agent's indirect utility
`V_λ(α) = max_a (α Φ_a(λ) − c_a)` is convex, piecewise linear and non-decreasing in `α ≥ 0` (it is
by definition the upper envelope of the lines of slope `Φ_a(λ)` and intercept `−c_a`). Action `a`
is `λ`-implementable iff its line touches the envelope at some `α ≥ 0`, iff `(Φ_a(λ), c_a)` lies on
the increasing part of the lower convex hull of the points `{(Φ_k(λ), c_k)}`.

"Piecewise linear" is the standard notion with finitely many pieces: there is a finite set `B` of
breakpoints such that `V_λ` is affine (`α ↦ s α + d`) on every interval `[u, v] ⊆ [0, ∞)` whose
interior `(u, v)` contains no breakpoint, i.e. on the closure of each gap between consecutive
breakpoints (and on the unbounded last piece, through all its bounded subintervals). It is not
encoded as "a maximum of finitely many affine functions", which is `V_λ`'s definition and would
make the conjunct trivial. -/
def prop_carry_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    ConvexOn ℝ (Set.Ici 0) (fun α => agentValue M α lam) ∧
    (∃ B : Finset ℝ, ∀ u v : ℝ, 0 ≤ u → u < v → (∀ b ∈ B, b ∉ Set.Ioo u v) →
      ∃ s d : ℝ, ∀ α ∈ Set.Icc u v, agentValue M α lam = s * α + d) ∧
    MonotoneOn (fun α => agentValue M α lam) (Set.Ici 0) ∧
    ∀ a : A,
      (lam ∈ curvatureSet M a ↔
        ∃ α : ℝ, 0 ≤ α ∧ α * expTransfer M lam a - M.cost a = agentValue M α lam) ∧
      (lam ∈ curvatureSet M a ↔
        OnLowerHullIncreasing (fun k => (expTransfer M lam k, M.cost k)) a)

theorem prop_carry_a_verdict : prop_carry_a := by
  intro A O _ _ M hM lam
  obtain ⟨z, -⟩ := hM.hasZeroCostAction
  have : Nonempty A := ⟨z⟩
  have hΦ : ∀ b, 0 ≤ expTransfer M lam b := expTransfer_nonneg M hM.1 lam
  refine ⟨?_, ?_, ?_, fun a => ⟨?_, ?_⟩⟩
  · exact convexOn_ciSup (f := fun b α => α * expTransfer M lam b - M.cost b) (convex_Ici 0)
      fun b => PropCarry.convexOn_affine _ (convex_Ici 0) _ _
  · classical
    refine ⟨Finset.univ.image (fun p : A × A => indiffShareCurved M lam p.1 p.2), ?_⟩
    intro u v hu huv hB
    obtain ⟨a, ha⟩ := exists_bestResponse_curvedWage M lam ((u + v) / 2)
    rw [bestResponse_curvedWage_iff] at ha
    refine ⟨expTransfer M lam a, -M.cost a, fun α hα => ?_⟩
    have key : ∀ b, α * expTransfer M lam b - M.cost b ≤ α * expTransfer M lam a - M.cost a := by
      intro b
      by_contra hlt
      replace hlt := not_le.1 hlt
      have hm := ha b
      apply hB (indiffShareCurved M lam b a)
        (Finset.mem_image.2 ⟨(b, a), Finset.mem_univ _, rfl⟩)
      simp only [indiffShareCurved, Set.mem_Ioo]
      rcases lt_trichotomy (expTransfer M lam a - expTransfer M lam b) 0 with hD | hD | hD
      · constructor
        · rw [lt_div_iff_of_neg hD]
          nlinarith [hα.1, hα.2]
        · rw [div_lt_iff_of_neg hD]
          nlinarith [hα.1, hα.2]
      · exfalso
        have he : expTransfer M lam a = expTransfer M lam b := by linarith
        rw [he] at hlt hm
        linarith
      · constructor
        · rw [lt_div_iff₀ hD]
          nlinarith [hα.1, hα.2]
        · rw [div_lt_iff₀ hD]
          nlinarith [hα.1, hα.2]
    rw [← (bestResponse_curvedWage_iff_eq_agentValue M lam).1
      ((bestResponse_curvedWage_iff M lam).2 key)]
    ring
  · intro α _ α' _ hαα'
    exact ciSup_le fun b => (by nlinarith [hΦ b] :
      α * expTransfer M lam b - M.cost b ≤ α' * expTransfer M lam b - M.cost b).trans
        (le_agentValue M lam α' b)
  · exact exists_congr fun α => and_congr_right fun _ =>
      bestResponse_curvedWage_iff_eq_agentValue M lam
  · classical
    refine ⟨onLowerHullIncreasing_of_mem_curvatureSet M, fun hhull => ?_⟩
    by_contra hnot
    obtain ⟨μ, h1, h2⟩ := (notMem_curvatureSet_iff M lam a).1 hnot
    have hmem := (convex_convexHull ℝ
      (Set.range fun k => (expTransfer M lam k, M.cost k))).sum_mem
      (t := Finset.univ) (w := fun j => μ.weights j)
      (z := fun j => (expTransfer M lam j.val, M.cost j.val))
      (fun j _ => μ.nonneg j) (by simp)
      (fun j _ => subset_convexHull ℝ _ ⟨j.val, rfl⟩)
    have := hhull _ hmem
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
    exact absurd (this h1) (not_le.2 h2)

/-- **main.tex Prop 13(b) (breakpoints).** If the `λ`-implementable actions are
`i_1, …, i_N` (here `e 0, …, e (N − 1)`) in order of increasing slope `Φ(λ)`, action `i_q` is
chosen exactly for `α ∈ [α_q, α_{q+1}]`, where
`α_q = (c_{i_q} − c_{i_{q−1}})/(Φ_{i_q}(λ) − Φ_{i_{q−1}}(λ))`, `α_1 = 0` and `α_{N+1} = ∞`.

"Chosen" is read as "is a best response", as in (a): the intervals are closed, which holds only
without tie-breaking (with ties broken for the principal, a breakpoint belongs to one action; that
version is the port of DRT Cor 1). -/
def prop_carry_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam : ℝ) (N : ℕ) (e : ℕ → A),
      StrictMonoOn (fun q => expTransfer M lam (e q)) (Set.Iio N) →
      e '' Set.Iio N = {a | lam ∈ curvatureSet M a} →
      ∀ q < N, ∀ α : ℝ, 0 ≤ α →
        (M.BestResponse (curvedWage M α lam) (e q) ↔
          (if q = 0 then 0 else indiffShareCurved M lam (e (q - 1)) (e q)) ≤ α ∧
            (q + 1 < N → α ≤ indiffShareCurved M lam (e q) (e (q + 1))))

theorem prop_carry_b_verdict : prop_carry_b := by
  intro A O _ _ M _ lam N e hmono himg q hq α hα
  have hlt : ∀ r, r + 1 < N → expTransfer M lam (e r) < expTransfer M lam (e (r + 1)) :=
    fun r hr => hmono (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hr) (Nat.lt_succ_self r)
  have hmem : ∀ r, r < N → lam ∈ curvatureSet M (e r) := fun r hr => by
    have : e r ∈ e '' Set.Iio N := ⟨r, hr, rfl⟩
    rw [himg] at this
    exact this
  -- a best response at `β` lies between the two adjacent crossing points
  have hbound : ∀ r, r < N → ∀ β, M.BestResponse (curvedWage M β lam) (e r) →
      (∀ r', r = r' + 1 → indiffShareCurved M lam (e r') (e r) ≤ β) ∧
        (r + 1 < N → β ≤ indiffShareCurved M lam (e r) (e (r + 1))) := by
    intro r hr β hbr
    rw [bestResponse_curvedWage_iff] at hbr
    refine ⟨fun r' hr' => ?_, fun h1 => (PropCarry.sub_le_sub_iff_le_div (hlt r h1)).1 (hbr _)⟩
    subst hr'
    exact (PropCarry.sub_le_sub_iff_div_le (hlt r' hr)).1 (hbr _)
  -- the crossing points are ordered
  have hs : ∀ i, i + 2 < N → indiffShareCurved M lam (e i) (e (i + 1)) ≤
      indiffShareCurved M lam (e (i + 1)) (e (i + 1 + 1)) := by
    intro i hi
    obtain ⟨β, -, hbr⟩ := hmem (i + 1) (by omega)
    have h := hbound (i + 1) (by omega) β hbr
    exact (h.1 i rfl).trans (h.2 (by omega))
  have hchain : ∀ i j, i ≤ j → j + 1 < N →
      indiffShareCurved M lam (e i) (e (i + 1)) ≤ indiffShareCurved M lam (e j) (e (j + 1)) := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hs j (by omega))
  constructor
  · intro hbr
    have h := hbound q hq α hbr
    refine ⟨?_, h.2⟩
    split_ifs with h0
    · exact hα
    · exact h.1 (q - 1) (by omega)
  · rintro ⟨hlo, hhi⟩
    rw [bestResponse_curvedWage_iff]
    have hup : ∀ r, q ≤ r → r < N → α * expTransfer M lam (e r) - M.cost (e r) ≤
        α * expTransfer M lam (e q) - M.cost (e q) := by
      intro r hqr hr
      induction r, hqr using Nat.le_induction with
      | base => exact le_rfl
      | succ r hqr ih =>
        refine le_trans ?_ (ih (by omega))
        exact (PropCarry.sub_le_sub_iff_le_div (hlt r hr)).2
          ((hhi (by omega)).trans (hchain q r hqr hr))
    have hdown : ∀ d r, r + d = q → α * expTransfer M lam (e r) - M.cost (e r) ≤
        α * expTransfer M lam (e q) - M.cost (e q) := by
      intro d
      induction d with
      | zero => intro r hr; subst hr; exact le_rfl
      | succ d ih =>
        intro r hr
        refine le_trans ?_ (ih (r + 1) (by omega))
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have hlo' : indiffShareCurved M lam (e q') (e (q' + 1)) ≤ α := by
          simpa using hlo
        exact (PropCarry.sub_le_sub_iff_div_le (hlt r (by omega))).2
          ((hchain r q' (by omega) (by omega)).trans hlo')
    have : Nonempty A := ⟨e q⟩
    obtain ⟨b, hb⟩ := exists_bestResponse_curvedWage M lam α
    have hbmem : b ∈ e '' Set.Iio N := by rw [himg]; exact ⟨α, hα, hb⟩
    obtain ⟨r, hr, rfl⟩ := hbmem
    intro b'
    refine ((bestResponse_curvedWage_iff M lam).1 hb b').trans ?_
    rcases le_total q r with hqr | hrq
    · exact hup r hqr hr
    · exact hdown (q - r) r (by omega)

/-- **main.tex Prop 13(c) (monotonicity in `α`).** As `α` increases, the chosen action has
non-decreasing `Φ_a(λ)`, cost `c_a`, expected transfer `α Φ_a(λ)` and agent utility. Stated for
every best response at `α` and at `α' > α` (so for every tie-breaking rule). -/
def prop_carry_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (lam α α' : ℝ) (a a' : A), 0 ≤ α → α < α' →
      M.BestResponse (curvedWage M α lam) a → M.BestResponse (curvedWage M α' lam) a' →
        expTransfer M lam a ≤ expTransfer M lam a' ∧ M.cost a ≤ M.cost a' ∧
          α * expTransfer M lam a ≤ α' * expTransfer M lam a' ∧
          M.agentUtility (curvedWage M α lam) a ≤ M.agentUtility (curvedWage M α' lam) a'

theorem prop_carry_c_verdict : prop_carry_c := by
  intro A O _ _ M hM lam α α' a a' hα hαα' ha ha'
  have h1 := expTransfer_le_of_bestResponse_curvedWage hαα' ha ha'
  have hΦ := expTransfer_nonneg M hM.1 lam
  have ha2 := (bestResponse_curvedWage_iff M lam).1 ha a'
  have ha'2 := (bestResponse_curvedWage_iff M lam).1 ha' a
  have h3 : α * expTransfer M lam a ≤ α' * expTransfer M lam a :=
    mul_le_mul_of_nonneg_right hαα'.le (hΦ a)
  refine ⟨h1, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact h3.trans (mul_le_mul_of_nonneg_left h1 (hα.trans hαα'.le))
  · rw [agentUtility_curvedWage, agentUtility_curvedWage]
    linarith

open Classical in
/-- **main.tex Prop 13(d) (mixture characterisation); merged with the port of DRT Prop 2**
(PORTING #36, group G3; orchestrator decision 9: stated once, citing both). Action `a` is *not*
`λ`-implementable iff some mixture `q` of the other actions has `∑ q_k Φ_k(λ) ≥ Φ_a(λ)` and
`∑ q_k c_k < c_a`. In DRT Prop 2, "the same distribution" becomes "a `Φ_λ`-dominating one".

Stated without hypotheses, like DRT Prop 2 (PORTING: "hypothesis-free"); under `IsSetting` it is
main.tex's (d). -/
def prop_carry_d : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O) (lam : ℝ) (a : A),
    lam ∉ curvatureSet M a ↔
      ∃ μ : StdSimplex ℝ {j : A // j ≠ a},
        expTransfer M lam a ≤ expectedUtility (fun j => expTransfer M lam j.val) μ ∧
          expectedUtility (fun j => M.cost j.val) μ < M.cost a

theorem prop_carry_d_verdict : prop_carry_d := by
  intro A O _ _ M lam a
  exact notMem_curvatureSet_iff M lam a

-- SUSPECT (the first conjunct only, under the strict reading): false for an action with
-- `R_a = 0` (its reward is `0` surely; possible under `IsSetting`, e.g. a zero-cost action with no
-- reward, which is a best response on a nondegenerate interval `[0, α_1]`): then `Φ_a ≡ 0` and
-- `U_P ≡ 0` is constant in `α`, not strictly decreasing (auditor B, round 1, S2). True whenever
-- `R_a > 0`: see `prop_carry_e_pos`.
/-- **main.tex Prop 13(e) (optimal `α`).** For each `λ`-implementable action, the principal's
utility `R_a − α Φ_a(λ)` is decreasing in `α` on the interval where `a` is a best response, so the
optimal `α` is one of the (at most `n`) breakpoints: some least share `α` making some action a best
response attains the best payoff `CURat M λ` of curvature `λ`. (The running time `O(nm + n log n)`
is not stated.) "Decreasing" is read as strictly decreasing (fix pass 2, reading convention). -/
def prop_carry_e : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ a : A, lam ∈ curvatureSet M a →
      StrictAntiOn (fun α => expReward M a - α * expTransfer M lam a)
        {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a}) ∧
    ∃ a : A, lam ∈ curvatureSet M a ∧
      payoff M (curvedWage M (minCurvedShare M lam a) lam) = CURat M lam

theorem prop_carry_e_verdict : ¬ prop_carry_e := by
  -- Witness (auditor B): one action whose reward is `0` surely (`IsSetting` holds), `λ = 0`.
  -- It is a best response for every `α ≥ 0`, and `U_P = R − αΦ ≡ 0` there, so it is not
  -- strictly decreasing on `{0, 1}`.
  intro h
  have h1 := (h PropCarry.unitModel PropCarry.unitModel_setting 0).1 ()
    ⟨0, le_rfl, PropCarry.unit_br _⟩
  have := h1 ⟨le_rfl, PropCarry.unit_br _⟩ ⟨zero_le_one, PropCarry.unit_br _⟩ zero_lt_one
  simp only [PropCarry.unit_expTransfer, PropCarry.unit_expReward, mul_zero, sub_zero] at this
  exact lt_irrefl _ this

/-- **Companion (repaired variant) of `prop_carry_e`; not in main.tex.** As `prop_carry_e` (strict
reading), with the added hypothesis `0 < R_a` in the first conjunct. It excludes the degenerate
counterexample to the strict reading (auditor B, round 1, S2): an action with `R_a = 0`, whose
`U_P ≡ 0` is constant on its best-response interval. -/
def prop_carry_e_pos : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ a : A, 0 < expReward M a → lam ∈ curvatureSet M a →
      StrictAntiOn (fun α => expReward M a - α * expTransfer M lam a)
        {α | 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a}) ∧
    ∃ a : A, lam ∈ curvatureSet M a ∧
      payoff M (curvedWage M (minCurvedShare M lam a) lam) = CURat M lam

theorem prop_carry_e_pos_verdict : prop_carry_e_pos := by
  intro A O _ _ M hM lam
  refine ⟨fun a hR _ => ?_, ?_⟩
  · have hpos : 0 < expTransfer M lam a :=
      lt_of_le_of_ne (expTransfer_nonneg M hM.1 lam a)
        (fun h => hR.ne' ((expTransfer_eq_zero_iff M hM.1 lam a).1 h.symm))
    intro x _ y _ hxy
    simp only
    nlinarith
  · obtain ⟨α, hα, hopt⟩ := exists_payoff_curvedWage_eq_CURat hM.1 hM.hasZeroCostAction lam
    obtain ⟨b, hb⟩ := exists_implements_curvedWage hM hα lam
    have hmem : lam ∈ curvatureSet M b := ⟨α, hα, hb.1.1⟩
    have hleast := isLeast_minCurvedShare M hmem
    refine ⟨b, hmem, le_antisymm (payoff_le_CURat M lam hleast.1.1) ?_⟩
    rw [← hopt, payoff_curvedWage_of_implements hb]
    refine le_trans ?_ (profit_le_payoff_curvedWage M lam hM hleast.1.1 hleast.1.2)
    have := hleast.2 ⟨hα, hb.1.1⟩
    nlinarith [expTransfer_nonneg M hM.1 lam b]

/-- **main.tex Prop 13(f) (always-implementable actions).** A zero-cost action maximizing
`Φ_a(λ)` among zero-cost actions is `λ`-implementable, and so is the cheapest action among those
maximizing `Φ_a(λ)`. -/
def prop_carry_f : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ lam : ℝ,
    (∀ z : A, M.cost z = 0 → (∀ k, M.cost k = 0 → expTransfer M lam k ≤ expTransfer M lam z) →
      lam ∈ curvatureSet M z) ∧
    ∀ a : A, (∀ k, expTransfer M lam k ≤ expTransfer M lam a) →
      (∀ k, expTransfer M lam k = expTransfer M lam a → M.cost a ≤ M.cost k) →
        lam ∈ curvatureSet M a

theorem prop_carry_f_verdict : prop_carry_f := by
  intro A O _ _ M hM lam
  refine ⟨fun z hz _ => (mem_curvatureSet_iff M).2 ⟨0, le_rfl, fun b => ?_⟩, fun a hmax hcheap => ?_⟩
  · simp only [zero_mul, zero_sub, hz, neg_zero, neg_nonpos]
    exact M.cost_nonneg b
  · have hev : ∀ᶠ α in Filter.atTop, ∀ k,
        α * expTransfer M lam k - M.cost k ≤ α * expTransfer M lam a - M.cost a := by
      refine Filter.eventually_all.2 fun k => ?_
      rcases (hmax k).lt_or_eq with hlt | heq
      · filter_upwards [Filter.eventually_ge_atTop
          ((M.cost a - M.cost k) / (expTransfer M lam a - expTransfer M lam k))] with α hα
        exact (PropCarry.sub_le_sub_iff_div_le hlt).2 hα
      · refine Filter.Eventually.of_forall fun α => ?_
        rw [heq]
        linarith [hcheap k heq]
    obtain ⟨α, hα, h0⟩ := (hev.and (Filter.eventually_ge_atTop 0)).exists
    exact (mem_curvatureSet_iff M).2 ⟨α, h0, hα⟩

end CurvedContracts
