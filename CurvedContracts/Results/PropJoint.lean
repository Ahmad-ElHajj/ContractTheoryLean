/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Results.PropOrders

/-!
# main.tex Prop 15: joint structure in `(α, λ)` (§4)

Source: main.tex §4, Proposition 15 (a)–(c).
Blueprint: `blueprint/curved/PropJoint.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_joint_a`: not flagged (main.tex's claim).
* `prop_joint_b`: not flagged (main.tex's claim).
* `prop_joint_c`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PropJoint

/-! ### Helpers -/

variable {A O : Type*} [Fintype O]

/-- A finite supremum of convex functions is convex (any real vector space; `convexOn_ciSup` of
`Prelims.Reduction` is the case `E = ℝ`). -/
theorem convexOn_ciSup' {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Finite ι] [Nonempty ι]
    {s : Set E} {f : ι → E → ℝ} (hs : Convex ℝ s) (hf : ∀ i, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x => ⨆ i, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ciSup_le fun i => ?_⟩
  calc f i (a • x + b • y) ≤ a • f i x + b • f i y := (hf i).2 hx hy ha hb hab
    _ ≤ a • (⨆ i, f i x) + b • (⨆ i, f i y) := by
      simp only [smul_eq_mul]
      gcongr
      · exact le_ciSup (f := fun i => f i x) (Finite.bddAbove_range _) i
      · exact le_ciSup (f := fun i => f i y) (Finite.bddAbove_range _) i

/-- The expected payment of a family of convex functions is convex. -/
theorem convexOn_payment {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : Model A O) (a : A)
    {s : Set E} (hs : Convex ℝ s) {g : O → E → ℝ} (hg : ∀ j, ConvexOn ℝ s (g j)) :
    ConvexOn ℝ s (fun x => M.payment (fun j => g j x) a) := by
  refine ⟨hs, fun x hx y hy a' b ha hb hab => ?_⟩
  simp only [Model.payment, expectedUtility, smul_eq_mul]
  calc ∑ j, (M.law a).weights j * g j (a' • x + b • y)
      ≤ ∑ j, (M.law a).weights j * (a' * g j x + b * g j y) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (by simpa only [smul_eq_mul] using (hg j).2 hx hy ha hb hab)
          ((M.law a).weights_nonneg j)
    _ = a' * ∑ j, (M.law a).weights j * g j x + b * ∑ j, (M.law a).weights j * g j y := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- `k F − d` is convex if `F` is convex and `k ≥ 0`. -/
theorem convexOn_mul_sub {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {F : E → ℝ}
    (hF : ConvexOn ℝ s F) {k : ℝ} (hk : 0 ≤ k) (d : ℝ) :
    ConvexOn ℝ s (fun x => k * F x - d) :=
  ((hF.smul hk).add_const (-d)).congr fun x _ => by simp [smul_eq_mul, sub_eq_add_neg]

/-- An affine function of `α` is convex. -/
theorem convexOn_affine (s : Set ℝ) (hs : Convex ℝ s) (k d : ℝ) :
    ConvexOn ℝ s (fun α => α * k - d) := by
  refine ⟨hs, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination d * hab

/-- `λ ↦ Φ_a(λ)` is differentiable. -/
theorem differentiable_expTransfer_lam (M : Model A O) (a : A) :
    Differentiable ℝ fun l => expTransfer M l a :=
  show Differentiable ℝ fun l => ∑ j, (M.law a).weights j * curvedTransform l (M.reward j) from
    Differentiable.fun_sum fun _ _ => (differentiable_curvedTransform_lam _).const_mul _

/-- `λ ↦ Φ_a(λ)` is continuous. -/
theorem continuous_expTransfer_lam (M : Model A O) (a : A) :
    Continuous fun l => expTransfer M l a :=
  (differentiable_expTransfer_lam M a).continuous

/-- Strict first-order dominance under a positive weight: if `i` dominates `k`, their reward laws
differ and `h > 0` on `(0, ∞)`, then `∫_0^∞ h S_k < ∫_0^∞ h S_i` (nonnegative rewards). The
survival functions differ at some `s₀ ≥ 0` and are constant just to the right of it. -/
theorem setIntegral_mul_survival_lt {M : Model A O} (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (hd : RewardDominates M i k) (hne : RewardLawsDiffer M i k) {h : ℝ → ℝ} (hh : Continuous h)
    (hpos : ∀ s, 0 < s → 0 < h s) :
    ∫ s in Set.Ioi (0 : ℝ), h s * survival M k s <
      ∫ s in Set.Ioi (0 : ℝ), h s * survival M i s := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hlt : survival M k s₀ < survival M i s₀ := lt_of_le_of_ne (hd s₀) (Ne.symm hs₀)
  have hs₀0 : 0 ≤ s₀ := by
    by_contra hneg
    push Not at hneg
    rw [survival_of_neg M hr i hneg, survival_of_neg M hr k hneg] at hs₀
    exact hs₀ rfl
  have hev : ∀ᶠ s in 𝓝[>] s₀, ∀ j, s₀ < M.reward j → s < M.reward j := by
    rw [eventually_all]
    intro j
    by_cases hj : s₀ < M.reward j
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hj)).mono
        fun s hs _ => hs
    · exact Eventually.of_forall fun _ h' => absurd h' hj
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hconst : ∀ b, ∀ s ∈ Set.Ioo s₀ u, survival M b s = survival M b s₀ := by
    intro b s hs
    simp only [survival]
    refine Finset.sum_congr (Finset.filter_congr fun j _ => ⟨fun hsj => hs.1.trans hsj,
      fun hj => hsub hs j hj⟩) fun _ _ => rfl
  have hik := integrableOn_mul_survival M hh k
  have hii := integrableOn_mul_survival M hh i
  rw [← sub_pos, ← MeasureTheory.integral_sub hii hik,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((MeasureTheory.ae_restrict_iff' (measurableSet_Ioi (a := (0 : ℝ)))).2
        (Eventually.of_forall fun s hs =>
          sub_nonneg.2 (mul_le_mul_of_nonneg_left (hd s) (hpos s (Set.mem_Ioi.1 hs)).le)))
      (hii.sub hik)]
  calc (0 : ENNReal) < MeasureTheory.volume (Set.Ioo s₀ u) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hu)
    _ ≤ _ := MeasureTheory.measure_mono fun s hs => by
        have hs0 : 0 < s := hs₀0.trans_lt hs.1
        refine ⟨?_, hs0⟩
        rw [Function.mem_support, hconst i s hs, hconst k s hs, ← mul_sub]
        exact (mul_pos (hpos s hs0) (sub_pos.2 hlt)).ne'

/-- If `i` first-order dominates `k` and their reward laws differ, `λ ↦ Φ_i(λ) − Φ_k(λ)` is
strictly increasing: its derivative `∫_0^∞ s e^{λs} (S_i − S_k) ds` is positive. -/
theorem strictMono_expTransfer_sub {M : Model A O} (hr : ∀ j, 0 ≤ M.reward j) {i k : A}
    (hd : RewardDominates M i k) (hne : RewardLawsDiffer M i k) :
    StrictMono fun l => expTransfer M l i - expTransfer M l k := by
  have hD0 : ∀ x, HasDerivAt (fun l => expTransfer M l i - expTransfer M l k)
      (transferDeriv M 1 x i - transferDeriv M 1 x k) x :=
    fun x => (hasDerivAt_expTransfer M x i).sub (hasDerivAt_expTransfer M x k)
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(hD0 x).deriv, sub_pos, transferDeriv_eq_setIntegral_survival M hr,
    transferDeriv_eq_setIntegral_survival M hr]
  exact setIntegral_mul_survival_lt hr hd hne (h := fun s => s ^ 1 * Real.exp (x * s))
    (by fun_prop) fun s hs => mul_pos (pow_pos hs 1) (Real.exp_pos _)

end PropJoint

/-- **main.tex Prop 15(a) (joint structure).** `V(α, λ) = max_a (α Φ_a(λ) − c_a)` is
non-decreasing and convex in `α ≥ 0`, non-decreasing and convex in `λ` (for each `α ≥ 0`), and
jointly convex in `(log α, λ)`. -/
def prop_joint_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    (∀ lam : ℝ, MonotoneOn (fun α => agentValue M α lam) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun α => agentValue M α lam)) ∧
    (∀ α : ℝ, 0 ≤ α → Monotone (fun lam => agentValue M α lam) ∧
      ConvexOn ℝ Set.univ (fun lam => agentValue M α lam)) ∧
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => agentValue M (Real.exp p.1) p.2)

theorem prop_joint_a_verdict : prop_joint_a := by
  intro A O _ _ M hM
  obtain ⟨z, -⟩ := hM.hasZeroCostAction
  have : Nonempty A := ⟨z⟩
  have hr := hM.1
  refine ⟨fun lam => ⟨?_, ?_⟩, fun α hα => ⟨?_, ?_⟩, ?_⟩
  · intro α _ α' _ hαα'
    refine ciSup_le fun b => le_trans ?_ (le_agentValue M lam α' b)
    nlinarith [expTransfer_nonneg M hr lam b]
  · exact PropJoint.convexOn_ciSup' (f := fun b α => α * expTransfer M lam b - M.cost b)
      (convex_Ici 0) fun b => PropJoint.convexOn_affine _ (convex_Ici 0) _ _
  · intro l₁ l₂ hl
    refine ciSup_le fun b => le_trans ?_ (le_agentValue M l₂ α b)
    have := mul_le_mul_of_nonneg_left
      (payment_mono M (fun j => monotone_curvedTransform_lam (hr j) hl) b) hα
    simp only [expTransfer] at this ⊢
    linarith
  · exact PropJoint.convexOn_ciSup' (f := fun b l => α * expTransfer M l b - M.cost b)
      convex_univ fun b => PropJoint.convexOn_mul_sub
        (PropJoint.convexOn_payment M b convex_univ
          (g := fun j l => curvedTransform l (M.reward j))
          fun j => convexOn_curvedTransform_lam (hr j)) hα _
  · refine PropJoint.convexOn_ciSup'
      (f := fun b (p : ℝ × ℝ) => Real.exp p.1 * expTransfer M p.2 b - M.cost b) convex_univ
      fun b => ?_
    refine ((PropJoint.convexOn_payment M b convex_univ
      (g := fun j (p : ℝ × ℝ) => Real.exp p.1 * curvedTransform p.2 (M.reward j))
      fun j => convexOn_exp_mul_curvedTransform (hr j)).add_const (-M.cost b)).congr
      fun p _ => ?_
    simp only [Pi.add_apply, Model.payment, expectedUtility, expTransfer, Finset.mul_sum,
      sub_eq_add_neg]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **main.tex Prop 15(b) (envelope theorem).** Wherever the best response `i*` is unique,
`∂_λ V = α Φ'_{i*}(λ)` and `∂_α V = Φ_{i*}(λ)`. -/
def prop_joint_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (i : A), 0 ≤ α → M.StrictlyImplements (curvedWage M α lam) i →
      HasDerivAt (fun l => agentValue M α l) (α * deriv (fun l => expTransfer M l i) lam) lam ∧
        HasDerivAt (fun β => agentValue M β lam) (expTransfer M lam i) α

theorem prop_joint_b_verdict : prop_joint_b := by
  intro A O _ _ M _ α lam i _ hstrict
  have : Nonempty A := ⟨i⟩
  have hU : ∀ j, j ≠ i →
      α * expTransfer M lam j - M.cost j < α * expTransfer M lam i - M.cost i := by
    intro j hj
    have := hstrict j hj
    rwa [agentUtility_curvedWage, agentUtility_curvedWage] at this
  have hev1 : ∀ᶠ l in 𝓝 lam, ∀ j,
      α * expTransfer M l j - M.cost j ≤ α * expTransfer M l i - M.cost i := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      exact Filter.Eventually.of_forall fun l => le_rfl
    · have hc : ∀ k, Continuous fun l => α * expTransfer M l k - M.cost k := fun k =>
        (continuous_const.mul (PropJoint.continuous_expTransfer_lam M k)).sub continuous_const
      exact ((hc j).continuousAt.eventually_lt (hc i).continuousAt (hU j hj)).mono
        fun l hl => hl.le
  have hev2 : ∀ᶠ β in 𝓝 α, ∀ j,
      β * expTransfer M lam j - M.cost j ≤ β * expTransfer M lam i - M.cost i := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      exact Filter.Eventually.of_forall fun l => le_rfl
    · have hc : ∀ k, Continuous fun β : ℝ => β * expTransfer M lam k - M.cost k := fun k =>
        (continuous_id.mul continuous_const).sub continuous_const
      exact ((hc j).continuousAt.eventually_lt (hc i).continuousAt (hU j hj)).mono
        fun l hl => hl.le
  constructor
  · have hd := (((PropJoint.differentiable_expTransfer_lam M i) lam).hasDerivAt.const_mul α).sub_const
      (M.cost i)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev1] with l hl
    exact ((bestResponse_curvedWage_iff_eq_agentValue M l).1
      ((bestResponse_curvedWage_iff M l).2 hl)).symm
  · have hd := ((hasDerivAt_id α).mul_const (expTransfer M lam i)).sub_const (M.cost i)
    rw [one_mul] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev2] with β hβ
    exact ((bestResponse_curvedWage_iff_eq_agentValue M lam).1
      ((bestResponse_curvedWage_iff M lam).2 hβ)).symm

/-- **main.tex Prop 15(c).** The agent is indifferent between `i` and `k` along
`α_{ik}(λ) = (c_i − c_k)/(Φ_i(λ) − Φ_k(λ))` (where `Φ_i(λ) ≠ Φ_k(λ)`). If `i` first-order
dominates `k` and `c_i > c_k`, this curve is decreasing and log-concave in `λ`. "Decreasing" is
read as strictly decreasing (fix pass 2, reading convention).

The second part assumes that the reward laws of `i` and `k` differ: otherwise `Φ_i ≡ Φ_k` and the
curve is undefined (Lean's junk `x/0 = 0` would make it trivially true). -/
def prop_joint_c : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ i k : A,
    (∀ lam : ℝ, expTransfer M lam i ≠ expTransfer M lam k →
      indiffShareCurved M lam k i * expTransfer M lam i - M.cost i =
        indiffShareCurved M lam k i * expTransfer M lam k - M.cost k) ∧
    (RewardDominates M i k → RewardLawsDiffer M i k → M.cost k < M.cost i →
      StrictAnti (fun lam => indiffShareCurved M lam k i) ∧
        ConcaveOn ℝ Set.univ (fun lam => Real.log (indiffShareCurved M lam k i)))

theorem prop_joint_c_verdict : prop_joint_c := by
  intro A O _ _ M hM i k
  refine ⟨fun lam hne => ?_, fun hd hne hc => ?_⟩
  · -- `α_{ki} (Φ_i − Φ_k) = c_i − c_k`
    have key : indiffShareCurved M lam k i * (expTransfer M lam i - expTransfer M lam k) =
        M.cost i - M.cost k := div_mul_cancel₀ _ (sub_ne_zero.2 hne)
    linear_combination key
  · -- `D = Φ_i − Φ_k` is positive and strictly increasing; `log D` is convex (`prop_orders_a`)
    have hD : ∀ l, 0 < expTransfer M l i - expTransfer M l k := fun l =>
      sub_pos.2 (expTransfer_lt_of_rewardDominates hd hne l)
    have hmono := PropJoint.strictMono_expTransfer_sub hM.1 hd hne
    have hc' : 0 < M.cost i - M.cost k := sub_pos.2 hc
    refine ⟨fun l₁ l₂ hl => div_lt_div_of_pos_left hc' (hD l₁) (hmono hl), ?_⟩
    have hconv := (prop_orders_a_verdict M hM i k hd).2.2.2
    refine (hconv.neg.add_const (Real.log (M.cost i - M.cost k))).congr fun l _ => ?_
    simp only [Pi.add_apply, Pi.neg_apply, indiffShareCurved]
    rw [Real.log_div hc'.ne' (hD l).ne']
    ring

end CurvedContracts
