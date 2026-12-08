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
  sorry

end CurvedContracts
