/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Phi
public import CurvedContracts.Prelims.Reduction

/-!
# main.tex Remark 3: three readings of the curvature (§2)

Source: main.tex §2, Remark 3 (i)–(iii).
Blueprint: `blueprint/curved/RemReadings.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `rem_readings_rate`: not flagged (main.tex's claim).
* `rem_readings_cara`: not flagged (main.tex's claim).
* `rem_readings_units`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Remark 3(i) (marginal commission).** Curved contracts are exactly the contracts
`t(x) = ∫_0^x w(s) ds` with a **log-linear** rate `log w(s) = log α + λ s`: for a continuous
positive rate `w` and `α > 0`, the contract with rate `w` is the curved contract `(α, λ)` on
`[0, ∞)` iff `log w` is the line with intercept `log α` and slope `λ` there. -/
def rem_readings_rate : Prop :=
  ∀ w : ℝ → ℝ, Continuous w → (∀ s, 0 < w s) → ∀ α lam : ℝ, 0 < α →
    ((∀ x : ℝ, 0 ≤ x → ∫ s in (0 : ℝ)..x, w s = α * curvedTransform lam x) ↔
      ∀ s : ℝ, 0 ≤ s → Real.log (w s) = Real.log α + lam * s)

theorem rem_readings_rate_verdict : rem_readings_rate := by
  intro w hw hpos α lam hα
  constructor
  · intro h
    -- `w = α e^{λ·}` on `(0, ∞)`, by differentiating both sides of `h`
    have hEq : Set.EqOn w (fun s => α * Real.exp (lam * s)) (Set.Ioi 0) := by
      intro s (hs : 0 < s)
      have hF : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, w x) (w s) s :=
        (hw.integral_hasStrictDerivAt 0 s).hasDerivAt
      have hG : HasDerivAt (fun u => α * curvedTransform lam u) (α * Real.exp (lam * s)) s :=
        (hasDerivAt_curvedTransform lam s).const_mul α
      have hev : (fun u => α * curvedTransform lam u) =ᶠ[𝓝 s]
          fun u => ∫ x in (0 : ℝ)..u, w x := by
        filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u)
        exact (h u hu.le).symm
      exact (hF.congr_of_eventuallyEq hev).unique hG
    have hEq' := hEq.closure hw (by fun_prop)
    rw [closure_Ioi] at hEq'
    intro s hs
    rw [hEq' hs, Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp]
  · intro h x hx
    have hcongr : Set.EqOn w (fun s => α * Real.exp (lam * s)) (Set.uIcc 0 x) := by
      intro s hs
      rw [Set.uIcc_of_le hx] at hs
      have := h s hs.1
      rw [← Real.exp_log (hpos s), this, Real.exp_add, Real.exp_log hα]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      curvedTransform_eq_integral]

/-- **main.tex Remark 3(ii) (CARA).** `φ_λ` is the CARA utility with absolute risk aversion `−λ`
(its Arrow–Pratt coefficient `−φ_λ''/φ_λ'` is `−λ`), and a risk-neutral agent facing `(α, λ)`
chooses as an agent maximizing `α E[u(x)] − c_a` with `u = φ_λ`. -/
def rem_readings_cara : Prop :=
  (∀ lam y : ℝ, 0 ≤ y →
    -(deriv (deriv (curvedTransform lam)) y / deriv (curvedTransform lam) y) = -lam) ∧
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (α lam : ℝ) (a : A), 0 ≤ α →
      (M.BestResponse (curvedWage M α lam) a ↔
        ∀ b, α * M.payment (fun j => curvedTransform lam (M.reward j)) b - M.cost b ≤
          α * M.payment (fun j => curvedTransform lam (M.reward j)) a - M.cost a)

theorem rem_readings_cara_verdict : rem_readings_cara := by
  refine ⟨fun lam y _ => by rw [deriv_deriv_div_deriv_curvedTransform], ?_⟩
  intro A O _ _ M _ α lam a _
  exact bestResponse_curvedWage_iff M lam

/-- **main.tex Remark 3(iii) (units).** For `k > 0` and `G_k = (k c, F, k x)`: the contract
`(α, λ/k)` on `G_k` pays `k` times what `(α, λ)` pays on `G` and induces the same behaviour (the
same best responses and the same implemented actions), and optimal curvatures scale as
`λ*(G_k) = λ*(G)/k` (`CURat G_k (λ/k) = k · CURat G λ`, and `λ` is an optimal curvature of `G` iff
`λ/k` is one of `G_k`). -/
def rem_readings_units : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ (k : ℝ) (hk : 0 < k),
      (∀ (α lam : ℝ) (j : O),
        curvedWage (scaledModel M k hk.le) α (lam / k) j = k * curvedWage M α lam j) ∧
      (∀ (α lam : ℝ) (a : A),
        (scaledModel M k hk.le).BestResponse (curvedWage (scaledModel M k hk.le) α (lam / k)) a ↔
          M.BestResponse (curvedWage M α lam) a) ∧
      (∀ (α lam : ℝ) (a : A),
        Implements (scaledModel M k hk.le) (curvedWage (scaledModel M k hk.le) α (lam / k)) a ↔
          Implements M (curvedWage M α lam) a) ∧
      (∀ lam : ℝ, CURat (scaledModel M k hk.le) (lam / k) = k * CURat M lam) ∧
      ∀ lam : ℝ,
        (CURat M lam = CUR M ↔ CURat (scaledModel M k hk.le) (lam / k) = CUR (scaledModel M k hk.le))

theorem rem_readings_units_verdict : rem_readings_units := by
  intro A O _ _ M _ k hk
  have hkl : ∀ lam : ℝ, k * (lam / k) = lam := fun lam => mul_div_cancel₀ lam hk.ne'
  have hw : ∀ α lam : ℝ, curvedWage (scaledModel M k hk.le) α (lam / k) = k • curvedWage M α lam :=
    fun α lam => by rw [curvedWage_scaledModel M hk, hkl]
  have hCURat : ∀ lam : ℝ, CURat (scaledModel M k hk.le) (lam / k) = k * CURat M lam :=
    fun lam => by rw [CURat_scaledModel M hk, hkl]
  refine ⟨fun α lam j => by rw [hw]; rfl, fun α lam a => ?_, fun α lam a => ?_, hCURat,
    fun lam => ?_⟩
  · rw [hw]
    simp only [Model.BestResponse, agentUtility_scaledModel, mul_le_mul_iff_right₀ hk]
  · rw [hw, implements_scaledModel_iff M hk]
  · rw [hCURat, CUR_scaledModel M hk, mul_right_inj' hk.ne']

end CurvedContracts
