/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Transfer
public import CurvedContracts.Prelims.Reduction
import Mathlib.Data.Sym.Card

/-!
# main.tex Thm 16: the structure of `Λ_a` (§5)

Source: main.tex §5, Theorem 16.
Blueprint: `blueprint/curved/ThmFinite.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_finite`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics
open scoped ContDiff

namespace CurvedContracts

namespace ThmFinite

open Set

/-! ### Descartes' rule of signs for Laplace sums, with multiplicity

Zeros are counted with multiplicity through vanishing derivatives (`VanishesTo`, `ZerosLE`); for
analytic functions this agrees with `analyticOrderAt` (`ZerosLE.sum_analyticOrderAt_le`). The rule
is proved by induction on the number of cuts: multiply by `e^{−cλ}`, differentiate (this multiplies
the measure by `s − c`), and apply Rolle's theorem with multiplicity (`zerosLE_of_deriv`). -/



/-- `f` vanishes to order at least `n` at `z`: its first `n` derivatives (including `f`) vanish. -/
def VanishesTo (f : ℝ → ℝ) (z : ℝ) (n : ℕ) : Prop :=
  ∀ i < n, iteratedDeriv i f z = 0

/-- `f` has at most `k` real zeros counted with multiplicity (multiplicity measured by vanishing
derivatives). -/
def ZerosLE (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ (Z : Finset ℝ) (n : ℝ → ℕ), (∀ z ∈ Z, VanishesTo f z (n z)) → ∑ z ∈ Z, n z ≤ k

/-- A zero of order `n + 1` of `f` is a zero of order `n` of `f'`. -/
theorem VanishesTo.deriv {f : ℝ → ℝ} {z : ℝ} {n : ℕ} (h : VanishesTo f z (n + 1)) :
    VanishesTo (deriv f) z n := fun i hi => by
  rw [← iteratedDeriv_succ']
  exact h (i + 1) (by omega)

/-- A zero of positive order is a zero. -/
theorem VanishesTo.eq_zero {f : ℝ → ℝ} {z : ℝ} {n : ℕ} (h : VanishesTo f z n) (hn : 0 < n) :
    f z = 0 := by
  simpa using h 0 hn

/-- Vanishing to order `n` survives multiplication by a smooth function (Leibniz). -/
theorem VanishesTo.mul {u f : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) {z : ℝ}
    {n : ℕ} (h : VanishesTo f z n) : VanishesTo (fun x => u x * f x) z n := by
  intro i hi
  rw [iteratedDeriv_fun_mul (hu.of_le (by exact_mod_cast le_top)).contDiffAt
    (hf.of_le (by exact_mod_cast le_top)).contDiffAt]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [h (i - j) (by omega), mul_zero]

/-- If `u f` has at most `k` zeros (with multiplicity), so does `f`. -/
theorem ZerosLE.of_mul {u f : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (h : ZerosLE (fun x => u x * f x) k) : ZerosLE f k :=
  fun Z n hZ => h Z n fun z hz => (hZ z hz).mul hu hf

/-- A function without zeros has at most `0` zeros. -/
theorem zerosLE_zero_of_ne {f : ℝ → ℝ} (hf : ∀ x, f x ≠ 0) : ZerosLE f 0 := by
  intro Z n hZ
  rw [Nat.le_zero, Finset.sum_eq_zero_iff]
  intro z hz
  by_contra hn
  exact hf z ((hZ z hz).eq_zero (Nat.pos_of_ne_zero hn))

private theorem rolle_aux {f : ℝ → ℝ} (hf : Continuous f) (n : ℝ → ℕ) (Z : Finset ℝ) :
    (∀ z ∈ Z, 0 < n z ∧ VanishesTo f z (n z)) →
    ∃ (Z' : Finset ℝ) (n' : ℝ → ℕ), (∀ z ∈ Z', VanishesTo (deriv f) z (n' z)) ∧
      (∀ z ∈ Z', ∃ w ∈ Z, z ≤ w) ∧ ∑ z ∈ Z, n z ≤ ∑ z ∈ Z', n' z + 1 := by
  classical
  induction Z using Finset.induction_on_max with
  | empty => intro _; exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
  | insert a s hlt ih =>
    intro hZ
    have ha := hZ a (Finset.mem_insert_self a s)
    have ha' : VanishesTo (deriv f) a (n a - 1) := by
      have h2 := ha.2
      rw [show n a = (n a - 1) + 1 by omega] at h2
      exact h2.deriv
    obtain ⟨Z', n', hv, hle, hsum⟩ := ih fun z hz => hZ z (Finset.mem_insert_of_mem hz)
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨{a}, fun _ => n a - 1, ?_, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        subst hz
        exact ha'
      · intro z hz
        rw [Finset.mem_singleton] at hz
        exact ⟨a, by simp, hz.le⟩
      · simp only [insert_empty_eq, Finset.sum_singleton]
        omega
    · have hb : s.max' hne ∈ s := s.max'_mem hne
      have hba : s.max' hne < a := hlt _ hb
      have hbZ := hZ _ (Finset.mem_insert_of_mem hb)
      obtain ⟨ρ, hρ, hρ0⟩ := exists_deriv_eq_zero hba hf.continuousOn
        ((hbZ.2.eq_zero hbZ.1).trans (ha.2.eq_zero ha.1).symm)
      have hZ'lt : ∀ z ∈ Z', z < ρ := fun z hz => by
        obtain ⟨w, hw, hzw⟩ := hle z hz
        exact lt_of_le_of_lt (hzw.trans (s.le_max' w hw)) hρ.1
      have hρZ' : ρ ∉ Z' := fun h => lt_irrefl _ (hZ'lt ρ h)
      have haZ' : a ∉ insert ρ Z' := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hρ.2.ne', fun h => lt_irrefl _ ((hZ'lt a h).trans hρ.2)⟩
      have hρa : ρ ≠ a := hρ.2.ne
      let n'' : ℝ → ℕ := fun z => if z = a then n a - 1 else if z = ρ then 1 else n' z
      have hn''a : n'' a = n a - 1 := by simp [n'']
      have hn''ρ : n'' ρ = 1 := by simp [n'', hρa]
      refine ⟨insert a (insert ρ Z'), n'', ?_, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · rw [hn''a]
          exact ha'
        · rw [hn''ρ]
          intro i hi
          obtain rfl : i = 0 := by omega
          simpa using hρ0
        · have h1 : z ≠ a := ne_of_lt ((hZ'lt z hz).trans hρ.2)
          have h2 : z ≠ ρ := ne_of_lt (hZ'lt z hz)
          have : n'' z = n' z := by simp [n'', h1, h2]
          rw [this]
          exact hv z hz
      · intro z hz
        refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · exact le_rfl
        · exact hρ.2.le
        · exact (hZ'lt z hz).le.trans hρ.2.le
      · rw [Finset.sum_insert haZ', Finset.sum_insert hρZ', Finset.sum_insert has]
        have : ∑ z ∈ Z', n'' z = ∑ z ∈ Z', n' z := Finset.sum_congr rfl fun z hz => by
          simp [n'', ne_of_lt ((hZ'lt z hz).trans hρ.2), ne_of_lt (hZ'lt z hz)]
        rw [this, hn''a, hn''ρ]
        omega

/-- **Rolle's theorem with multiplicity**: if `f'` has at most `k` zeros (with multiplicity),
then `f` has at most `k + 1`. -/
theorem zerosLE_of_deriv {f : ℝ → ℝ} (hf : Continuous f) {k : ℕ} (h : ZerosLE (deriv f) k) :
    ZerosLE f (k + 1) := by
  classical
  intro Z n hZ
  obtain ⟨Z', n', hv, -, hsum⟩ := rolle_aux hf n (Z.filter fun z => 0 < n z)
    (fun z hz => by rw [Finset.mem_filter] at hz; exact ⟨hz.2, hZ z hz.1⟩)
  have h1 : ∑ z ∈ Z.filter (fun z => 0 < n z), n z = ∑ z ∈ Z, n z := by
    rw [Finset.sum_filter_of_ne]
    intro z _ h
    omega
  have := h Z' n' hv
  omega


/-! ### Laplace sums: atoms plus piecewise-continuous densities -/

section Laplace

variable {ι κ : Type*}

/-- `∑_q d_q e^{λ v_q} + ∑_p ∫_{a_p}^{b_p} e^{λ s} h_p(s) ds`: the Laplace transform of a finite
signed measure made of atoms and continuous densities on intervals. -/
noncomputable def laplaceSum (Q : Finset ι) (d v : ι → ℝ) (P : Finset κ) (a b : κ → ℝ)
    (h : κ → ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∑ q ∈ Q, d q * Real.exp (lam * v q) + ∑ p ∈ P, ∫ s in a p..b p, Real.exp (lam * s) * h p s

/-- `|s| ≤ max |a| |b|` on `[[a, b]]`. -/
theorem abs_le_max_of_mem_uIcc {a b s : ℝ} (hs : s ∈ Set.uIcc a b) : |s| ≤ max |a| |b| := by
  rcases Set.mem_uIcc.1 hs with h | h
  · exact abs_le_max_abs_abs h.1 h.2
  · rw [max_comm]
    exact abs_le_max_abs_abs h.1 h.2

/-- `∂_λ ∫_a^b e^{λs} h(s) ds = ∫_a^b e^{λs} s h(s) ds` for continuous `h`. -/
theorem hasDerivAt_integral_exp_mul {h : ℝ → ℝ} (hh : Continuous h) (a b lam : ℝ) :
    HasDerivAt (fun l => ∫ s in a..b, Real.exp (l * s) * h s)
      (∫ s in a..b, Real.exp (lam * s) * (s * h s)) lam := by
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun s => s * h s) (by fun_prop)
  have hF : ∀ l s : ℝ, HasDerivAt (fun l => Real.exp (l * s) * h s)
      (Real.exp (l * s) * (s * h s)) l := by
    intro l s
    have := (((hasDerivAt_id' l).mul_const s).exp).mul_const (h s)
    convert this using 1
    ring
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => Real.exp ((|lam| + 1) * max |a| |b|) * B) (Metric.ball_mem_nhds lam one_pos)
    (Eventually.of_forall fun l => (by fun_prop : Continuous fun s : ℝ =>
      Real.exp (l * s) * h s).aestronglyMeasurable)
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (lam * s) * h s).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ =>
      Real.exp (lam * s) * (s * h s)).aestronglyMeasurable)
    ?_ intervalIntegrable_const (Eventually.of_forall fun s _ l _ => hF l s)).2
  refine Eventually.of_forall fun s hs l hl => ?_
  have hs' : s ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hs
  have hl' : |l| ≤ |lam| + 1 := by
    have := Metric.mem_ball.1 hl
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub l lam]
  rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  have hls : l * s ≤ (|lam| + 1) * max |a| |b| :=
    calc l * s ≤ |l * s| := le_abs_self _
      _ = |l| * |s| := abs_mul _ _
      _ ≤ (|lam| + 1) * max |a| |b| := by
        gcongr
        exact abs_le_max_of_mem_uIcc hs'
  exact mul_le_mul (Real.exp_le_exp.2 hls) (hB s hs') (norm_nonneg _) (Real.exp_pos _).le

variable (Q : Finset ι) (v : ι → ℝ) (P : Finset κ) (a b : κ → ℝ)

/-- The derivative of a Laplace sum is the Laplace sum of `v d` and `s h`. -/
theorem hasDerivAt_laplaceSum (d : ι → ℝ) {h : κ → ℝ → ℝ} (hh : ∀ p ∈ P, Continuous (h p))
    (lam : ℝ) :
    HasDerivAt (laplaceSum Q d v P a b h)
      (laplaceSum Q (fun q => d q * v q) v P a b (fun p s => s * h p s) lam) lam := by
  unfold laplaceSum
  refine HasDerivAt.add (HasDerivAt.fun_sum fun q _ => ?_) (HasDerivAt.fun_sum fun p hp => ?_)
  · have := (((hasDerivAt_id' lam).mul_const (v q)).exp).const_mul (d q)
    convert this using 1
    ring
  · exact hasDerivAt_integral_exp_mul (hh p hp) _ _ _

/-- Laplace sums are `Cⁿ` for every `n`. -/
theorem contDiff_laplaceSum_nat (n : ℕ) : ∀ (d : ι → ℝ) (h : κ → ℝ → ℝ),
    (∀ p ∈ P, Continuous (h p)) → ContDiff ℝ n (laplaceSum Q d v P a b h) := by
  induction n with
  | zero =>
    intro d h hh
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_laplaceSum Q v P a b d hh x).continuousAt)
  | succ n ih =>
    intro d h hh
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_laplaceSum Q v P a b d hh x).differentiableAt, by simp, ?_⟩
    have : deriv (laplaceSum Q d v P a b h) =
        laplaceSum Q (fun q => d q * v q) v P a b (fun p s => s * h p s) :=
      funext fun x => (hasDerivAt_laplaceSum Q v P a b d hh x).deriv
    rw [this]
    exact ih _ _ fun p hp => continuous_id.mul (hh p hp)

/-- Laplace sums are smooth. -/
theorem contDiff_laplaceSum (d : ι → ℝ) {h : κ → ℝ → ℝ} (hh : ∀ p ∈ P, Continuous (h p)) :
    ContDiff ℝ ∞ (laplaceSum Q d v P a b h) :=
  contDiff_infty.2 fun n => contDiff_laplaceSum_nat Q v P a b n d h hh


/-- `F' − c F` for a Laplace sum: the coefficients get multiplied by `(v − c)` and `(s − c)`. -/
theorem laplaceSum_deriv_sub (d : ι → ℝ) {h : κ → ℝ → ℝ} (hh : ∀ p ∈ P, Continuous (h p))
    (c lam : ℝ) :
    laplaceSum Q (fun q => d q * v q) v P a b (fun p s => s * h p s) lam -
        c * laplaceSum Q d v P a b h lam =
      laplaceSum Q (fun q => d q * (v q - c)) v P a b (fun p s => h p s * (s - c)) lam := by
  unfold laplaceSum
  have hA : ∑ q ∈ Q, d q * v q * Real.exp (lam * v q) - c * ∑ q ∈ Q, d q * Real.exp (lam * v q) =
      ∑ q ∈ Q, d q * (v q - c) * Real.exp (lam * v q) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hB : ∑ p ∈ P, (∫ s in a p..b p, Real.exp (lam * s) * (s * h p s)) -
      c * ∑ p ∈ P, (∫ s in a p..b p, Real.exp (lam * s) * h p s) =
      ∑ p ∈ P, ∫ s in a p..b p, Real.exp (lam * s) * (h p s * (s - c)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := hh p hp
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (lam * s) * (s * h p s)).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous fun s : ℝ => c * (Real.exp (lam * s) * h p s)).intervalIntegrable
        _ _)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  linear_combination hA + hB

/-- The derivative of `e^{−cλ} F(λ)` is `e^{−cλ} F̃(λ)`, `F̃` with coefficients `(v − c) d`,
`(s − c) h`. -/
theorem deriv_exp_mul_laplaceSum (d : ι → ℝ) {h : κ → ℝ → ℝ} (hh : ∀ p ∈ P, Continuous (h p))
    (c : ℝ) :
    deriv (fun l => Real.exp (-c * l) * laplaceSum Q d v P a b h l) =
      fun l => Real.exp (-c * l) *
        laplaceSum Q (fun q => d q * (v q - c)) v P a b (fun p s => h p s * (s - c)) l := by
  funext l
  have h1 : HasDerivAt (fun l => Real.exp (-c * l) * laplaceSum Q d v P a b h l) _ l :=
    (((hasDerivAt_id' l).const_mul (-c)).exp).mul (hasDerivAt_laplaceSum Q v P a b d hh l)
  rw [h1.deriv, ← laplaceSum_deriv_sub Q v P a b d hh c l]
  ring

/-- The Laplace transform of a nonnegative, nonzero measure is positive. -/
theorem laplaceSum_pos (d : ι → ℝ) {h : κ → ℝ → ℝ} (hh : ∀ p ∈ P, Continuous (h p))
    (hab : ∀ p ∈ P, a p ≤ b p) (hd : ∀ q ∈ Q, 0 ≤ d q)
    (hhs : ∀ p ∈ P, ∀ s ∈ Set.Ioo (a p) (b p), 0 ≤ h p s)
    (hpos : (∃ q ∈ Q, 0 < d q) ∨ ∃ p ∈ P, a p < b p ∧ ∀ s ∈ Set.Ioo (a p) (b p), 0 < h p s)
    (lam : ℝ) : 0 < laplaceSum Q d v P a b h lam := by
  unfold laplaceSum
  have hA : ∀ q ∈ Q, 0 ≤ d q * Real.exp (lam * v q) := fun q hq =>
    mul_nonneg (hd q hq) (Real.exp_pos _).le
  have hB : ∀ p ∈ P, 0 ≤ ∫ s in a p..b p, Real.exp (lam * s) * h p s := by
    intro p hp
    rcases (hab p hp).lt_or_eq with hlt | heq
    · refine intervalIntegral.integral_nonneg hlt.le fun s hs => ?_
      have hc := hh p hp
      have hcl : Set.Icc (a p) (b p) ⊆ {s | 0 ≤ Real.exp (lam * s) * h p s} := by
        rw [← closure_Ioo hlt.ne]
        refine (isClosed_le continuous_const (by fun_prop)).closure_subset_iff.2 fun s hs => ?_
        exact mul_nonneg (Real.exp_pos _).le (hhs p hp s hs)
      exact hcl hs
    · rw [heq, intervalIntegral.integral_same]
  rcases hpos with ⟨q, hq, hdq⟩ | ⟨p, hp, hlt, hpp⟩
  · exact add_pos_of_pos_of_nonneg
      (Finset.sum_pos' hA ⟨q, hq, mul_pos hdq (Real.exp_pos _)⟩) (Finset.sum_nonneg hB)
  · have hc := hh p hp
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg hA) (Finset.sum_pos' hB ⟨p, hp, ?_⟩)
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (lam * s) * h p s).intervalIntegrable _ _)
      (fun s hs => mul_pos (Real.exp_pos _) (hpp s hs)) hlt

/-- **Descartes' rule of signs for Laplace sums, with multiplicity.** If the measure
`∑ d_q δ_{v_q} + ∑ h_p 1_{[a_p, b_p]} ds` becomes nonnegative (and nonzero) after multiplication by
`∏_{c ∈ C} (s − c)`, its Laplace transform has at most `|C|` real zeros counted with
multiplicity. -/
theorem zerosLE_laplaceSum (C : Multiset ℝ) : ∀ (d : ι → ℝ) (h : κ → ℝ → ℝ),
    (∀ p ∈ P, Continuous (h p)) → (∀ p ∈ P, a p ≤ b p) →
    (∀ q ∈ Q, 0 ≤ d q * (C.map fun c => v q - c).prod) →
    (∀ p ∈ P, ∀ s ∈ Set.Ioo (a p) (b p), 0 ≤ h p s * (C.map fun c => s - c).prod) →
    ((∃ q ∈ Q, 0 < d q * (C.map fun c => v q - c).prod) ∨
      ∃ p ∈ P, a p < b p ∧ ∀ s ∈ Set.Ioo (a p) (b p), 0 < h p s * (C.map fun c => s - c).prod) →
    ZerosLE (laplaceSum Q d v P a b h) (Multiset.card C) := by
  induction C using Multiset.induction_on with
  | empty =>
    intro d h hh hab hd hhs hpos
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at hd hhs hpos
    exact zerosLE_zero_of_ne fun x =>
      (laplaceSum_pos Q v P a b d hh hab hd hhs hpos x).ne'
  | cons c C ih =>
    intro d h hh hab hd hhs hpos
    simp only [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc] at hd hhs hpos
    have hh' : ∀ p ∈ P, Continuous (fun s => h p s * (s - c)) := fun p hp =>
      (hh p hp).mul (continuous_id.sub continuous_const)
    have IH := ih (fun q => d q * (v q - c)) (fun p s => h p s * (s - c)) hh' hab hd hhs hpos
    set F := laplaceSum Q d v P a b h
    set F' := laplaceSum Q (fun q => d q * (v q - c)) v P a b (fun p s => h p s * (s - c))
    have hF : ContDiff ℝ ∞ F := contDiff_laplaceSum Q v P a b d hh
    have hF' : ContDiff ℝ ∞ F' := contDiff_laplaceSum Q v P a b _ hh'
    have hG' : ZerosLE (fun l => Real.exp (-c * l) * F' l) (Multiset.card C) := by
      refine ZerosLE.of_mul (u := fun l => Real.exp (c * l)) (by fun_prop) (by fun_prop) ?_
      convert IH using 1
      funext l
      rw [← mul_assoc, ← Real.exp_add]
      simp
    have hG : ZerosLE (fun l => Real.exp (-c * l) * F l) (Multiset.card C + 1) := by
      refine zerosLE_of_deriv (by fun_prop) ?_
      rw [deriv_exp_mul_laplaceSum Q v P a b d hh c]
      exact hG'
    rw [Multiset.card_cons]
    exact ZerosLE.of_mul (u := fun l => Real.exp (-c * l)) (by fun_prop) hF hG

end Laplace



/-- Monotonicity of the piece endpoints `u 0 < u 1 < ⋯ < u N`. -/
theorem le_of_lt_succ_pieces {u : ℕ → ℝ} {N : ℕ} (hu : ∀ p < N, u p < u (p + 1)) {p q : ℕ}
    (hpq : p ≤ q) (hq : q ≤ N) : u p ≤ u q := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hpq ih => exact (ih (by omega)).trans (hu q (by omega)).le

/-- Strict monotonicity of the piece endpoints `u 0 < u 1 < ⋯ < u N`. -/
theorem lt_of_lt_succ_pieces {u : ℕ → ℝ} {N : ℕ} (hu : ∀ p < N, u p < u (p + 1)) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ N) : u p < u q :=
  (hu p (by omega)).trans_le (le_of_lt_succ_pieces hu (by omega) hq)

/-- `u p < u q ↔ p < q` for `p, q ≤ N`. -/
theorem lt_iff_of_pieces {u : ℕ → ℝ} {N : ℕ} (hu : ∀ p < N, u p < u (p + 1)) {p q : ℕ}
    (hp : p ≤ N) (hq : q ≤ N) : u p < u q ↔ p < q :=
  ⟨fun h => by
    by_contra h'
    exact (le_of_lt_succ_pieces hu (not_lt.1 h') hp).not_gt h,
   fun h => lt_of_lt_succ_pieces hu h hq⟩

section Step

variable {O : Type*} [Fintype O] (x δ : O → ℝ)

/-- The signed step function `s ↦ ∑_{j : s < x_j} δ_j` (a difference of survival functions). -/
noncomputable def stepFn (s : ℝ) : ℝ := ∑ j with s < x j, δ j

/-- `λ ↦ ∑_j δ_j φ_λ(x_j)` (a combination of transfers). -/
noncomputable def expComb (lam : ℝ) : ℝ := ∑ j, δ j * curvedTransform lam (x j)

/-- The distinct values of `x`, sorted: `u 0 < u 1 < ⋯ < u N`, `N + 1 ≤ |O|`. -/
theorem exists_sorted_values [Nonempty O] :
    ∃ (N : ℕ) (u : ℕ → ℝ), (∀ p < N, u p < u (p + 1)) ∧ (∀ j, ∃ q ≤ N, x j = u q) ∧
      N + 1 ≤ Fintype.card O := by
  classical
  set V := Finset.univ.image x
  have hR : 0 < V.card := Finset.card_pos.2 (Finset.image_nonempty.2 Finset.univ_nonempty)
  set e := V.orderEmbOfFin rfl
  refine ⟨V.card - 1, fun n => e ⟨min n (V.card - 1), by omega⟩, ?_, ?_, ?_⟩
  · intro p hp
    refine e.strictMono ?_
    rw [Fin.mk_lt_mk]
    omega
  · intro j
    have hj : x j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem x (Finset.mem_univ j))
    obtain ⟨q, hq⟩ := hj
    refine ⟨q, by omega, ?_⟩
    rw [← hq]
    congr 1
    ext
    simp only
    omega
  · have : V.card ≤ Fintype.card O := Finset.card_image_le.trans_eq Finset.card_univ
    omega

variable {x δ}

/-- The step function is constant on each piece `[u p, u (p+1))`. -/
theorem stepFn_eq_of_mem_Ico {N : ℕ} {u : ℕ → ℝ} (hu : ∀ p < N, u p < u (p + 1))
    (hx : ∀ j, ∃ q ≤ N, x j = u q) {p : ℕ} (hp : p < N) {s : ℝ}
    (hs : s ∈ Ico (u p) (u (p + 1))) : stepFn x δ s = stepFn x δ (u p) := by
  unfold stepFn
  refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
  obtain ⟨q, hq, hjq⟩ := hx j
  rw [hjq]
  rcases le_or_gt q p with hqp | hqp
  · have := le_of_lt_succ_pieces hu hqp hp.le
    constructor <;> intro h <;> linarith [hs.1]
  · have := le_of_lt_succ_pieces hu (show p + 1 ≤ q by omega) hq
    constructor <;> intro h <;> linarith [hs.2, (hu p hp)]

/-- A step function vanishing on every piece vanishes everywhere (it is `∑ δ = 0` below the
smallest value and `0` above the largest). -/
theorem stepFn_eq_zero_of_pieces {N : ℕ} {u : ℕ → ℝ} (hu : ∀ p < N, u p < u (p + 1))
    (hx : ∀ j, ∃ q ≤ N, x j = u q) (hδ : ∑ j, δ j = 0)
    (h0 : ∀ p < N, stepFn x δ (u p) = 0) (s : ℝ) : stepFn x δ s = 0 := by
  rcases lt_or_ge s (u 0) with hs0 | hs0
  · unfold stepFn
    rw [Finset.filter_true_of_mem fun j _ => ?_]
    · exact hδ
    · obtain ⟨q, hq, hjq⟩ := hx j
      rw [hjq]
      exact hs0.trans_le (le_of_lt_succ_pieces hu (Nat.zero_le q) hq)
  rcases le_or_gt (u N) s with hsN | hsN
  · unfold stepFn
    rw [Finset.filter_false_of_mem fun j _ => ?_, Finset.sum_empty]
    obtain ⟨q, hq, hjq⟩ := hx j
    rw [hjq, not_lt]
    exact (le_of_lt_succ_pieces hu hq le_rfl).trans hsN
  · classical
    set p := Nat.findGreatest (fun p => u p ≤ s) N
    have hps : u p ≤ s := Nat.findGreatest_spec (P := fun p => u p ≤ s) (Nat.zero_le N) hs0
    have hpN : p < N := by
      rcases (Nat.findGreatest_le (P := fun p => u p ≤ s) N).lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h] at hsN
        linarith
    have hsp : s < u (p + 1) := by
      by_contra h
      exact Nat.findGreatest_is_greatest (P := fun p => u p ≤ s) (Nat.lt_succ_self p)
        (by omega) (not_lt.1 h)
    rw [stepFn_eq_of_mem_Ico hu hx hpN ⟨hps, hsp⟩]
    exact h0 p hpN


/-- `φ_λ(b) − φ_λ(a) = ∫_a^b e^{λs} ds`. -/
theorem curvedTransform_sub_eq_integral (lam a b : ℝ) :
    curvedTransform lam b - curvedTransform lam a = ∫ s in a..b, Real.exp (lam * s) := by
  rw [curvedTransform_eq_integral, curvedTransform_eq_integral,
    intervalIntegral.integral_interval_sub_left]
  · exact (by fun_prop : Continuous fun s => Real.exp (lam * s)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun s => Real.exp (lam * s)).intervalIntegrable _ _

/-- **Piecewise representation**: `∑_j δ_j φ_λ(x_j) = ∑_p T_p ∫_{u_p}^{u_{p+1}} e^{λs} ds` with
`T_p` the value of the step function on the `p`-th piece. -/
theorem expComb_eq_sum {N : ℕ} {u : ℕ → ℝ} (hu : ∀ p < N, u p < u (p + 1))
    (hx : ∀ j, ∃ q ≤ N, x j = u q) (hδ : ∑ j, δ j = 0) (lam : ℝ) :
    expComb x δ lam =
      ∑ p ∈ Finset.range N, stepFn x δ (u p) * ∫ s in u p..u (p + 1), Real.exp (lam * s) := by
  classical
  set I : ℕ → ℝ := fun p => ∫ s in u p..u (p + 1), Real.exp (lam * s)
  have hφ : ∀ q ≤ N, curvedTransform lam (u q) - curvedTransform lam (u 0) =
      ∑ p ∈ Finset.range N, if u p < u q then I p else 0 := by
    intro q hq
    rw [← Finset.sum_filter]
    have hf : (Finset.range N).filter (fun p => u p < u q) = Finset.range q := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hp, h⟩
        exact (lt_iff_of_pieces hu hp.le hq).1 h
      · intro hp
        exact ⟨by omega, (lt_iff_of_pieces hu (by omega) hq).2 hp⟩
    rw [hf, ← Finset.sum_range_sub (fun p => curvedTransform lam (u p))]
    exact Finset.sum_congr rfl fun p _ => curvedTransform_sub_eq_integral lam _ _
  have h1 : expComb x δ lam =
      ∑ j, δ j * (curvedTransform lam (x j) - curvedTransform lam (u 0)) := by
    unfold expComb
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hδ, zero_mul, sub_zero]
  rw [h1]
  have h2 : ∀ j, δ j * (curvedTransform lam (x j) - curvedTransform lam (u 0)) =
      ∑ p ∈ Finset.range N, if u p < x j then δ j * I p else 0 := by
    intro j
    obtain ⟨q, hq, hjq⟩ := hx j
    rw [hjq, hφ q hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  rfl

end Step



section Cuts

variable (u T : ℕ → ℝ) (g : ℝ → ℝ)

/-- Invariant of the left-to-right scan over the pieces `(u p, u (p+1))`, `p < N`: a multiset of
cuts `C` and a sign `ε` making `ε T_p ∏_{c ∈ C} (s − c) ≥ 0` on every piece, together with an
alternating chain of `g` of length `|C|` whose last point lies to the right of every cut. -/
def CutInv (N : ℕ) : Prop :=
  ∃ (C : Multiset ℝ) (ε : ℝ) (k : ℕ) (t : Fin (k + 1) → ℝ), Multiset.card C = k ∧
    (ε = 1 ∨ ε = -1) ∧
    (∀ p < N, ∀ s ∈ Ioo (u p) (u (p + 1)), 0 ≤ ε * T p * (C.map fun c => s - c).prod) ∧
    k + 1 ≤ N ∧ StrictMono t ∧
    (∀ i : Fin k, g (t i.castSucc) * g (t i.succ) < 0) ∧
    ∃ p < N, t (Fin.last _) ∈ Ioo (u p) (u (p + 1)) ∧ (∀ c ∈ C, c ≤ u p) ∧ 0 < ε * T p

variable {u}

/-- `∏_{c ∈ C} (s − c) > 0` when every cut lies left of `s`. -/
theorem prod_pos_of_lt {C : Multiset ℝ} {s : ℝ} (h : ∀ c ∈ C, c < s) :
    0 < (C.map fun c => s - c).prod :=
  Multiset.prod_pos fun x hx => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    exact sub_pos.2 (h c hc)

variable {T g}

/-- One step of the scan: add the piece `N`, adding the cut `u N` when the sign flips. -/
theorem cutInv_succ {N : ℕ} (hu : ∀ p < N + 1, u p < u (p + 1))
    (hgT : ∀ p < N + 1, ∀ s ∈ Ioo (u p) (u (p + 1)), g s = T p)
    (h : (∀ p < N, T p = 0) ∨ CutInv u T g N) :
    (∀ p < N + 1, T p = 0) ∨ CutInv u T g (N + 1) := by
  have hmono : ∀ {p q : ℕ}, p ≤ q → q ≤ N + 1 → u p ≤ u q := fun hpq hq =>
    le_of_lt_succ_pieces hu hpq hq
  set m := (u N + u (N + 1)) / 2 with hm
  have hmN : m ∈ Ioo (u N) (u (N + 1)) := by
    have := hu N (by omega)
    constructor <;> linarith
  rcases h with h0 | ⟨C, ε, k, t, hCk, hε, hsign, hcard, ht, halt, p₀, hp₀, htp₀, hCp₀, hεp₀⟩
  · by_cases hTN : T N = 0
    · left
      intro p hp
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · exact h0 p hp
      · exact hTN
    · right
      refine ⟨0, if 0 < T N then 1 else -1, 0, fun _ => m, by simp, ?_, ?_, by simp, ?_, ?_, N,
        by omega, hmN, by simp, ?_⟩
      · split_ifs <;> simp
      · intro p hp s _
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
        · simp [h0 p hp]
        · simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
          split_ifs with hT
          · linarith
          · linarith [lt_of_le_of_ne (not_lt.1 hT) hTN]
      · exact Fin.strictMono_iff_lt_succ.2 fun i => i.elim0
      · intro i
        exact i.elim0
      · split_ifs with hT
        · linarith
        · linarith [lt_of_le_of_ne (not_lt.1 hT) hTN]
  · right
    have hCN : ∀ c ∈ C, c ≤ u N := fun c hc => (hCp₀ c hc).trans (hmono (by omega) (by omega))
    have hCs : ∀ s ∈ Ioo (u N) (u (N + 1)), 0 < (C.map fun c => s - c).prod := fun s hs =>
      prod_pos_of_lt fun c hc => lt_of_le_of_lt (hCN c hc) hs.1
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    by_cases hTN : 0 ≤ ε * T N
    · -- keep the same cuts
      refine ⟨C, ε, k, t, hCk, hε, ?_, by omega, ht, halt, p₀, by omega, htp₀, hCp₀, hεp₀⟩
      intro p hp s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · exact hsign p hp s hs
      · exact mul_nonneg hTN (hCs s hs).le
    · -- add the cut `u N`
      push Not at hTN
      have htlast : t (Fin.last _) < m := by
        have h1 : u (p₀ + 1) ≤ u N := hmono (by omega) (by omega)
        linarith [htp₀.2, hmN.1]
      refine ⟨u N ::ₘ C, -ε, k + 1, Fin.snoc t m, by simp [hCk], ?_, ?_, ?_, ?_, ?_, N, by omega,
        ?_, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> norm_num
      · intro p hp s hs
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
        · have hsN : s - u N ≤ 0 := by
            have : u (p + 1) ≤ u N := hmono (by omega) (by omega)
            linarith [hs.2]
          have := hsign p hp s hs
          nlinarith
        · have h1 := hCs s hs
          have h2 : 0 < s - u p := sub_pos.2 hs.1
          have : 0 < -ε * T p * ((s - u p) * (C.map fun c => s - c).prod) := by
            have : 0 < -ε * T p := by linarith
            positivity
          exact this.le
      · omega
      · rw [Fin.strictMono_iff_lt_succ]
        intro i
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          exact htlast
        | cast i =>
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact ht Fin.castSucc_lt_succ
      · intro i
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          rw [hgT N (by omega) m hmN]
          have hgl : g (t (Fin.last _)) = T p₀ := hgT p₀ (by omega) _ htp₀
          rw [hgl]
          have : ε * T p₀ * (ε * T N) < 0 := mul_neg_of_pos_of_neg hεp₀ hTN
          nlinarith
        | cast i =>
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact halt i
      · simp only [Fin.snoc_last]
        exact hmN
      · intro c hc
        rcases Multiset.mem_cons.1 hc with rfl | hc
        · exact le_rfl
        · exact hCN c hc
      · linarith

/-- The scan over the first `N` pieces: all values vanish, or the invariant holds. -/
theorem cutInv_of_le (N : ℕ) (hu : ∀ p < N, u p < u (p + 1))
    (hgT : ∀ p < N, ∀ s ∈ Ioo (u p) (u (p + 1)), g s = T p) :
    (∀ p < N, T p = 0) ∨ CutInv u T g N := by
  induction N with
  | zero => left; intro p hp; omega
  | succ N ih =>
    exact cutInv_succ hu hgT (ih (fun p hp => hu p (by omega)) fun p hp => hgT p (by omega))

end Cuts


section Main

variable {O : Type*} [Fintype O] {x δ : O → ℝ}

/-- **Descartes' rule for combinations of transfers.** If `∑_j δ_j = 0` and the signed step
function `s ↦ ∑_{j : s < x_j} δ_j` is not identically zero, then `λ ↦ ∑_j δ_j φ_λ(x_j)` has at most
`K` zeros counted with multiplicity, for some `K` with `K + 2 ≤ |O|` and `K` at most the number of
sign changes of the step function. -/
theorem expComb_zerosLE (hδ : ∑ j, δ j = 0) (hne : ∃ s, stepFn x δ s ≠ 0) :
    ∃ K : ℕ, ZerosLE (expComb x δ) K ∧ K + 2 ≤ Fintype.card O ∧
      (K : ℕ∞) ≤ signChanges (stepFn x δ) := by
  have : Nonempty O := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨s, hs⟩ := hne
    exact hs (by simp [stepFn])
  obtain ⟨N, u, hu, hx, hN⟩ := exists_sorted_values x
  have hgT : ∀ p < N, ∀ s ∈ Ioo (u p) (u (p + 1)), stepFn x δ s = stepFn x δ (u p) :=
    fun p hp s hs => stepFn_eq_of_mem_Ico hu hx hp ⟨hs.1.le, hs.2⟩
  rcases cutInv_of_le (T := fun p => stepFn x δ (u p)) N hu hgT with h0 |
    ⟨C, ε, k, t, hCk, hε, hsign, hcard, ht, halt, p₀, hp₀, htp₀, hCp₀, hεp₀⟩
  · obtain ⟨s, hs⟩ := hne
    exact absurd (stepFn_eq_zero_of_pieces hu hx hδ h0 s) hs
  refine ⟨k, ?_, by omega, ?_⟩
  · set L : ℝ → ℝ := laplaceSum (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) (Finset.range N) u
      (fun p => u (p + 1)) (fun p _ => stepFn x δ (u p))
    have hL : expComb x δ = L := by
      funext lam
      rw [expComb_eq_sum hu hx hδ lam]
      simp only [L, laplaceSum, Finset.sum_empty, zero_add]
      exact Finset.sum_congr rfl fun p _ => by rw [intervalIntegral.integral_mul_const, mul_comm]
    have hLε : laplaceSum (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) (Finset.range N) u
        (fun p => u (p + 1)) (fun p _ => ε * stepFn x δ (u p)) = fun lam => ε * L lam := by
      funext lam
      simp only [L, laplaceSum, Finset.sum_empty, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
    have hZ := zerosLE_laplaceSum (∅ : Finset ℕ) (fun _ => 0) (Finset.range N) u
      (fun p => u (p + 1)) C (fun _ => 0) (fun p _ => ε * stepFn x δ (u p))
      (fun _ _ => continuous_const) (fun p hp => (hu p (Finset.mem_range.1 hp)).le)
      (fun q hq => absurd hq (Finset.notMem_empty q))
      (fun p hp s hs => by simpa [mul_assoc] using hsign p (Finset.mem_range.1 hp) s hs)
      (Or.inr ⟨p₀, Finset.mem_range.2 hp₀, hu p₀ hp₀, fun s hs => by
        have := mul_pos hεp₀ (prod_pos_of_lt fun c hc => lt_of_le_of_lt (hCp₀ c hc) hs.1)
        simpa [mul_assoc] using this⟩)
    rw [hLε, hCk] at hZ
    rw [hL]
    exact ZerosLE.of_mul (u := fun _ => ε) contDiff_const
      (contDiff_laplaceSum _ _ _ _ _ _ fun _ _ => continuous_const) hZ
  · exact le_iSup_of_le k (le_iSup_of_le t (le_iSup_of_le ⟨ht, halt⟩ le_rfl))

/-- If the step function vanishes, the combination of transfers vanishes. -/
theorem expComb_eq_zero (hδ : ∑ j, δ j = 0) (h0 : ∀ s, stepFn x δ s = 0) (lam : ℝ) :
    expComb x δ lam = 0 := by
  rcases isEmpty_or_nonempty O with hO | hO
  · simp [expComb]
  obtain ⟨N, u, hu, hx, -⟩ := exists_sorted_values x
  rw [expComb_eq_sum hu hx hδ lam]
  simp [h0]

end Main

/-- For an analytic function, the derivative-based zero bound bounds the analytic orders. -/
theorem ZerosLE.sum_analyticOrderAt_le {f : ℝ → ℝ} (hf : ∀ z, AnalyticAt ℝ f z) {k : ℕ}
    (h : ZerosLE f k) (Z : Finset ℝ) : ∑ z ∈ Z, analyticOrderAt f z ≤ k := by
  have hfin : ∀ z, analyticOrderAt f z ≠ ⊤ := by
    intro z hz
    have := h {z} (fun _ => k + 1) (by
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf w)).1
        (by rw [hz]; exact le_top))
    simp at this
  have hv : ∀ z ∈ Z, VanishesTo f z (analyticOrderAt f z).toNat := fun z _ =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf z)).1
      (by rw [ENat.natCast_toNat (hfin z)])
  have := h Z _ hv
  calc ∑ z ∈ Z, analyticOrderAt f z = ((∑ z ∈ Z, (analyticOrderAt f z).toNat : ℕ) : ℕ∞) := by
        push_cast
        exact Finset.sum_congr rfl fun z _ => (ENat.natCast_toNat (hfin z)).symm
    _ ≤ k := by exact_mod_cast this

/-- A function with at most `k` zeros (with multiplicity) has a finite zero set of size `≤ k`. -/
theorem ZerosLE.exists_finset {f : ℝ → ℝ} {k : ℕ} (h : ZerosLE f k) :
    ∃ Z : Finset ℝ, (∀ z, f z = 0 ↔ z ∈ Z) ∧ Z.card ≤ k := by
  have hv : ∀ Z : Finset ℝ, (∀ z ∈ Z, f z = 0) → Z.card ≤ k := fun Z hZ => by
    have := h Z (fun _ => 1) fun z hz i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hZ z hz
    simpa using this
  have hfin : {z | f z = 0}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    have := hv t fun z hz => ht hz
    omega
  refine ⟨hfin.toFinset, fun z => by simp, hv _ fun z hz => by simpa using hz⟩


/-! ### Combinations of transfers -/

section Transfer

variable {A O : Type*} [Fintype A] [Fintype O] (M : Model A O)

/-- `∑_b c_b Φ_b(λ) = ∑_j δ_j φ_λ(x_j)` with `δ_j = ∑_b c_b F_{bj}`. -/
theorem sum_mul_expTransfer_eq_expComb (c : A → ℝ) (lam : ℝ) :
    ∑ b, c b * expTransfer M lam b =
      expComb M.reward (fun j => ∑ b, c b * (M.law b).weights j) lam := by
  simp only [expComb, expTransfer_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

/-- `∑_b c_b S_b(s)` is the step function of `δ_j = ∑_b c_b F_{bj}`. -/
theorem sum_mul_survival_eq_stepFn (c : A → ℝ) (s : ℝ) :
    ∑ b, c b * survival M b s = stepFn M.reward (fun j => ∑ b, c b * (M.law b).weights j) s := by
  simp only [stepFn, survival, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- `∑_j ∑_b c_b F_{bj} = ∑_b c_b` (rows of the law sum to `1`). -/
theorem sum_sum_mul_weights (c : A → ℝ) :
    ∑ j, ∑ b, c b * (M.law b).weights j = ∑ b, c b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by
    rw [← Finset.mul_sum, (M.law b).total_of_fintype, mul_one]

variable {M}

/-- **Zero bound for combinations of transfers** (`∑_b c_b = 0`, not all survival combinations
zero): `λ ↦ ∑_b c_b Φ_b(λ)` has at most `K` zeros counted with multiplicity, `K + 2 ≤ m`, and `K`
at most the number of sign changes of `s ↦ ∑_b c_b S_b(s)`. -/
theorem comb_zerosLE {c : A → ℝ} (hc : ∑ b, c b = 0)
    (hne : ∃ s, ∑ b, c b * survival M b s ≠ 0) :
    ∃ K : ℕ, ZerosLE (fun lam => ∑ b, c b * expTransfer M lam b) K ∧
      K + 2 ≤ Fintype.card O ∧ (K : ℕ∞) ≤ signChanges (fun s => ∑ b, c b * survival M b s) := by
  have hδ := sum_sum_mul_weights M c
  rw [hc] at hδ
  obtain ⟨s, hs⟩ := hne
  rw [sum_mul_survival_eq_stepFn] at hs
  obtain ⟨K, hK, hKm, hKs⟩ := expComb_zerosLE hδ ⟨s, hs⟩
  refine ⟨K, ?_, hKm, ?_⟩
  · convert hK using 1
    funext lam
    exact sum_mul_expTransfer_eq_expComb M c lam
  · convert hKs using 2
    funext s
    exact sum_mul_survival_eq_stepFn M c s

/-- If `∑_b c_b S_b ≡ 0` (and `∑_b c_b = 0`), then `∑_b c_b Φ_b ≡ 0`. -/
theorem comb_eq_zero {c : A → ℝ} (hc : ∑ b, c b = 0)
    (h0 : ∀ s, ∑ b, c b * survival M b s = 0) (lam : ℝ) :
    ∑ b, c b * expTransfer M lam b = 0 := by
  have hδ := sum_sum_mul_weights M c
  rw [hc] at hδ
  rw [sum_mul_expTransfer_eq_expComb]
  exact expComb_eq_zero hδ (fun s => by rw [← sum_mul_survival_eq_stepFn]; exact h0 s) lam

/-- The dichotomy used for `Λ_a`: a zero-sum combination of transfers is identically zero, or has a
finite zero set with at most `m − 2` elements. -/
theorem comb_dichotomy {c : A → ℝ} (hc : ∑ b, c b = 0) :
    (∀ lam, ∑ b, c b * expTransfer M lam b = 0) ∨
      ∃ Z : Finset ℝ, (∀ lam, ∑ b, c b * expTransfer M lam b = 0 ↔ lam ∈ Z) ∧
        Z.card + 2 ≤ Fintype.card O := by
  by_cases h0 : ∀ s, ∑ b, c b * survival M b s = 0
  · exact Or.inl (comb_eq_zero hc h0)
  · push Not at h0
    obtain ⟨K, hK, hKm, -⟩ := comb_zerosLE hc h0
    obtain ⟨Z, hZ, hZK⟩ := hK.exists_finset
    exact Or.inr ⟨Z, hZ, by omega⟩

end Transfer



/-- **Fourier–Motzkin for one variable.** `∃ α ≥ 0, ∀ k, e_k ≤ α D_k` iff `α = 0` works or the
largest lower bound `α = e_j / D_j` (`D_j > 0`) works; the latter is a sign condition on `D_j` and
on `e_j D_k − e_k D_j`. -/
theorem exists_feasible_iff {A : Type*} [Fintype A] (D e : A → ℝ) :
    (∃ α, 0 ≤ α ∧ ∀ k, e k ≤ α * D k) ↔
      (∀ k, e k ≤ 0) ∨ ∃ j, 0 < D j ∧ 0 ≤ e j ∧ ∀ k, 0 ≤ e j * D k - e k * D j := by
  classical
  constructor
  · rintro ⟨α, hα, h⟩
    by_cases he : ∀ k, e k ≤ 0
    · exact Or.inl he
    push Not at he
    obtain ⟨k₀, hk₀⟩ := he
    have hD₀ : 0 < D k₀ := by
      by_contra hneg
      push Not at hneg
      have := h k₀
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hα hneg]
    obtain ⟨j, hj, hjmax⟩ := (Finset.univ.filter fun k => 0 < D k).exists_max_image
      (fun k => e k / D k) ⟨k₀, by simp [hD₀]⟩
    rw [Finset.mem_filter] at hj
    have hDj := hj.2
    have hej : 0 < e j := by
      have h1 := hjmax k₀ (by simp [hD₀])
      have h2 : 0 < e k₀ / D k₀ := div_pos hk₀ hD₀
      have h3 : 0 < e j / D j := by linarith
      exact (div_pos_iff_of_pos_right hDj).1 h3
    refine Or.inr ⟨j, hDj, hej.le, fun k => ?_⟩
    by_cases hDk : 0 < D k
    · have := hjmax k (by simp [hDk])
      rw [div_le_div_iff₀ hDk hDj] at this
      linarith
    · push Not at hDk
      nlinarith [mul_le_mul_of_nonneg_right (h k) hDj.le, mul_le_mul_of_nonpos_right (h j) hDk]
  · rintro (h | ⟨j, hDj, hej, h⟩)
    · exact ⟨0, le_rfl, fun k => by simpa using h k⟩
    · refine ⟨e j / D j, div_nonneg hej hDj.le, fun k => ?_⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hDj]
      linarith [h k]

/-- A continuous function without zeros on `[w, y]` has the same sign at `w` and `y`. -/
theorem sign_iff_of_forall_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {w y : ℝ} (hwy : w ≤ y)
    (h : ∀ c ∈ Icc w y, f c ≠ 0) : (0 < f w ↔ 0 < f y) ∧ (0 ≤ f w ↔ 0 ≤ f y) := by
  have hw := h w ⟨le_rfl, hwy⟩
  have hy := h y ⟨hwy, le_rfl⟩
  have k1 : ¬ (0 < f w ∧ f y < 0) := by
    rintro ⟨h1, h2⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hwy hf.continuousOn ⟨h2.le, h1.le⟩
    exact h c hc hc0
  have k2 : ¬ (f w < 0 ∧ 0 < f y) := by
    rintro ⟨h1, h2⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hwy hf.continuousOn ⟨h1.le, h2.le⟩
    exact h c hc hc0
  rcases lt_or_gt_of_ne hw with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
  · exact ⟨⟨fun h => absurd h (not_lt.2 h1.le), fun h => absurd h (not_lt.2 h2.le)⟩,
      ⟨fun h => absurd h (not_le.2 h1), fun h => absurd h (not_le.2 h2)⟩⟩
  · exact absurd ⟨h1, h2⟩ k2
  · exact absurd ⟨h1, h2⟩ k1
  · exact ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun _ => h2.le, fun _ => h1.le⟩⟩



/-- **Descartes' bound for exponential sums** (distinct exponents, not all coefficients zero):
`t ↦ ∑_a γ_a e^{t θ_a}` has at most `p − 1` real zeros counted with multiplicity. -/
theorem expSum_zerosLE {p : ℕ} {θ : Fin p → ℝ} (hθ : Function.Injective θ) {γ : Fin p → ℝ}
    (hγ : γ ≠ 0) : ZerosLE (fun t => ∑ a, γ a * Real.exp (t * θ a)) (p - 1) := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a, γ a ≠ 0 := by
    by_contra h
    push Not at h
    exact hγ (funext h)
  set π : ℝ := γ a₀ * ∏ b ∈ Finset.univ.erase a₀, (θ a₀ - θ b) with hπdef
  have hπ : π ≠ 0 := mul_ne_zero ha₀ (Finset.prod_ne_zero_iff.2 fun b hb =>
    sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hb (hθ h).symm)
  set C : Multiset ℝ := (Finset.univ.erase a₀).val.map θ
  have hprod : ∀ x : ℝ, (C.map fun c => x - c).prod = ∏ b ∈ Finset.univ.erase a₀, (x - θ b) := by
    intro x
    simp only [C, Multiset.map_map, Function.comp_def]
    rfl
  have hcard : Multiset.card C = p - 1 := by
    simp [C]
  have hZ := zerosLE_laplaceSum (Finset.univ : Finset (Fin p)) θ (∅ : Finset ℕ) (fun _ => 0)
    (fun _ => 0) C (fun q => π * γ q) (fun _ _ => 0) (by simp) (by simp)
    (fun q _ => by
      rw [hprod]
      by_cases hq : q = a₀
      · subst hq
        rw [mul_assoc, ← hπdef]
        exact mul_self_nonneg π
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩) (sub_self _),
          mul_zero])
    (by simp)
    (Or.inl ⟨a₀, Finset.mem_univ _, by
      rw [hprod, mul_assoc, ← hπdef]
      exact mul_self_pos.2 hπ⟩)
  rw [hcard] at hZ
  have hL : laplaceSum (Finset.univ : Finset (Fin p)) (fun q => π * γ q) θ (∅ : Finset ℕ)
      (fun _ => 0) (fun _ => 0) (fun _ _ => 0) = fun t => π * ∑ a, γ a * Real.exp (t * θ a) := by
    funext t
    simp [laplaceSum, Finset.mul_sum, mul_assoc]
  rw [hL] at hZ
  exact ZerosLE.of_mul (u := fun _ => π) contDiff_const (by fun_prop) hZ


/-- **D1** (blueprint): a nonzero exponential sum with `r` distinct exponents has at most `r − 1`
real zeros counted with multiplicity (`analyticOrderAt`). -/
theorem expSum_sum_analyticOrderAt_le {r : ℕ} {v : Fin r → ℝ} (hv : Function.Injective v)
    {d : Fin r → ℝ} (hd : d ≠ 0) (Z : Finset ℝ) :
    ∑ l ∈ Z, analyticOrderAt (fun t => ∑ q, d q * Real.exp (t * v q)) l + 1 ≤ (r : ℕ∞) := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact absurd (funext fun i => i.elim0) hd
    · exact hr
  have h := (expSum_zerosLE hv hd).sum_analyticOrderAt_le (fun z => by fun_prop) Z
  calc _ ≤ ((r - 1 : ℕ) : ℕ∞) + 1 := by gcongr
    _ = r := by norm_cast; omega

/-- **D2** (blueprint): a zero-sum combination of transfers that is not identically zero has at
most `m − 2` real zeros counted with multiplicity (`analyticOrderAt`). -/
theorem sum_analyticOrderAt_comb_le {A O : Type*} [Fintype A] [Fintype O] (M : Model A O)
    {c : A → ℝ} (hc : ∑ b, c b = 0) (hne : ∃ lam, ∑ b, c b * expTransfer M lam b ≠ 0)
    (Z : Finset ℝ) :
    ∑ l ∈ Z, analyticOrderAt (fun lam => ∑ b, c b * expTransfer M lam b) l + 2 ≤
      (Fintype.card O : ℕ∞) := by
  have hs : ∃ s, ∑ b, c b * survival M b s ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨lam, hlam⟩ := hne
    exact hlam (comb_eq_zero hc h lam)
  obtain ⟨K, hK, hKm, -⟩ := comb_zerosLE hc hs
  have h := hK.sum_analyticOrderAt_le (fun z => by
    have : ∀ b, AnalyticAt ℝ (fun lam => c b * expTransfer M lam b) z := fun b =>
      analyticAt_const.mul (analyticAt_expTransfer M b z)
    exact Finset.analyticAt_fun_sum _ fun b _ => this b) Z
  calc _ ≤ (K : ℕ∞) + 2 := by gcongr
    _ ≤ _ := by exact_mod_cast hKm

end ThmFinite

/-- **main.tex Thm 16 (structure of `Λ_a`).** For every action `a`, `Λ_a` is a finite union of
intervals with at most `(m − 2) C(n, 2) + 1` connected components: the union of that many
intervals (`OrdConnected` sets, possibly empty). For `m = 1` the truncated `m − 2 = 0` gives the
bound `1`. -/
def thm_finite : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M → ∀ a : A,
    ∃ I : Fin ((Fintype.card O - 2) * (Fintype.card A).choose 2 + 1) → Set ℝ,
      (∀ q, (I q).OrdConnected) ∧ curvatureSet M a = ⋃ q, I q

theorem thm_finite_verdict : thm_finite := by
  intro A O _ _ M _ a
  classical
  obtain ⟨e, he⟩ : ∃ e : A → ℝ, e = fun k => M.cost a - M.cost k := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : A → ℝ → ℝ, D = fun k l => expTransfer M l a - expTransfer M l k :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : A → A → ℝ → ℝ, H = fun j k l => e j * D k l - e k * D j l := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : A → A → ℝ → ℝ,
      G = fun j k => if j = a then D k else if k = a then D j else H j k := ⟨_, rfl⟩
  have hH' : ∀ j k l, H j k l = e j * D k l - e k * D j l := fun j k l => by rw [hH]
  -- membership in `Λ_a` through signs
  have hmem : ∀ l, l ∈ curvatureSet M a ↔
      (∀ k, e k ≤ 0) ∨ ∃ j, 0 < D j l ∧ 0 ≤ e j ∧ ∀ k, 0 ≤ H j k l := by
    intro l
    rw [mem_curvatureSet_iff]
    simp only [hH']
    refine Iff.trans ?_ (ThmFinite.exists_feasible_iff (fun k => D k l) e)
    refine exists_congr fun α => and_congr_right fun _ => forall_congr' fun k => ?_
    subst he hD
    constructor <;> intro h <;> linarith
  have hDa : ∀ l, D a l = 0 := fun l => by rw [hD]; exact sub_self _
  have hea : e a = 0 := by rw [he]; exact sub_self _
  -- every `G j k` is a zero-sum combination of transfers
  have hDc : ∀ k l, D k l = ∑ b, ((if b = a then 1 else 0) - (if b = k then 1 else 0)) *
      expTransfer M l b := by
    intro k l
    rw [hD]
    simp [sub_mul, Finset.sum_sub_distrib]
  have hcomb : ∀ j k, ∃ c : A → ℝ, ∑ b, c b = 0 ∧ ∀ l, G j k l = ∑ b, c b * expTransfer M l b := by
    intro j k
    have hD1 : ∀ k : A, ∑ b : A, ((if b = a then (1 : ℝ) else 0) - (if b = k then 1 else 0)) = 0 :=
      fun k => by simp [Finset.sum_sub_distrib]
    by_cases hja : j = a
    · exact ⟨_, hD1 k, fun l => by rw [hG]; simp only [hja, ite_true]; exact hDc k l⟩
    by_cases hka : k = a
    · exact ⟨_, hD1 j, fun l => by
        rw [hG]; simp only [hja, hka, ite_true, ite_false]; exact hDc j l⟩
    refine ⟨fun b => e j * ((if b = a then 1 else 0) - (if b = k then 1 else 0)) -
      e k * ((if b = a then 1 else 0) - (if b = j then 1 else 0)), ?_, fun l => ?_⟩
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD1, hD1]
      ring
    · rw [hG]
      simp only [hja, hka, ite_false]
      rw [hH', hDc k l, hDc j l, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  have hGcont : ∀ j k, Continuous (G j k) := by
    intro j k
    obtain ⟨c, -, hc⟩ := hcomb j k
    rw [show G j k = fun l => ∑ b, c b * expTransfer M l b from funext hc]
    exact continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_expTransfer M b)
  -- zero sets
  have hZ : ∀ j k, ∃ Z : Finset ℝ, Z.card ≤ Fintype.card O - 2 ∧
      ((∀ l, G j k l = 0) ∨ ∀ l, G j k l = 0 ↔ l ∈ Z) := by
    intro j k
    obtain ⟨c, hc0, hc⟩ := hcomb j k
    rcases ThmFinite.comb_dichotomy (M := M) hc0 with h0 | ⟨Z, hZ, hZc⟩
    · exact ⟨∅, by simp, Or.inl fun l => by rw [hc]; exact h0 l⟩
    · exact ⟨Z, by omega, Or.inr fun l => by rw [hc]; exact hZ l⟩
  choose Zf hZfc hZf using hZ
  have hGsymm : ∀ j k, j ≠ k → ∀ l, G k j l = 0 ↔ G j k l = 0 := by
    intro j k hjk l
    rw [hG]
    by_cases hja : j = a
    · subst hja
      simp [Ne.symm hjk]
    by_cases hka : k = a
    · subst hka
      simp [hja]
    simp only [hja, hka, ite_false, hH']
    constructor <;> intro h <;> linarith
  -- the finite set of all relevant zeros
  set ZS : Sym2 A → Finset ℝ := Sym2.lift ⟨fun j k => Zf j k ∩ Zf k j,
    fun _ _ => Finset.inter_comm _ _⟩
  set P : Finset (Sym2 A) := (Finset.univ.offDiag).image (Function.uncurry Sym2.mk)
  set W : Finset ℝ := P.biUnion ZS
  have hWcard : W.card ≤ (Fintype.card O - 2) * (Fintype.card A).choose 2 := by
    refine (Finset.card_biUnion_le_card_mul P ZS (Fintype.card O - 2) fun z hz => ?_).trans ?_
    · obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.1 hz
      simp only [Function.uncurry_apply_pair, ZS, Sym2.lift_mk]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hZfc j k)
    · rw [Sym2.card_image_offDiag, Finset.card_univ, mul_comm]
  have hzW : ∀ j k, j ≠ k → (¬ ∀ l, G j k l = 0) → ∀ l, G j k l = 0 → l ∈ W := by
    intro j k hjk hne l hl
    have h1 : l ∈ Zf j k := ((hZf j k).resolve_left hne l).1 hl
    have hne' : ¬ ∀ l, G k j l = 0 := fun h => hne fun l => (hGsymm j k hjk l).1 (h l)
    have h2 : l ∈ Zf k j := ((hZf k j).resolve_left hne' l).1 ((hGsymm j k hjk l).2 hl)
    refine Finset.mem_biUnion.2 ⟨s(j, k), Finset.mem_image.2 ⟨(j, k), ?_, rfl⟩, ?_⟩
    · simp [hjk]
    · simp only [ZS, Sym2.lift_mk]
      exact Finset.mem_inter.2 ⟨h1, h2⟩
  have hGsign : ∀ j k, j ≠ k → ∀ w y, w ≤ y → (∀ z ∈ W, z ∉ Set.Icc w y) →
      (0 < G j k w ↔ 0 < G j k y) ∧ (0 ≤ G j k w ↔ 0 ≤ G j k y) := by
    intro j k hjk w y hwy hW
    by_cases h0 : ∀ l, G j k l = 0
    · simp [h0]
    · exact ThmFinite.sign_iff_of_forall_ne_zero (hGcont j k) hwy fun c hc hc0 =>
        hW c (hzW j k hjk h0 c hc0) hc
  have hDsign : ∀ j w y, w ≤ y → (∀ z ∈ W, z ∉ Set.Icc w y) → (0 < D j w ↔ 0 < D j y) := by
    intro j w y hwy hW
    by_cases hja : j = a
    · subst hja
      simp [hDa]
    · have := (hGsign a j (Ne.symm hja) w y hwy hW).1
      rw [hG] at this
      simpa using this
  have hHsign : ∀ j k w y, w ≤ y → (∀ z ∈ W, z ∉ Set.Icc w y) →
      (0 ≤ H j k w ↔ 0 ≤ H j k y) := by
    intro j k w y hwy hW
    by_cases hjk : j = k
    · subst hjk
      simp [hH']
    by_cases hja : j = a
    · subst hja
      simp [hH', hea, hDa]
    by_cases hka : k = a
    · subst hka
      simp [hH', hea, hDa]
    have := (hGsign j k hjk w y hwy hW).2
    rw [hG] at this
    simpa [hja, hka] using this
  have hconst : ∀ w y, w ≤ y → (∀ z ∈ W, z ∉ Set.Icc w y) →
      (w ∈ curvatureSet M a ↔ y ∈ curvatureSet M a) := by
    intro w y hwy hW
    rw [hmem, hmem]
    exact or_congr Iff.rfl (exists_congr fun j => and_congr (hDsign j w y hwy hW)
      (and_congr Iff.rfl (forall_congr' fun k => hHsign j k w y hwy hW)))
  -- the decomposition
  refine ⟨fun q => curvatureSet M a ∩ {x | (W.filter (· ≤ x)).card = q.val}, fun q => ?_, ?_⟩
  · refine Set.ordConnected_iff.2 fun x hx y hy hxy w hw => ?_
    have hsub : ∀ {u v : ℝ}, u ≤ v → W.filter (· ≤ u) ⊆ W.filter (· ≤ v) := fun huv z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans huv⟩
    have hcx : (W.filter (· ≤ x)).card = q.val := hx.2
    have hcy : (W.filter (· ≤ y)).card = q.val := hy.2
    have hcw1 := Finset.card_le_card (hsub hw.1)
    have hcw2 := Finset.card_le_card (hsub hw.2)
    refine ⟨?_, show (W.filter (· ≤ w)).card = q.val by omega⟩
    rcases hw.1.eq_or_lt with hxw | hxw
    · rw [← hxw]
      exact hx.1
    · refine (hconst w y hw.2 fun z hz hzI => ?_).2 hy.1
      have heq : W.filter (· ≤ x) = W.filter (· ≤ y) :=
        Finset.eq_of_subset_of_card_le (hsub hxy) (by omega)
      have : z ∈ W.filter (· ≤ y) := Finset.mem_filter.2 ⟨hz, hzI.2⟩
      rw [← heq, Finset.mem_filter] at this
      linarith [this.2, hzI.1]
  · ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨⟨(W.filter (· ≤ x)).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hWcard)⟩, hx, rfl⟩
    · rintro ⟨q, hx, -⟩
      exact hx

end CurvedContracts
