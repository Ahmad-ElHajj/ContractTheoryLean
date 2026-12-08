/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Results.OptimalContract
public import LinearContractTheory.Results.Proposition6

/-!
# DRT Proposition 7: two outcomes give a top-only optimal contract (App. C)

Blueprint: `blueprint/Proposition7.md`.
The statement is identical to `proposition7` in `Showcase.lean`.

## Proof

Write `ℓ < h` for the two outcomes and `p_b = F_b(h)`. The expected payment is affine in `p`:
`P_b(t) = t_ℓ + p_b (t_h − t_ℓ)`. With rewards sorted, A1 makes `p` strictly increasing in cost,
which gives MLRP. Take an optimal contract `t` implementing `a` (`optimalContract_exists`). Then
`a` satisfies CDFP; only the top tail is non-trivial, and it reads
`θ p_{a'} + (1 − θ) p_{a''} ≤ p_a` whenever `c_a = θ c_{a'} + (1 − θ) c_{a''}`:

* if `c_a = 0`, both mixed actions with positive weight have cost `0`, so they are `a` (A1);
* if `c_a > 0`, IC against the zero-cost action forces the slope `t_h − t_ℓ` to be positive, and
  the mixture of the IC constraints against `a'` and `a''` gives the claim directly (DRT argue
  through Proposition 2 instead).

Proposition 6 then concludes.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

open Lemma7

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]
variable [LinearOrder O] (M : Model A O)

/-- **Proposition 7.** With `m = 2` outcomes, there is an optimal contract paying only for the
highest outcome. -/
theorem proposition7 (hM : IsOrderedSetting M) (hm : Fintype.card O = 2) :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  obtain ⟨-, hA1, -, z, hz⟩ := hM.1
  have hinj := cost_injective hA1
  -- The two outcomes `l < h`.
  have hO : Nonempty O := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h, hh⟩ := Finite.exists_max (id : O → O)
  obtain ⟨l, hl⟩ := Finite.exists_min (id : O → O)
  have hh' : ∀ o, o ≤ h := hh
  have hl' : ∀ o, l ≤ o := hl
  have hne : l ≠ h := by
    intro heq
    have : Fintype.card O ≤ 1 := Fintype.card_le_one_iff.2 fun x y =>
      le_antisymm ((hh' x).trans (heq ▸ hl' y)) ((hh' y).trans (heq ▸ hl' x))
    omega
  have huniv : (Finset.univ : Finset O) = {l, h} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hm])).symm
  have hmem : ∀ o, o = l ∨ o = h := fun o => by
    have := Finset.mem_univ o
    rw [huniv] at this
    simpa using this
  have hsum : ∀ f : O → ℝ, ∑ o, f o = f l + f h := fun f => by rw [huniv, Finset.sum_pair hne]
  have htot : ∀ b, (M.law b).weights l = 1 - (M.law b).weights h := fun b => by
    have := (M.law b).total_of_fintype
    rw [hsum] at this
    linarith
  -- The expected payment is affine in `p_b = F_b(h)`.
  have hpay : ∀ (w : O → ℝ) b, M.payment w b = w l + (M.law b).weights h * (w h - w l) := by
    intro w b
    simp only [Model.payment, expectedUtility]
    rw [hsum, htot]
    ring
  -- `p` is strictly increasing in cost.
  have hp : ∀ b b', M.cost b < M.cost b' → (M.law b).weights h < (M.law b').weights h := by
    intro b b' hbb'
    have hR := (cost_lt_iff hA1).1 hbb'
    simp only [expReward, hpay] at hR
    have hx : M.reward l ≤ M.reward h := hM.2.1 (hl' h)
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_le_mul_of_nonneg_right hcon (sub_nonneg.2 hx)
    linarith
  -- MLRP.
  have hmlrp : MLRP M := by
    intro b b' hbb' j j' hjj'
    rcases hmem j' with rfl | rfl
    · exact absurd hjj' (not_lt.2 (hl' j))
    rcases hmem j with rfl | rfl
    · rw [htot, htot]
      have := hp b b' hbb'
      linarith
    · exact absurd hjj' (lt_irrefl _)
  -- An optimal contract `t`, implementing `a`.
  obtain ⟨a, t, -, hta, ht⟩ := optimalContract_exists M hM.1
  -- `a` satisfies CDFP.
  have hcdfp : CDFP M a := by
    intro a' a'' θ hθ hc
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
    have hmain : θ * (M.law a').weights h + (1 - θ) * (M.law a'').weights h ≤
        (M.law a).weights h := by
      rcases (M.cost_nonneg a).eq_or_lt with hca | hca
      · -- `c_a = 0`: the mixed actions with positive weight are `a` itself.
        have h1 := mul_nonneg hθ.1 (M.cost_nonneg a')
        have h2 := mul_nonneg hθ1 (M.cost_nonneg a'')
        have e1 : θ * (M.law a').weights h = θ * (M.law a).weights h := by
          rcases hθ.1.eq_or_lt with h0 | h0
          · rw [← h0, zero_mul, zero_mul]
          · have : θ * M.cost a' = 0 := by linarith
            have hc' : M.cost a' = M.cost a := by
              rw [← hca]
              exact (mul_eq_zero.1 this).resolve_left h0.ne'
            rw [hinj hc']
        have e2 : (1 - θ) * (M.law a'').weights h = (1 - θ) * (M.law a).weights h := by
          rcases hθ1.eq_or_lt with h0 | h0
          · rw [← h0, zero_mul, zero_mul]
          · have : (1 - θ) * M.cost a'' = 0 := by linarith
            have hc' : M.cost a'' = M.cost a := by
              rw [← hca]
              exact (mul_eq_zero.1 this).resolve_left h0.ne'
            rw [hinj hc']
        rw [e1, e2]
        linarith
      · -- `c_a > 0`: the slope `t_h − t_ℓ` is positive; mix the IC constraints.
        have hIC : ∀ b, (M.law b).weights h * (t h - t l) - M.cost b ≤
            (M.law a).weights h * (t h - t l) - M.cost a := by
          intro b
          have := hta.1.1 b
          simp only [Model.agentUtility, hpay] at this
          linarith
        have hpz := hp z a (hz ▸ hca)
        have hΔ : 0 < t h - t l := by
          by_contra hcon
          rw [not_lt] at hcon
          have h1 := hIC z
          have h2 := mul_le_mul_of_nonpos_right hpz.le hcon
          linarith
        have h1 := mul_le_mul_of_nonneg_left (hIC a') hθ.1
        have h2 := mul_le_mul_of_nonneg_left (hIC a'') hθ1
        have key : (θ * (M.law a').weights h + (1 - θ) * (M.law a'').weights h) * (t h - t l) ≤
            (M.law a).weights h * (t h - t l) := by
          linarith
        exact le_of_mul_le_mul_right key hΔ
    intro k
    rcases hmem k with rfl | rfl
    · -- The lower tail is everything: both totals are `1`.
      have hf : (Finset.univ.filter fun j => k ≤ j) = Finset.univ :=
        Finset.filter_true_of_mem fun j _ => hl' j
      rw [hf, hsum, hsum, htot a', htot a'', htot a]
      linarith
    · -- The upper tail is the top outcome.
      have hf : (Finset.univ.filter fun j => k ≤ j) = {k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj => le_antisymm (hh' j) hj, fun hj => hj ▸ le_rfl⟩
      rw [hf, Finset.sum_singleton, Finset.sum_singleton]
      exact hmain
  exact proposition6 M hM hmlrp ⟨a, t, hcdfp, ht, hta⟩

end

end LinearContractTheory
