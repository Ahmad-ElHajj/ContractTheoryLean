/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Results.Theorem4

/-!
# DRT Theorem 5: the O(log C) bound in the range of costs (§5.3, App. F.3)

Blueprint: `blueprint/Theorem5.md`.
The statement is identical to `theorem5` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O] (M : Model A O)

/-- **DRT Theorem 5.** If every cost lies in `[1, C)`, linear contracts lose at most a factor
`4L = O(log C)`, even against the welfare of every action. (`L` counts the buckets of all
actions, as in DRT's statement; their proof only needs the buckets of `I_N`.) -/
theorem theorem5 [Fintype A] {C : ℝ} (hM : IsCostRangeSetting M C) :
    (∀ a, welfare M a ≤ 4 * costBuckets M * ALG M) ∧ OPT M ≤ 4 * costBuckets M * ALG M ∧
      costBuckets M ≤ ⌈Real.logb 2 C⌉₊ := by
  obtain ⟨hr, h1, h2, hc⟩ := hM
  have hL : costBuckets M = (Theorem4.bucketSet M.cost).ncard := rfl
  have hLle : costBuckets M ≤ ⌈Real.logb 2 C⌉₊ :=
    Theorem4.ncard_bucketSet_le fun a => (hc a).2
  have hALG : 0 ≤ ALG M := ALG_nonneg hr
  have hB : (0 : ℝ) ≤ 4 * costBuckets M * ALG M := by positivity
  obtain ⟨a₀, -⟩ := h2.exists
  have : Nonempty A := ⟨a₀⟩
  obtain ⟨e, he⟩ := Theorem4.exists_linImplEnum_of_injective (M := M) h1.1
  rcases Nat.eq_zero_or_pos (N M) with hN | hN
  · -- `I_N = ∅`: every welfare is negative, and `OPT = 0`
    have hneg : ∀ a, welfare M a ≤ 0 := by
      intro a
      by_contra! ha
      obtain ⟨a', ha'⟩ := exists_welfare_max M
      have := N_pos_of_mem (mem_linImpl_of_welfare_max ha' (ha.le.trans (ha' a)))
      omega
    refine ⟨fun a => (hneg a).trans hB, ?_, hLle⟩
    exact (OPT_le_max_of_welfare_le hneg).trans (by simpa using hB)
  · have hc1 : ∀ i, 1 ≤ M.cost (e i) := fun i => (hc _).1
    have hbucket : ∀ l j, l ≤ j → j < N M →
        Theorem4.bucketIdx (M.cost (e l)) = Theorem4.bucketIdx (M.cost (e j)) →
        (1 - chainShare M e l) * expReward M (e j) ≤ 4 * ALG M := by
      intro l j hlj hj hb
      exact Theorem4.chainShare_mul_le_four_ALG hr h1 h2 he hlj hj
        (zero_lt_one.trans_le (hc1 l))
        (Theorem4.lt_two_mul_of_mem_Ico (Theorem4.mem_Ico_bucketIdx (hc1 l))
          (hb ▸ Theorem4.mem_Ico_bucketIdx (hc1 j)))
    obtain ⟨hw, hopt⟩ := Theorem4.welfare_le_and_OPT_le_of_buckets hr h2 he hN
      (fun i => Theorem4.bucketIdx (M.cost (e i))) (by positivity) hbucket
      (Theorem4.bucketSet_finite fun a => (hc a).2)
      (fun i _ => ⟨e i, Theorem4.mem_Ico_bucketIdx (hc1 i)⟩)
    rw [hL]
    exact ⟨fun a => (hw a).trans_eq (by ring), hopt.trans_eq (by ring), hL ▸ hLle⟩

end

end LinearContractTheory
