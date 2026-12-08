/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition

/-!
# DRT Example 6: a setting without MLRP (App. B.1)

Blueprint: `blueprint/Example6.md`.
The statement is identical to `example6` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype O] [LinearOrder O]

/-- **Example 6** (no MLRP). The setting violates MLRP, although each distribution is the mixture
`F_i = (1/3) F_i¹ + (2/3) F_i²` of distributions with `F_2¹ / F_1¹` and `F_2² / F_1²`
increasing. -/
theorem example6 (M : Model (Fin 2) (Fin 3)) (hM : IsExample6 M) :
    ¬ MLRP M ∧
      (∀ o, (M.law 0).weights o = 1/3 * ![1, 0, 0] o + 2/3 * ![0, 1/2, 1/2] o) ∧
      (∀ o, (M.law 1).weights o = 1/3 * ![1, 0, 0] o + 2/3 * ![0, 1/4, 3/4] o) ∧
      LikelihoodRatioMonotone ![1, 0, 0] ![1, 0, 0] ∧
      LikelihoodRatioMonotone ![0, 1/4, 3/4] ![0, 1/2, 1/2] := by
  obtain ⟨-, h0, h1, hc0, hc1⟩ := hM
  refine ⟨fun h => ?_, fun o => ?_, fun o => ?_, fun j j' hjj' => ?_, fun j j' hjj' => ?_⟩
  · have := h 0 1 (by rw [hc0, hc1]; norm_num) 0 1 (by decide)
    rw [h0, h1, h0, h1] at this
    norm_num at this
  · rw [h0]; fin_cases o <;> norm_num
  · rw [h1]; fin_cases o <;> norm_num
  · fin_cases j <;> fin_cases j' <;> simp_all
  · fin_cases j <;> fin_cases j' <;> simp_all
    norm_num

end

end LinearContractTheory
