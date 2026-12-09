/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Theorem2
public import LinearContractTheory.Results.Theorem6

/-!
# Port of DRT Theorem 6

Source: DRT Thm 6 (PORTING #35, group G3; it strengthens the lower half of main.tex Thm 31(b),
`thm_gaps_b`, in `ThmGaps.lean`).
Blueprint: `blueprint/curved/PortTheorem6.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_theorem6`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **Port of DRT Thm 6 (sup over λ).** (PORTING #35; kept beside main.tex Thm 31(b),
`thm_gaps_b`, whose lower half it strengthens: MLRP and `4` outcomes.) For every `n` and `ε > 0`
there is an MLRP setting with `n` actions and `4` outcomes where curved contracts lose a factor of
at least `n − 1 − ε` (`0 < CUR` and `(n − 1 − ε) CUR ≤ OPT`). -/
def port_theorem6 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model (Fin n) (Fin 4), IsMLRPSetting M ∧ 0 < CUR M ∧ (n - 1 - ε) * CUR M ≤ OPT M

theorem port_theorem6_verdict : port_theorem6 := by
  intro n hn ε hε
  obtain ⟨M, hM, hMON, hle⟩ := theorem6 n hn ε hε
  have hr : ∀ j, 0 ≤ M.reward j := hM.1.1.1
  have hCM : CUR M ≤ MON M := CUR_le_MON M hr hM.2.1.monotone
  have hOPT : 0 < OPT M := hMON.trans_le (MON_le_OPT M)
  have hALG : 0 < ALG M := by
    have h2 := (theorem2 M hM.1.1).1
    by_contra h
    push Not at h
    have : (N M : ℝ) * ALG M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  refine ⟨M, hM, hALG.trans_le (ALG_le_CUR M), ?_⟩
  rcases le_or_gt ((n : ℝ) - 1 - ε) 0 with h | h
  · have hC0 : 0 ≤ CUR M := CUR_nonneg M hr
    have : ((n : ℝ) - 1 - ε) * CUR M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hC0
    linarith
  · exact (mul_le_mul_of_nonneg_left hCM h.le).trans hle

end CurvedContracts
