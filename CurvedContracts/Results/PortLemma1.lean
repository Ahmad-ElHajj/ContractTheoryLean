/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition
public import CurvedContracts.Prelims.Reduction
public import LinearContractTheory.Results.Lemma1
public import CurvedContracts.Results.PortLemma2

/-!
# Port of DRT Lemma 1

Source: DRT Lemma 1 (PORTING #12, group G1).
Blueprint: `blueprint/curved/PortLemma1.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `port_lemma1_a`: **false** (PORTING); witness in the `-- EXPECTED FALSE` comment.
* `port_lemma1_b`: true (PORTING).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

namespace PortLemma1

/-! ### Witness for the refutation of `port_lemma1_a`: main.tex Example 35 at `λ = log 3`

`PortLemma2.convexModel`: deterministic rewards `y = (1, 2, 3)`, costs `c = (0, 3/10, 3/2)`, so
`R = (1, 2, 3)` and welfare `(1, 17/10, 3/2)`. At `λ = log 3`, `Φ = (2, 8, 26)/log 3`, and the
agent's line at `α = s log 3` is `s (2, 8, 26) − c`. -/

open PortLemma2

theorem expTransfer_convexModel_log3 :
    expTransfer convexModel (Real.log 3) 0 = 2 / Real.log 3 ∧
      expTransfer convexModel (Real.log 3) 1 = 8 / Real.log 3 ∧
      expTransfer convexModel (Real.log 3) 2 = 26 / Real.log 3 := by
  obtain ⟨h1, h2, h3⟩ := PortLemma2.phi_log 3 (by norm_num) (by norm_num)
  simp only [expTransfer_convexModel]
  norm_num [h1, h2, h3]

/-- The agent's line at `α = s log 3`, `λ = log 3`. -/
theorem line_convexModel_log3 (s : ℝ) (b : Fin 3) :
    s * Real.log 3 * expTransfer convexModel (Real.log 3) b - convexModel.cost b =
      s * ![2, 8, 26] b - ![0, 3/10, 3/2] b := by
  obtain ⟨h0, h1, h2⟩ := expTransfer_convexModel_log3
  have hL : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  fin_cases b <;> simp [h0, h1, h2, cost_convexModel] <;> field_simp

end PortLemma1

-- EXPECTED FALSE: witness W (PORTING §4) at `λ = ln 2`: the envelope action is 0 at `α = 0` and
-- 1 at `α' = 1/2`, with welfare `1` then `1/2`.
/-- **Port of DRT Lemma 1 (fixed λ; welfare `R − c`).** (PORTING #12(a); orchestrator
decision 2.) Envelope of the agent's lines `α Φ_b(λ) − c_b` (ties to the highest slope). For
`0 ≤ α < α' ≤ 1`, if `a` is on the envelope at `α`, then some `a'` is on it at `α'`, and every such
`a'` is `a` or has `Φ_a(λ) < Φ_{a'}(λ)`, `c_a < c_{a'}` and `R_a − c_a ≤ R_{a'} − c_{a'}`
(welfare is revenue minus cost: it keeps `R`). -/
def port_lemma1_a : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α α' : ℝ, 0 ≤ α → α < α' → α' ≤ 1 → ∀ a : A,
      OnUpperEnvelope (expTransfer M lam) M.cost α a →
        (∃ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a') ∧
        ∀ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a' →
          a' = a ∨ (expTransfer M lam a < expTransfer M lam a' ∧ M.cost a < M.cost a' ∧
            welfare M a ≤ welfare M a')

theorem port_lemma1_a_verdict : ¬ port_lemma1_a := by
  -- Witness: main.tex Example 35 (`PortLemma2.convexModel`) at `λ = log 3`, `α = 3 log 3/50`,
  -- `α' = log 3/10`. Action 1 is the unique top line at `α` (lines `(0.12, 0.18, 0.06)`), action 2
  -- at `α'` (lines `(0.2, 0.5, 1.1)`), but welfare drops from `17/10` to `3/2`.
  intro h
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL2 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hl := PortLemma1.line_convexModel_log3
  have henv : OnUpperEnvelope (expTransfer PortLemma2.convexModel (Real.log 3))
      PortLemma2.convexModel.cost (3 / 50 * Real.log 3) 1 := by
    refine ⟨?_, fun b => ?_, fun b hb => ?_⟩
    · rw [hl]; norm_num
    · rw [hl, hl]; fin_cases b <;> norm_num
    · rw [hl, hl] at hb; fin_cases b <;> first | exact le_rfl | norm_num at hb
  have henv' : OnUpperEnvelope (expTransfer PortLemma2.convexModel (Real.log 3))
      PortLemma2.convexModel.cost (1 / 10 * Real.log 3) 2 := by
    refine ⟨?_, fun b => ?_, fun b hb => ?_⟩
    · rw [hl]; norm_num
    · rw [hl, hl]; fin_cases b <;> norm_num
    · rw [hl, hl] at hb; fin_cases b <;> first | exact le_rfl | norm_num at hb
  rcases (h PortLemma2.convexModel PortLemma2.isSetting_convexModel (Real.log 3)
      (3 / 50 * Real.log 3) (1 / 10 * Real.log 3) (by positivity) (by linarith) (by linarith) 1
      henv).2 2 henv' with h2 | ⟨-, -, hw⟩
  · exact absurd h2 (by decide)
  · simp only [welfare, PortLemma2.expReward_convexModel, PortLemma2.cost_convexModel] at hw
    norm_num at hw

/-- **Port of DRT Lemma 1 (fixed λ; welfare `Φ − c`).** (PORTING #12(b); orchestrator
decision 2.) As `port_lemma1_a`, with the welfare of `G_λ`, `Φ_a(λ) − c_a`, in the last
inequality. -/
def port_lemma1_b : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ∀ lam α α' : ℝ, 0 ≤ α → α < α' → α' ≤ 1 → ∀ a : A,
      OnUpperEnvelope (expTransfer M lam) M.cost α a →
        (∃ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a') ∧
        ∀ a', OnUpperEnvelope (expTransfer M lam) M.cost α' a' →
          a' = a ∨ (expTransfer M lam a < expTransfer M lam a' ∧ M.cost a < M.cost a' ∧
            expTransfer M lam a - M.cost a ≤ expTransfer M lam a' - M.cost a')

theorem port_lemma1_b_verdict : port_lemma1_b := by
  intro A O _ _ M hM lam α α' hα hαα' hα' a ha
  exact ⟨Lemma1.exists_onUpperEnvelope_of_le (expTransfer_nonneg M hM.1 lam) hαα'.le ha,
    fun _ ha' => onUpperEnvelope_lt_of_cost_injective hM.noDominatedActions.cost_injective
      hα hαα' hα' ha ha'⟩

end CurvedContracts
