/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Thm 31: gaps between linear, curved and optimal contracts (§7)

Source: main.tex §7, Theorem 31: main chain and (a)–(c).
Blueprint: `blueprint/curved/ThmGaps.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `thm_gaps`: not flagged (main.tex's claim).
* `thm_gaps_a`: not flagged (main.tex's claim).
* `thm_gaps_b`: not flagged (main.tex's claim).
* `thm_gaps_c`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Thm 31 (gaps), main chain.** For every instance with `n` actions,
`LIN ≤ CUR ≤ OPT ≤ W ≤ n · LIN`. -/
def thm_gaps : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    ALG M ≤ CUR M ∧ CUR M ≤ OPT M ∧ OPT M ≤ maxWelfare M ∧
      maxWelfare M ≤ Fintype.card A * ALG M

theorem thm_gaps_verdict : thm_gaps := by
  sorry

/-- **main.tex Thm 31(a) (curved versus linear is tight).** For every `n` and `δ > 0` there is an
instance with `CUR ≥ (n − δ) · LIN`. As in Stage B, a ratio claim is stated with `0 < LIN`
(otherwise any instance with `LIN = 0` satisfies it). -/
def thm_gaps_a : Prop :=
  ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ →
    ∃ (m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧ 0 < ALG M ∧ (n - δ) * ALG M ≤ CUR M

theorem thm_gaps_a_verdict : thm_gaps_a := by
  sorry

/-- **main.tex Thm 31(b) (curved versus optimal).** `sup OPT/CUR ≤ n`; and, since curved contracts
are monotone (`CUR ≤ MON`), the worst case is at least that of monotone contracts, which by DRT
approaches `n − 1`: for every `n` and `ε > 0` some instance has `OPT ≥ (n − 1 − ε) CUR`. -/
def thm_gaps_b : Prop :=
  (∀ {A O : Type} [Fintype A] [Fintype O] (M : Model A O), IsSetting M →
    OPT M ≤ Fintype.card A * CUR M) ∧
  (∀ {A O : Type} [Fintype A] [Fintype O] [LinearOrder O] (M : Model A O), IsSetting M →
    Monotone M.reward → CUR M ≤ MON M) ∧
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (M : Model (Fin n) (Fin m)), IsSetting M ∧ 0 < CUR M ∧
      (n - 1 - ε) * CUR M ≤ OPT M

theorem thm_gaps_b_verdict : thm_gaps_b := by
  sorry

/-- **main.tex Thm 31(c) (no universal curvature).** For every fixed `λ ≠ 0` and every `K` there is
a two-action instance on which the best contract of curvature `λ` earns less than `LIN/K`.
(`0 < K` is assumed: for `K ≤ 0` the bound `LIN/K ≤ 0` cannot be beaten, and `K = 0` is a junk
division.) -/
def thm_gaps_c : Prop :=
  ∀ lam : ℝ, lam ≠ 0 → ∀ K : ℝ, 0 < K →
    ∃ (m : ℕ) (M : Model (Fin 2) (Fin m)), IsSetting M ∧ CURat M lam < ALG M / K

theorem thm_gaps_c_verdict : thm_gaps_c := by
  sorry

end CurvedContracts
