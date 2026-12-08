/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Cor 28: two actions with MLRP (§6)

Source: main.tex §6, Corollary 28; with the companions `cor_two_value` and `cor_two_strict` (fix
pass 2, not in main.tex).
Blueprint: `blueprint/curved/CorTwo.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `cor_two`: **suspect**, the non-attainment conjunct only: probably false (see the `-- SUSPECT`
  comment).
* `cor_two_value`: true (companion/variant table; auditors' analysis).
* `cor_two_strict`: true (companion/variant table; auditors' analysis).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

-- SUSPECT (the non-attainment conjunct only): false when implementing action 1 is also optimal
-- (a tie `R_1 = R_2 − c_2/(1 − F_{1m}/F_{2m})`, compatible with a non-constant likelihood ratio):
-- then the curved contract `α = 0` implements action 1 with payoff `R_1 = OPT = CUR`.
/-- **main.tex Cor 28 (two actions with MLRP: curved contracts are asymptotically optimal).** Let
`n = 2`, `c_1 = 0 < c_2`, with MLRP. Then `U_2(λ) = R_2 − c_2/(1 − ρ_{12}(λ))` is non-decreasing
in `λ` and converges, as `λ → ∞`, to `R_2 − c_2/(1 − F_{1m}/F_{2m})`, the utility of the optimal
unrestricted contract implementing action 2. Hence `CUR = OPT`. Unless the likelihood ratio
`F_{1j}/F_{2j}` is constant over the positive-reward outcomes, `U_2` is strictly increasing and,
when implementing action 2 is optimal, no optimal curved contract exists: the supremum is only
approached as `λ → ∞`.

"MLRP" is TP₂ with outcomes sorted by increasing reward. `F_{2m} > 0` is assumed (main.tex divides
by it). "Constant likelihood ratio" is stated cross-multiplied. "Implementing action 2 is optimal"
is: some optimal contract implements action 2 (as in DRT Prop 5). -/
def cor_two : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      (∀ lam : ℝ, curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1)) ∧
      Monotone (fun lam => curvedUtility M lam 1) ∧
      Tendsto (fun lam => curvedUtility M lam 1) atTop
        (𝓝 (expReward M 1 - M.cost 1 /
          (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) ∧
      (∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
        M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      CUR M = OPT M ∧
      (¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        StrictMono (fun lam => curvedUtility M lam 1) ∧
        ((∃ t, IsOptimalContract M t ∧ Implements M t 1) →
          (¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M) ∧
            Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))))

theorem cor_two_verdict : cor_two := by
  sorry

/-- **Companion (repaired variant) of `cor_two`; not in main.tex.** All of `cor_two` except its
non-attainment conjunct: the formula for `U_2`, `U_2` non-decreasing, its limit as `λ → ∞`, the
min-pay value, `CUR = OPT`, strict monotonicity of `U_2` unless the likelihood ratio is constant,
and (when implementing action 2 is optimal) `CURat λ → CUR`. It isolates the conjuncts not
touched by the counterexample of auditors B, D and E (round 1, F7/F8): a tie
`R_1 = R_2 − c_2/(1 − F_{1m}/F_{2m})`, e.g. `x = (0, 1, 2)`, `F_1 = (1/2, 1/4, 1/4)`,
`F_2 = (1/4, 1/4, 1/2)`, `c = (0, 1/4)`, where `α = 0` attains `CUR`. The non-attainment conjunct
under strict optimality is `cor_two_strict`. (Auditor D, S2: the refutations of
`port_theorem3_a`/`port_theorem7_a` at `n = 2` can use this `CUR = OPT`.) -/
def cor_two_value : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      (∀ lam : ℝ, curvedUtility M lam 1 = expReward M 1 - M.cost 1 / (1 - transferRatio M lam 0 1)) ∧
      Monotone (fun lam => curvedUtility M lam 1) ∧
      Tendsto (fun lam => curvedUtility M lam 1) atTop
        (𝓝 (expReward M 1 - M.cost 1 /
          (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m)))) ∧
      (∃ t : Fin (m + 1) → ℝ, M.IsMinPay 0 t 1 ∧ M.payment t 1 =
        M.cost 1 / (1 - (M.law 0).weights (Fin.last m) / (M.law 1).weights (Fin.last m))) ∧
      CUR M = OPT M ∧
      (¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        StrictMono (fun lam => curvedUtility M lam 1) ∧
        ((∃ t, IsOptimalContract M t ∧ Implements M t 1) →
          Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))))

theorem cor_two_value_verdict : cor_two_value := by
  sorry

/-- **Companion (repaired variant) of `cor_two`; not in main.tex.** The non-attainment conjunct of
`cor_two` (with its "the supremum is only approached as `λ → ∞`"), under **strict** optimality of
implementing action 2: `R_1 < OPT`. Since action 1 (index `0`, cost `0`) earns at most `R_1` under
any contract, `R_1 < OPT` says exactly that every optimal contract implements action 2 and none
implements action 1; it is the reading of "implementing action 2 is optimal" that excludes the
tie of the counterexample of auditors B, D and E (round 1, F7/F8; see `cor_two_value`). The other
hypotheses are those of `cor_two`. -/
def cor_two_strict : Prop :=
  ∀ {m : ℕ} (M : Model (Fin 2) (Fin (m + 1))), IsSetting M → StrictMono M.reward → IsTP2 M →
    M.cost 0 = 0 → 0 < M.cost 1 → 0 < (M.law 1).weights (Fin.last m) →
      ¬ (∀ j j' : Fin (m + 1), 0 < M.reward j → 0 < M.reward j' →
          (M.law 0).weights j * (M.law 1).weights j' =
            (M.law 0).weights j' * (M.law 1).weights j) →
        expReward M 0 < OPT M →
          (¬ ∃ α lam : ℝ, 0 ≤ α ∧ payoff M (curvedWage M α lam) = CUR M) ∧
            Tendsto (fun lam => CURat M lam) atTop (𝓝 (CUR M))

theorem cor_two_strict_verdict : cor_two_strict := by
  sorry

end CurvedContracts
