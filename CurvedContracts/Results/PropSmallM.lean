/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

/-!
# main.tex Prop 5: curved contracts with few outcomes (§2)

Source: main.tex §2, Proposition 5 (a)–(c) and its last sentence (two readings).
Blueprint: `blueprint/curved/PropSmallM.md`.
The claims and their verdicts are copied verbatim from `CurvedContracts/Showcase.lean`. The `def` of
a claim never changes; if the claim is refuted, its verdict's type becomes `¬ claim`.

Expected verdicts (from the Showcase's comments and tables):

* `prop_small_m_a`: not flagged (main.tex's claim).
* `prop_small_m_b`: not flagged (main.tex's claim).
* `prop_small_m_c`: not flagged (main.tex's claim).
* `prop_small_m_strict`: not flagged (main.tex's claim).
* `prop_small_m_strict_b`: not flagged (main.tex's claim).
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory
open Filter Topology Asymptotics

namespace CurvedContracts

/-- **main.tex Prop 5(a) (`m ≤ 3`).** With `m = 2` outcomes and `x_1 = 0 < x_2`: curved contracts
`=` linear contracts `= {t : t_1 = 0, t_2 ≥ 0}`, and `λ` is redundant (each curvature alone gives
the whole family). -/
def prop_small_m_a : Prop :=
  ∀ x : Fin 2 → ℝ, x 0 = 0 → 0 < x 1 →
    curvedContractSet x = linearContractSet x ∧
      linearContractSet x = {t | t 0 = 0 ∧ 0 ≤ t 1} ∧
      ∀ lam : ℝ,
        {t | ∃ α : ℝ, 0 ≤ α ∧ t = fun j => α * curvedTransform lam (x j)} = curvedContractSet x

theorem prop_small_m_a_verdict : prop_small_m_a := by
  sorry

/-- **main.tex Prop 5(b).** With `m = 2` and `0 < x_1 < x_2`: curved contracts
`= {t : 0 < t_1 < t_2} ∪ {0}`. -/
def prop_small_m_b : Prop :=
  ∀ x : Fin 2 → ℝ, 0 < x 0 → x 0 < x 1 →
    curvedContractSet x = {t | 0 < t 0 ∧ t 0 < t 1} ∪ {0}

theorem prop_small_m_b_verdict : prop_small_m_b := by
  sorry

/-- **main.tex Prop 5(c).** With `m = 3` and `0 = x_1 < x_2 < x_3`: curved contracts
`= {t : t_1 = 0 < t_2 < t_3} ∪ {0}`. -/
def prop_small_m_c : Prop :=
  ∀ x : Fin 3 → ℝ, x 0 = 0 → x 0 < x 1 → x 1 < x 2 →
    curvedContractSet x = {t | t 0 = 0 ∧ 0 < t 1 ∧ t 1 < t 2} ∪ {0}

theorem prop_small_m_c_verdict : prop_small_m_c := by
  sorry

/-- **main.tex Prop 5, last sentence (literal reading).** With distinct (nonnegative) rewards, for
`m ≥ 4` outcomes, or `m = 3` with `x_1 > 0` (all rewards positive), the curved family is a strict
subset of the monotone contracts.

**Two readings** are stated. This one compares with all monotone contracts
(`monotoneContractSet`: nonnegative and weakly monotone in the reward). It is trivially true, and
for every `m ≥ 2`: the constant contract `1` is monotone but not curved as soon as two rewards
differ, so the hypothesis on `m` does no work. The contextual reading, under which Prop 5(a)–(c)
are exactly the cases of equality, is `prop_small_m_strict_b`. -/
def prop_small_m_strict : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) → curvedContractSet x ⊂ monotoneContractSet x

theorem prop_small_m_strict_verdict : prop_small_m_strict := by
  sorry

/-- **main.tex Prop 5, last sentence (contextual reading).** With distinct (nonnegative) rewards,
for `m ≥ 4` outcomes, or `m = 3` with `x_1 > 0` (all rewards positive), the curved family is a
strict subset of the contracts that are **strictly** monotone in the reward, pay `0` at
reward `0` and a positive amount at every positive reward, together with the zero contract.

**Two readings** are stated; the literal one is `prop_small_m_strict`. This one follows the
context (auditor D, round 1): Prop 5 is titled "curved contracts are *everything* when `m ≤ 3`",
its parts (a)–(c) identify the curved family with exactly this class (`{t_1 = 0 < t_2 < t_3} ∪ {0}`
and so on), and the §9 summary says curved contracts "coincide with (strictly) monotone contracts
when `m ≤ 3` with a zero outcome". So "a strict subset" contrasts with those cases of equality.
The class requires a positive payment at every positive reward (audit round 2, auditors B, D, E):
without it, `(−1, 0, 1)` at `x = (1, 2, 3)` would witness the strict inclusion trivially, and
Prop 5(b) would not be a case of equality. With it, Prop 5(a)–(c) are exactly the equality
cases. -/
def prop_small_m_strict_b : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) →
      curvedContractSet x ⊂
        {t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
          ∀ j j', x j < x j' → t j < t j'} ∪ {0}

theorem prop_small_m_strict_b_verdict : prop_small_m_strict_b := by
  sorry

end CurvedContracts
