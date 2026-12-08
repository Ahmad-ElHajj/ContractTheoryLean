/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import CurvedContracts.Definition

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
  sorry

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
  sorry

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
  sorry

end CurvedContracts
