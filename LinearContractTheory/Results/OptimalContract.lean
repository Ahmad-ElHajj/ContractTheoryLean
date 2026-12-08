/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Results.Lemma6

/-!
# DRT §2 and App. A.3: optimal contracts exist, with at most n − 1 positive payments

Blueprint: `blueprint/OptimalContract.md`.
The statements are identical to `optimalContract_exists`, `optimalContract_exists_sparse` in
`Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §2, "Optimal contracts and LPs": an optimal contract exists, and it can be taken to be a
minimum-payment contract (LP (11)) for the action it implements. -/
theorem optimalContract_exists (hM : IsSetting M) :
    ∃ a t, M.IsMinPay 0 t a ∧ Implements M t a ∧ IsOptimalContract M t := by
  obtain ⟨z, hz⟩ := hM.2.2.2
  obtain ⟨a, t, hmin, hsel, hmax⟩ := M.exists_optimal_contract_of_zero_cost hz
  have himpl : Implements M t a := ⟨hsel, hmin.1.2.2⟩
  refine ⟨a, t, hmin, himpl, hmin.1.1, ?_⟩
  -- The profit of `t` at `a` is the greatest payoff of a limited-liability contract.
  have hgreat : IsGreatest {payoff M v | (v : O → ℝ) (_ : Model.LimitedLiability v)}
      (M.profit t a) := by
    refine ⟨⟨t, hmin.1.1, payoff_eq himpl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj⟩ := exists_implements ⟨z, hz⟩ hv
    rw [payoff_eq hj]
    exact hmax j v hv hj.1.1
  rw [payoff_eq himpl, OPT, hgreat.csSup_eq]

end

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §2 and App. A.3: some optimal contract has at most `n − 1` positive payments. -/
theorem optimalContract_exists_sparse (hM : IsSetting M) :
    ∃ t, IsOptimalContract M t ∧ Set.ncard {o | 0 < t o} ≤ Fintype.card A - 1 := by
  obtain ⟨z, hz⟩ := hM.2.2.2
  obtain ⟨a, t, hmin, himpl, -, hopt⟩ := optimalContract_exists M hM
  obtain ⟨t', hmin', hcard⟩ := lemma6 M hM a ⟨t, hmin.1.1, hmin.1.2.1⟩
  refine ⟨t', ⟨hmin'.1.1, ?_⟩, hcard⟩
  -- Both are minimum-payment wages for `a`, so they pay the same at `a`.
  have hpay : M.payment t' a = M.payment t a :=
    le_antisymm (hmin'.2 t hmin.1.1 hmin.1.2.1 hmin.1.2.2)
      (hmin.2 t' hmin'.1.1 hmin'.1.2.1 hmin'.1.2.2)
  -- `t'` may implement some `b ≠ a`, but the tie-break makes `b` at least as good as `a`.
  obtain ⟨b, hb⟩ := exists_implements ⟨z, hz⟩ hmin'.1.1
  refine le_antisymm (isLUB_OPT.1 ⟨t', hmin'.1.1, rfl⟩) ?_
  rw [← hopt, payoff_eq himpl, payoff_eq hb]
  calc M.profit t a = M.profit t' a := by rw [Model.profit, Model.profit, hpay]
    _ ≤ M.profit t' b := hb.1.2 a hmin'.1.2.1

end

end LinearContractTheory
