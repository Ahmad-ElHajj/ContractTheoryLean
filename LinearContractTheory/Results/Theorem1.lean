/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims
public import LinearContractTheory.Results.Lemma3
public import LinearContractTheory.Results.Observation5
public import LinearContractTheory.Results.LinearShareWlog

/-!
# DRT Theorem 1: robust optimality of linear contracts (§4)

Blueprint: `blueprint/Theorem1.md`.
The statements are identical to `optimalLinear_exists`, `theorem1` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- DRT §4, after Theorem 1: an optimal linear contract is well defined in an ambiguous
setting. -/
theorem optimalLinear_exists (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) :
    ∃ α, S.IsOptimalLinear α := by
  obtain ⟨F₀, hF₀⟩ := hS.2.2.2.1
  -- an optimal linear share under `F₀`, which attains `ALG`
  obtain ⟨-, α, hα, hALG⟩ :=
    linearShare_le_one_wlog (S.toModel F₀) (AmbiguousSetting.isSetting_toModel hS hF₀)
  refine ⟨α, hα.1, fun F hF β hβ => ?_⟩
  -- linear payoffs do not depend on the compatible distributions
  rw [AmbiguousSetting.payoff_linearContract_congr hF hF₀,
    AmbiguousSetting.payoff_linearContract_congr hF hF₀ α]
  calc payoff (S.toModel F₀) (S.linearContract β) ≤ ALG (S.toModel F₀) := payoff_le_ALG hβ
    _ = payoff (S.toModel F₀) (S.linearContract α) := hALG.symm

end

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]

/-- **DRT Theorem 1** (robust optimality). In every ambiguous setting, an optimal linear contract
has maximum worst-case payoff among all limited-liability contracts. -/
theorem theorem1 (S : AmbiguousSetting A O) (hS : S.IsAmbiguous) {α : ℝ} (hα : S.IsOptimalLinear α)
    (t : O → ℝ) (ht : Model.LimitedLiability t) :
    S.worstCase t ≤ S.worstCase (S.linearContract α) := by
  -- Lemma 3: some compatible `F` and affine contract do at least as well as `t` under `F`
  obtain ⟨F, hF, α₀, α₁, h₀, h₁, hle⟩ := lemma3 S hS t ht
  -- Observation 5 and optimality of `α` under `F`
  have hv : payoff (S.toModel F) t ≤ payoff (S.toModel F) (S.linearContract α) :=
    hle.trans ((observation5 (S.toModel F) (AmbiguousSetting.isSetting_toModel hS hF) h₀ h₁).trans
      (hα.2 F hF α₁ h₁))
  refine ((S.isGLB_worstCase hS t).1 ⟨F, hF, rfl⟩).trans (hv.trans ?_)
  -- the payoff of the linear contract `α` is the same under every compatible `G`
  refine (S.isGLB_worstCase hS (S.linearContract α)).2 ?_
  rintro _ ⟨G, hG, rfl⟩
  exact (AmbiguousSetting.payoff_linearContract_congr hF hG α).le

end

end LinearContractTheory
