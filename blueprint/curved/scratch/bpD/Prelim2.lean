import CurvedContracts
import LinearContractTheory

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts

namespace BpD2

variable {A O : Type*} [Fintype O] {M : Model A O}

theorem payment_curvedWage (α lam : ℝ) (a : A) :
    M.payment (curvedWage M α lam) a = α * expTransfer M lam a :=
  payment_linearWage (transformedModel M lam) α a

theorem agentUtility_curvedWage (α lam : ℝ) (a : A) :
    M.agentUtility (curvedWage M α lam) a = α * expTransfer M lam a - M.cost a := by
  rw [Model.agentUtility, payment_curvedWage]

theorem expTransfer_le_of_bestResponse_curvedWage {lam α α' : ℝ} (hαα' : α < α') {a a' : A}
    (ha : M.BestResponse (curvedWage M α lam) a) (ha' : M.BestResponse (curvedWage M α' lam) a') :
    expTransfer M lam a ≤ expTransfer M lam a' :=
  expReward_le_of_bestResponse_linearWage (M := transformedModel M lam) hαα' ha ha'

theorem limitedLiability_curvedWage (hr : ∀ j, 0 ≤ M.reward j) {α : ℝ} (hα : 0 ≤ α) (lam : ℝ) :
    Model.LimitedLiability (curvedWage M α lam) := fun j =>
  mul_nonneg hα (DefinitionTests.curvedTransform_nonneg (hr j))

/-! `minShareCurved` API (mirrors Prelims `minShare_*`). -/

theorem minShareCurved_nonneg (lam : ℝ) (a : A) : 0 ≤ minShareCurved M lam a :=
  Real.sInf_nonneg fun _ hβ => hβ.1.1

theorem minShareCurved_le {lam α : ℝ} {a : A} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ha : Implements M (curvedWage M α lam) a) : minShareCurved M lam a ≤ α :=
  csInf_le ⟨0, fun _ hβ => hβ.1.1⟩ ⟨hα, ha⟩

theorem le_minShareCurved {lam : ℝ} {a : A} (ha : a ∈ curvedImpl M lam) {β : ℝ}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, Implements M (curvedWage M α lam) a → β ≤ α) :
    β ≤ minShareCurved M lam a := by
  obtain ⟨α, hα, hαa⟩ := ha
  exact le_csInf ⟨α, hα, hαa⟩ fun γ hγ => h γ hγ.1 hγ.2

theorem exists_lt_of_minShareCurved_lt {lam : ℝ} {a : A} (ha : a ∈ curvedImpl M lam) {β : ℝ}
    (h : minShareCurved M lam a < β) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, Implements M (curvedWage M α lam) a ∧ α < β := by
  obtain ⟨α, hα, hαa⟩ := ha
  have hne : ({α ∈ Set.Icc (0 : ℝ) 1 | Implements M (curvedWage M α lam) a}).Nonempty :=
    ⟨α, hα, hαa⟩
  obtain ⟨γ, ⟨hγ, hγa⟩, hγβ⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨γ, hγ, hγa, hγβ⟩

/-- **Cor 3, step i ≥ 1** (self-contained; replaces Stage B's use of `corollary1`). -/
theorem minShareCurved_succ [Finite A] (hM : IsSetting M) {lam : ℝ} {e : ℕ → A}
    (he : IsCurvedImplEnum M lam e) {j : ℕ} (hj : j + 1 < Ncurved M lam) :
    minShareCurved M lam (e (j + 1)) = indiffShareCurved M lam (e j) (e (j + 1)) := by
  set a := e j
  set b := e (j + 1)
  have hjN : j < Ncurved M lam := Nat.lt_of_succ_lt hj
  have haI : a ∈ curvedImpl M lam := he.2 ▸ ⟨j, hjN, rfl⟩
  have hbI : b ∈ curvedImpl M lam := he.2 ▸ ⟨j + 1, hj, rfl⟩
  have hΦ : expTransfer M lam a < expTransfer M lam b := he.1 hjN hj (Nat.lt_succ_self j)
  have hd : 0 < expTransfer M lam b - expTransfer M lam a := sub_pos.2 hΦ
  set s := indiffShareCurved M lam a b with hs
  have hs' : s = (M.cost b - M.cost a) / (expTransfer M lam b - expTransfer M lam a) := rfl
  -- a best response of `a` at `α` forces `α ≤ s`; of `b` forces `s ≤ α`
  have hbr_a : ∀ α, M.BestResponse (curvedWage M α lam) a → α ≤ s := fun α h => by
    have := h b
    rw [agentUtility_curvedWage, agentUtility_curvedWage] at this
    rw [hs', le_div_iff₀ hd]; linarith
  have hbr_b : ∀ α, M.BestResponse (curvedWage M α lam) b → s ≤ α := fun α h => by
    have := h a
    rw [agentUtility_curvedWage, agentUtility_curvedWage] at this
    rw [hs', div_le_iff₀ hd]; linarith
  refine le_antisymm ?_ (le_minShareCurved hbI fun α _ h => hbr_b α h.1.1)
  have hma : minShareCurved M lam a ≤ s := by
    obtain ⟨α, hα, hαa⟩ := haI
    exact (minShareCurved_le hα hαa).trans (hbr_a α hαa.1.1)
  refine le_of_forall_lt_imp_le_of_dense fun β hβ => ?_
  by_contra hsβ
  push Not at hsβ
  have hβ0 : 0 ≤ β := (minShareCurved_nonneg lam a).trans (hma.trans hsβ.le)
  have hβ1 : β ≤ 1 := by
    obtain ⟨α, hα, hαb⟩ := hbI
    exact (hβ.trans_le (minShareCurved_le hα hαb)).le.trans hα.2
  obtain ⟨y, hy⟩ := exists_implements hM.hasZeroCostAction
    (limitedLiability_curvedWage hM.1 hβ0 lam)
  have hyI : y ∈ curvedImpl M lam := ⟨β, ⟨hβ0, hβ1⟩, hy⟩
  obtain ⟨αa, -, hαa, hαaβ⟩ := exists_lt_of_minShareCurved_lt haI (hma.trans_lt hsβ)
  obtain ⟨αb, hαb, hαbI⟩ := hbI
  have hβαb : β < αb := hβ.trans_le (minShareCurved_le hαb hαbI)
  have h1 := expTransfer_le_of_bestResponse_curvedWage hαaβ hαa.1.1 hy.1.1
  have h2 := expTransfer_le_of_bestResponse_curvedWage hβαb hy.1.1 hαbI.1.1
  obtain ⟨k, hk, rfl⟩ : ∃ k < Ncurved M lam, e k = y := by
    rw [← he.2] at hyI; obtain ⟨k, hk, h⟩ := hyI; exact ⟨k, hk, h⟩
  have hk1 : j ≤ k := (he.1.le_iff_le hjN hk).1 h1
  have hk2 : k ≤ j + 1 := (he.1.le_iff_le hk hj).1 h2
  rcases (show k = j ∨ k = j + 1 by omega) with rfl | rfl
  · exact absurd (hbr_a β hy.1.1) (not_le.2 hsβ)
  · exact absurd (minShareCurved_le ⟨hβ0, hβ1⟩ hy) (not_le.2 hβ)

end BpD2
