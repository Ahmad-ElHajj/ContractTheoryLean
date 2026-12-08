import CurvedContracts.Showcase

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts
open Filter Topology Asymptotics

namespace AuditE2

/-- Proposed fix of `prop_small_m_strict_b` (E1): positivity at positive rewards added. -/
def prop_small_m_strict_b_fixed : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
    (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) →
      curvedContractSet x ⊂
        {t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
          ∀ j j', x j < x j' → t j < t j'} ∪ {0}

/-- With the fix, the class is exactly the right-hand side of Prop 5(b) on its domain. -/
example (x : Fin 2 → ℝ) (h0 : 0 < x 0) (h1 : x 0 < x 1) :
    {t : Fin 2 → ℝ | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
        ∀ j j', x j < x j' → t j < t j'} = {t | 0 < t 0 ∧ t 0 < t 1} := by
  ext t
  constructor
  · rintro ⟨-, hp, hm⟩
    exact ⟨hp 0 h0, hm 0 1 h1⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j; fin_cases j
      · intro h; exact absurd h (ne_of_gt h0)
      · intro h; exact absurd h (ne_of_gt (h0.trans h1))
    · intro j _; fin_cases j
      · exact ht0
      · exact ht0.trans ht1
    · intro j j'; fin_cases j <;> fin_cases j'
      · intro h; exact absurd h (lt_irrefl _)
      · intro _; exact ht1
      · intro h; exact absurd h (not_lt.mpr h1.le)
      · intro h; exact absurd h (lt_irrefl _)

/-- The bound behind F9/F10, as a statement (not proved here): on an MLRP setting with strictly
increasing rewards and `n ≥ 2` actions, `OPT ≤ (n − 1) · CUR`. -/
def mlrp_opt_le_pred_mul_cur : Prop :=
  ∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsMLRPSetting M → 2 ≤ n →
    OPT M ≤ ((n : ℝ) - 1) * CUR M

/-- `mlrp_opt_le_pred_mul_cur` refutes both `_ge3` variants (kernel-checked implication). -/
theorem not_ge3_of_bound (hb : mlrp_opt_le_pred_mul_cur) :
    ¬ port_theorem3_a_ge3 ∧ ¬ port_theorem7_a_ge3 := by
  constructor
  · intro h
    obtain ⟨M, hM, hpos, hle, -⟩ := h 3 le_rfl (1/2) (by norm_num)
    have := hb M hM (by norm_num)
    norm_num at hle this
    nlinarith
  · intro h
    obtain ⟨M, hM, hpos, hle, -⟩ := h 3 le_rfl (1/2) (by norm_num)
    have := hb M hM (by norm_num)
    norm_num at hle this
    nlinarith

end AuditE2

#print axioms AuditE2.not_ge3_of_bound
