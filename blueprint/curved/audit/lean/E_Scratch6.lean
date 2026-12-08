import CurvedContracts.Showcase

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts
open Filter Topology Asymptotics

namespace AuditE3

/-- Round 3: the fixed `prop_small_m_strict_b` is literally the statement proposed in round 2. -/
example : prop_small_m_strict_b =
    (∀ {m : ℕ} (x : Fin m → ℝ), (∀ j, 0 ≤ x j) → Function.Injective x →
      (4 ≤ m ∨ (m = 3 ∧ ∀ j, 0 < x j)) →
        curvedContractSet x ⊂
          {t | (∀ j, x j = 0 → t j = 0) ∧ (∀ j, 0 < x j → 0 < t j) ∧
            ∀ j j', x j < x j' → t j < t j'} ∪ {0}) := rfl

/-- Round 3: `mlrp_gap_upper` is literally the bound stated in round 2. -/
example : mlrp_gap_upper =
    (∀ {n m : ℕ} (M : Model (Fin n) (Fin m)), IsMLRPSetting M → 2 ≤ n →
      OPT M ≤ ((n : ℝ) - 1) * CUR M) := rfl

/-- The new claim refutes both `_ge3` variants and both originals (kernel-checked). -/
theorem refutations_of_mlrp_gap_upper (hb : mlrp_gap_upper) :
    ¬ port_theorem3_a_ge3 ∧ ¬ port_theorem7_a_ge3 ∧ ¬ port_theorem3_a ∧ ¬ port_theorem7_a := by
  refine ⟨?_, ?_, ?_, ?_⟩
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
  · intro h
    obtain ⟨M, hM, hpos, hle, -⟩ := h 2 (by norm_num) (1/2) (by norm_num)
    have := hb M hM le_rfl
    norm_num at hle this
    nlinarith
  · intro h
    obtain ⟨M, hM, hpos, hle, -⟩ := h 2 (by norm_num) (1/2) (by norm_num)
    have := hb M hM le_rfl
    norm_num at hle this
    nlinarith

/-- With the fix, the class of `prop_small_m_strict_b` is Prop 5(b)'s class on Prop 5(b)'s domain. -/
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

end AuditE3

#print axioms AuditE3.refutations_of_mlrp_gap_upper
