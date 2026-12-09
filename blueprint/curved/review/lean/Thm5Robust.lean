import CurvedContracts.Results.PortTheorem5
open Domains.Economics.HiddenAction LinearContractTheory CurvedContracts PortTheorem5

/-- On S′ at `λ = ln 2`, the share `α = 8 ln 2/65535` makes action `0` a best response with
participation exactly binding (`α Φ_0 = c_0 = 1`), so it is an accepted contract with profit
`R_0 − 1 = 1`. Hence `1 ≤ CURat` holds through a non-refused contract: the refutation of
`port_theorem5_a` does not use the refusal value. -/
theorem one_le_CURat_Sp_accepted :
    Sp.BestResponse (curvedWage Sp (8 * Real.log 2 / 65535) (Real.log 2)) 0 ∧
    Sp.Participates 0 (curvedWage Sp (8 * Real.log 2 / 65535) (Real.log 2)) 0 ∧
    (1 : ℝ) ≤ CURat Sp (Real.log 2) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h0, h1⟩ := expTransfer_Sp
  have hbr : Sp.BestResponse (curvedWage Sp (8 * Real.log 2 / 65535) (Real.log 2)) 0 := by
    intro j
    rw [agentUtility_curvedWage, agentUtility_curvedWage]
    fin_cases j
    · exact le_rfl
    · simp only [Fin.mk_one, h0, h1, Sp_cost]
      simp
      field_simp
      norm_num
  have hp : Sp.Participates 0 (curvedWage Sp (8 * Real.log 2 / 65535) (Real.log 2)) 0 := by
    show 0 ≤ _
    rw [agentUtility_curvedWage, h0, Sp_cost]
    simp
    field_simp
    norm_num
  refine ⟨hbr, hp, ?_⟩
  have h := profit_le_payoff_of_bestResponse_participates hbr hp
  have h2 := payoff_le_CURat Sp (Real.log 2) (show (0 : ℝ) ≤ 8 * Real.log 2 / 65535 by positivity)
  rw [profit_curvedWage, expReward_Sp, h0] at h
  have e : (![2, 12] : Fin 2 → ℝ) 0 - 8 * Real.log 2 / 65535 * (65535 / 8 / Real.log 2) = 1 := by
    simp; field_simp; norm_num
  linarith
