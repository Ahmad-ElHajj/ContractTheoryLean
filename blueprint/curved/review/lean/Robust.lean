import CurvedContracts.Results.PropLimits
import CurvedContracts.Results.PortLemma2
open CurvedContracts LinearContractTheory

/-! Reviewer scratch: robustness of two refutations (not part of the project). -/

theorem maxReward_01 : maxReward (![0, 1] : Fin 2 → ℝ) = 1 := by
  unfold maxReward
  refine le_antisymm (ciSup_le fun j => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp))
  fin_cases j <;> simp

/-- Non-degenerate witness against `prop_limits_not_closed`: `x = (0, 1)` (main.tex Prop 5(a)'s
case), `β = 1`: both limit contracts are the linear contract `α = 1`. -/
theorem notClosed_fails_on_01 :
    (fun j : Fin 2 => if (![0, 1] : Fin 2 → ℝ) j = maxReward ![0, 1] then (1 : ℝ) else 0) ∈
        curvedContractSet (![0, 1] : Fin 2 → ℝ) ∧
      (fun j : Fin 2 => if 0 < (![0, 1] : Fin 2 → ℝ) j then (1 : ℝ) else 0) ∈
        curvedContractSet (![0, 1] : Fin 2 → ℝ) := by
  refine ⟨⟨1, 0, zero_le_one, ?_⟩, ⟨1, 0, zero_le_one, ?_⟩⟩
  · funext j
    fin_cases j <;> simp [maxReward_01, curvedTransform]
  · funext j
    fin_cases j <;> simp [curvedTransform]

example : ¬ prop_limits_not_closed := fun h =>
  (h (O := Fin 2) ![0, 1] (fun j => by fin_cases j <;> simp) 1 one_pos).1 notClosed_fails_on_01.1

/-- `port_lemma2` also fails with DRT's literal tie-break "highest `R`" in place of "highest
slope": at Example 35, `(log 4/40, log 4)`, action `1` is implemented but action `2` ties it and
has the larger expected reward. -/
example :
    Implements PortLemma2.convexModel
        (curvedWage PortLemma2.convexModel (Real.log 4 / 40) (Real.log 4)) 1 ∧
      ¬ ∀ b, Real.log 4 / 40 * expTransfer PortLemma2.convexModel (Real.log 4) b -
            PortLemma2.convexModel.cost b =
          Real.log 4 / 40 * expTransfer PortLemma2.convexModel (Real.log 4) 1 -
            PortLemma2.convexModel.cost 1 →
        expReward PortLemma2.convexModel b ≤ expReward PortLemma2.convexModel 1 := by
  refine ⟨PortLemma2.implements_convexModel_log4, fun h => ?_⟩
  have := h 2 (by
    rw [PortLemma2.agentLine_convexModel_log4, PortLemma2.agentLine_convexModel_log4])
  rw [PortLemma2.expReward_convexModel, PortLemma2.expReward_convexModel] at this
  norm_num at this

#print axioms notClosed_fails_on_01
