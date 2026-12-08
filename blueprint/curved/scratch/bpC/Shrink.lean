import CurvedContracts
import LinearContractTheory

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts CurvedContracts.DefinitionTests
open Filter Topology

namespace BpC

theorem agentUtility_shrink {A O : Type*} [Fintype O] (M : Model A O) (t : O → ℝ) (ε : ℝ)
    (a : A) :
    M.agentUtility ((1 - ε) • t + ε • M.reward) a = M.agentUtility t a + ε * M.profit t a := by
  simp only [Model.agentUtility, Model.profit, payment_add, payment_smul]; ring

theorem profit_shrink {A O : Type*} [Fintype O] (M : Model A O) (t : O → ℝ) (ε : ℝ) (a : A) :
    M.profit ((1 - ε) • t + ε • M.reward) a = (1 - ε) * M.profit t a := by
  simp only [Model.profit, payment_add, payment_smul]; ring

/-- The action implemented by `t` stays a best response when `t` is shrunk towards `x`. -/
theorem eventually_bestResponse_shrink {A O : Type*} [Fintype A] [Fintype O] (M : Model A O)
    {t : O → ℝ} {i : A} (hi : Implements M t i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), M.BestResponse ((1 - ε) • t + ε • M.reward) i := by
  simp only [Model.BestResponse]
  refine Filter.eventually_all.2 fun j => ?_
  simp only [agentUtility_shrink]
  rcases (hi.1.1 j).lt_or_eq with hlt | heq
  · have hc : Continuous fun ε : ℝ =>
        (M.agentUtility t i + ε * M.profit t i) - (M.agentUtility t j + ε * M.profit t j) := by
      fun_prop
    have h0 : 0 < (M.agentUtility t i + 0 * M.profit t i) -
        (M.agentUtility t j + 0 * M.profit t j) := by simpa using hlt
    have := (hc.tendsto 0).eventually (lt_mem_nhds h0)
    exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds this).mono fun ε hε => by linarith
  · have hpj : M.profit t j ≤ M.profit t i := hi.1.2 j fun k => (hi.1.1 k).trans heq.ge
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    nlinarith [mul_le_mul_of_nonneg_left hpj hε.le]

/-- If every contract shrunk from `t` towards `x` is curved, `payoff t ≤ CUR`. -/
theorem payoff_le_CUR_of_shrink {A O : Type*} [Fintype A] [Fintype O] (M : Model A O)
    (hM : IsSetting M) {t : O → ℝ} (ht : Model.LimitedLiability t)
    (hcur : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ α lam : ℝ, 0 ≤ α ∧
      (1 - ε) • t + ε • M.reward = curvedWage M α lam) :
    payoff M t ≤ CUR M := by
  obtain ⟨i, hi⟩ := exists_implements hM.2.2.2 ht
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - ε) * M.profit t i ≤ CUR M := by
    filter_upwards [eventually_bestResponse_shrink M hi,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hbr hε
    obtain ⟨α, lam, hα, heq⟩ := hcur ε hε
    have hLL : Model.LimitedLiability ((1 - ε) • t + ε • M.reward) := fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := ht j
      have := hM.1 j
      nlinarith [hε.1, hε.2]
    have h1 := profit_le_payoff hM.2.2.2 hLL hbr
    rw [profit_shrink] at h1
    rw [heq] at h1
    exact h1.trans (payoff_le_CUR M lam hα)
  have hlim : Tendsto (fun ε : ℝ => (1 - ε) * M.profit t i) (𝓝[>] 0) (𝓝 (M.profit t i)) := by
    have : Tendsto (fun ε : ℝ => (1 - ε) * M.profit t i) (𝓝 0) (𝓝 ((1 - 0) * M.profit t i)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [payoff_eq hi]
  exact le_of_tendsto hlim hev

end BpC
