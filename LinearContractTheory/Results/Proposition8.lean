/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Results.OptimalContract

/-!
# DRT Proposition 8: MLRP and increasing welfare give a top-only optimal contract (App. C)

Blueprint: `blueprint/Proposition8.md`.
The statement is identical to `proposition8` in `Showcase.lean`.

## Proof

Take an optimal contract `t` implementing `a`, with agent utility `u = U_t(a)`, and a top outcome
`k`. DRT move payment from the lowest paid outcome to the top one, an outcome at a time. We move
along the single straight path `(1 − θ) t + θ t'` to a contract `t'`, and replace the
intermediate value theorem by the first crossing parameter of the higher-cost actions
(`bestResponse_of_path`):

* increasing welfare forbids a higher-cost action from ever being a best response with agent
  utility `u` (it would give the principal more than `OPT`);
* so if `t'` keeps `U(a) = u` and keeps every lower-cost action at utility at most `u`, no
  higher-cost action can rise above `u` either.

Applied to `t' = t + μ 1_k` this shows that `F_a(k) > 0` (reachability and MLRP); applied to the
top-only contract `t' = (P_a(t) / F_a(k)) 1_k` (MLRP makes it cheaper for every lower-cost
action) it shows that `a` is a best response to `t'`, which is then optimal.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

section Helpers

variable {A O : Type*} [Fintype O]

/-- The expected payment of the contract paying `v` only at outcome `j`. -/
private theorem payment_single [DecidableEq O] (M : Model A O) (j : O) (v : ℝ) (a : A) :
    M.payment (Pi.single j v) a = (M.law a).weights j * v := by
  simp [Model.payment, expectedUtility, Pi.single_apply]

/-- Expected payments add up. -/
private theorem payment_add (M : Model A O) (t t' : O → ℝ) (b : A) :
    M.payment (t + t') b = M.payment t b + M.payment t' b := by
  simp only [Model.payment, expectedUtility, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The agent's utility along the segment from `t` to `t'` is affine. -/
private theorem agentUtility_mix (M : Model A O) (t t' : O → ℝ) (θ : ℝ) (b : A) :
    M.agentUtility (fun o => (1 - θ) * t o + θ * t' o) b =
      (1 - θ) * M.agentUtility t b + θ * M.agentUtility t' b := by
  have hpay : M.payment (fun o => (1 - θ) * t o + θ * t' o) b =
      (1 - θ) * M.payment t b + θ * M.payment t' b := by
    simp only [Model.payment, expectedUtility, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun o _ => by ring
  rw [Model.agentUtility, hpay, Model.agentUtility, Model.agentUtility]
  ring

/-- Under A1, distinct actions have distinct costs. -/
private theorem cost_injective {R c : A → ℝ} (h : NoDominatedActions R c) :
    Function.Injective c := by
  intro a b hab
  rcases lt_trichotomy (R a) (R b) with hR | hR | hR
  · exact absurd (h.2 a b hR) (by rw [hab]; exact lt_irrefl _)
  · exact h.1 hR
  · exact absurd (h.2 b a hR) (by rw [hab]; exact lt_irrefl _)

/-- The one-constraint dual certificate (see `Lemma7.weights_mul_payment_le`). -/
private theorem weights_mul_payment_le {M : Model A O} {t : O → ℝ}
    (ht : Model.LimitedLiability t) {a b : A} {k : O}
    (hk : ∀ j, (M.law a).weights j * (M.law b).weights k ≤
      (M.law a).weights k * (M.law b).weights j) :
    (M.law b).weights k * M.payment t a ≤ (M.law a).weights k * M.payment t b := by
  simp only [Model.payment, expectedUtility, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (M.law b).weights k * ((M.law a).weights j * t j)
      = ((M.law a).weights j * (M.law b).weights k) * t j := by ring
    _ ≤ ((M.law a).weights k * (M.law b).weights j) * t j :=
        mul_le_mul_of_nonneg_right (hk j) (ht j)
    _ = (M.law a).weights k * ((M.law b).weights j * t j) := by ring

/-- A best response bounds the payoff from below (under A3 and limited liability). -/
private theorem profit_le_payoff [Finite A] {M : Model A O} (hz : HasZeroCostAction M.cost)
    {t : O → ℝ} (ht : Model.LimitedLiability t) {b : A} (hb : M.BestResponse t b) :
    M.profit t b ≤ payoff M t := by
  obtain ⟨d, hd⟩ := exists_implements hz ht
  rw [payoff_eq hd]
  exact hd.1.2 b hb

variable [LinearOrder O]

omit [Fintype O] in
/-- MLR, compared with a top outcome `k`. -/
private theorem mul_le_of_isTop {f g : O → ℝ} (h : LikelihoodRatioMonotone f g) {k : O}
    (hk : IsTop k) (j : O) : f j * g k ≤ f k * g j := by
  rcases (hk j).lt_or_eq with hjk | rfl
  · exact h j k hjk
  · exact le_rfl

/-- Under MLR of `F` over `G`, if `G` reaches the top outcome then so does `F`. -/
private theorem weights_top_pos {F G : StdSimplex ℝ O}
    (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
    (hG : 0 < G.weights k) : 0 < F.weights k := by
  by_contra hF
  have hF0 : F.weights k = 0 := le_antisymm (not_lt.1 hF) (F.weights_nonneg k)
  have hall : ∀ j, F.weights j = 0 := by
    intro j
    have h1 := mul_le_of_isTop h hk j
    rw [hF0, zero_mul] at h1
    have h2 := F.weights_nonneg j
    by_contra hj
    have h3 : 0 < F.weights j := lt_of_le_of_ne h2 (Ne.symm hj)
    linarith [mul_pos h3 hG]
  have htot := F.total_of_fintype
  simp [hall] at htot

end Helpers

namespace Proposition8

variable {A O : Type*} [Fintype A] [Fintype O]

/-- **The path lemma.** Let `t` be optimal and implement `a`, and let welfare increase with cost.
If a limited-liability contract `t'` gives every action of cost at most `c_a` an agent utility of
at most `u = U_t(a)`, then it gives every action an agent utility of at most `u`.

Along the segment from `t` to `t'`, take the first parameter at which some higher-cost action
reaches `u`. There that action is a best response with utility `u`, which increasing welfare
forbids: it would give the principal more than `OPT`. -/
theorem agentUtility_le_of_path {M : Model A O} (hz : HasZeroCostAction M.cost)
    (hW : ∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a')
    {t : O → ℝ} {a : A} (ht : IsOptimalContract M t) (hta : Implements M t a)
    {t' : O → ℝ} (ht' : Model.LimitedLiability t')
    (hlow : ∀ b, ¬ M.cost a < M.cost b → M.agentUtility t' b ≤ M.agentUtility t a) (b : A) :
    M.agentUtility t' b ≤ M.agentUtility t a := by
  classical
  have hut : ∀ b, M.agentUtility t b ≤ M.agentUtility t a := hta.1.1
  -- A higher-cost best response always leaves the agent more than `U_t(a)`.
  have hnotie : ∀ s, Model.LimitedLiability s → ∀ b, M.cost a < M.cost b →
      M.BestResponse s b → M.agentUtility t a < M.agentUtility s b := by
    intro s hs b hb hbr
    have h1 : M.profit s b ≤ OPT M :=
      (profit_le_payoff hz hs hbr).trans (isLUB_OPT.1 ⟨s, hs, rfl⟩)
    have h2 : OPT M = M.profit t a := by rw [← ht.2, payoff_eq hta]
    have h3 := hW a b hb
    have e1 := M.profit_add_agentUtility s b
    have e2 := M.profit_add_agentUtility t a
    simp only [welfare, expReward] at h3
    linarith
  by_contra hcon
  rw [not_le] at hcon
  -- The higher-cost actions that end above `U_t(a)`, and their crossing parameters.
  set u := M.agentUtility t a with hu
  have hup : ∀ b, u < M.agentUtility t' b → M.cost a < M.cost b := fun b hb => by
    by_contra h
    exact absurd (hlow b h) (not_le.2 hb)
  have hD : ∀ b, u < M.agentUtility t' b → 0 < M.agentUtility t' b - M.agentUtility t b :=
    fun b hb => by linarith [hut b]
  set lam : A → ℝ := fun b =>
    (u - M.agentUtility t b) / (M.agentUtility t' b - M.agentUtility t b) with hlam
  obtain ⟨b₀, hb₀U, hb₀min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun b => u < M.agentUtility t' b) lam ⟨b, by simp [hcon]⟩
  have hb₀ : u < M.agentUtility t' b₀ := by simpa using hb₀U
  set θ := lam b₀ with hθ_def
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 (hut b₀)) (hD b₀ hb₀).le
  have hθ1 : θ ≤ 1 := (div_le_one (hD b₀ hb₀)).2 (by linarith)
  have hθD : θ * (M.agentUtility t' b₀ - M.agentUtility t b₀) = u - M.agentUtility t b₀ :=
    div_mul_cancel₀ _ (hD b₀ hb₀).ne'
  -- The contract at parameter `θ`.
  set s : O → ℝ := fun o => (1 - θ) * t o + θ * t' o with hs_def
  have hs : Model.LimitedLiability s := fun o =>
    add_nonneg (mul_nonneg (sub_nonneg.2 hθ1) (ht.1 o)) (mul_nonneg hθ0 (ht' o))
  have hsb₀ : M.agentUtility s b₀ = u := by
    rw [hs_def, agentUtility_mix]
    linarith
  have hbr : M.BestResponse s b₀ := by
    intro b'
    rw [hsb₀, hs_def, agentUtility_mix]
    by_cases hb' : u < M.agentUtility t' b'
    · -- `b'` crosses `u` no earlier than `θ`.
      have hle : θ ≤ lam b' := hb₀min b' (by simp [hb'])
      have h1 := mul_le_mul_of_nonneg_right hle (hD b' hb').le
      have h2 : lam b' * (M.agentUtility t' b' - M.agentUtility t b') =
          u - M.agentUtility t b' := div_mul_cancel₀ _ (hD b' hb').ne'
      linarith
    · -- `b'` stays below `u` at both ends.
      rw [not_lt] at hb'
      have h1 := mul_le_mul_of_nonneg_left (hut b') (sub_nonneg.2 hθ1)
      have h2 := mul_le_mul_of_nonneg_left hb' hθ0
      linarith
  have := hnotie s hs b₀ (hup b₀ hb₀) hbr
  rw [hsb₀] at this
  exact lt_irrefl _ this

end Proposition8

open Proposition8

section

variable {A O : Type*}
variable [Fintype A] [Fintype O]
variable [LinearOrder O] (M : Model A O)

/-- **Proposition 8.** Under MLRP, if welfare strictly increases with cost, there is an optimal
contract paying only for the highest outcome. -/
theorem proposition8 (hM : IsOrderedSetting M) (hmlrp : MLRP M)
    (hW : ∀ a a', M.cost a < M.cost a' → welfare M a < welfare M a') :
    ∃ t, IsOptimalContract M t ∧ PaysOnlyTop t := by
  obtain ⟨a, t, -, hta, ht⟩ := optimalContract_exists M hM.1
  obtain ⟨⟨-, hA1, -, z, hz⟩, -, hreach⟩ := hM
  have hzc : HasZeroCostAction M.cost := ⟨z, hz⟩
  have hinj := cost_injective hA1
  have hO : Nonempty O := (M.law a).nonempty
  obtain ⟨k, hk⟩ := Finite.exists_max (id : O → O)
  have hk' : IsTop k := hk
  have hut : ∀ b, M.agentUtility t b ≤ M.agentUtility t a := hta.1.1
  have hnotup : ∀ b, ¬ M.cost a < M.cost b → b = a ∨ M.cost b < M.cost a := fun b hb => by
    rcases (not_lt.1 hb).lt_or_eq with h | h
    · exact Or.inr h
    · exact Or.inl (hinj h)
  have hsingle : ∀ v, 0 ≤ v → Model.LimitedLiability (Pi.single k v) := fun v hv o => by
    by_cases ho : o = k
    · subst ho
      simp [hv]
    · simp [ho]
  -- Reachability: `a` puts positive mass on the top outcome.
  have hFa : 0 < (M.law a).weights k := by
    by_contra hneg
    have hFa0 : (M.law a).weights k = 0 :=
      le_antisymm (not_lt.1 hneg) ((M.law a).weights_nonneg k)
    -- Lower-cost actions miss the top outcome too (MLRP).
    have hlow0 : ∀ b, M.cost b < M.cost a → (M.law b).weights k = 0 := by
      intro b hb
      by_contra hne
      exact hneg (weights_top_pos (hmlrp b a hb) hk'
        (lt_of_le_of_ne ((M.law b).weights_nonneg k) (Ne.symm hne)))
    -- Some action `a'` reaches it; a bonus `μ` there lifts `a'` above `U_t(a)`.
    obtain ⟨a', ha'⟩ := hreach k
    set μ := (M.agentUtility t a - M.agentUtility t a' + 1) / (M.law a').weights k with hμ_def
    have hμ : 0 ≤ μ := div_nonneg (by linarith [hut a']) ha'.le
    have hUs : ∀ b, M.agentUtility (t + Pi.single k μ) b =
        M.agentUtility t b + (M.law b).weights k * μ := fun b => by
      rw [Model.agentUtility, payment_add, payment_single, Model.agentUtility]
      ring
    have hs : Model.LimitedLiability (t + Pi.single k μ) := fun o =>
      add_nonneg (ht.1 o) (hsingle μ hμ o)
    have hpath := agentUtility_le_of_path hzc hW ht hta hs (fun b hb => by
      rw [hUs]
      rcases hnotup b hb with rfl | hb'
      · rw [hFa0, zero_mul, add_zero]
      · rw [hlow0 b hb', zero_mul, add_zero]
        exact hut b) a'
    rw [hUs, hμ_def, mul_div_cancel₀ _ ha'.ne'] at hpath
    linarith
  -- The top-only contract with the same expected payment at `a`.
  set v := M.payment t a / (M.law a).weights k with hv_def
  have hv : 0 ≤ v := div_nonneg (M.payment_nonneg ht.1 a) hFa.le
  have hLL := hsingle v hv
  have hpa : M.payment (Pi.single k v) a = M.payment t a := by
    rw [payment_single, hv_def, mul_div_cancel₀ _ hFa.ne']
  have hUa : M.agentUtility (Pi.single k v) a = M.agentUtility t a := by
    rw [Model.agentUtility, Model.agentUtility, hpa]
  -- It is cheaper for every lower-cost action (MLRP), so `a` is a best response to it.
  have hlow : ∀ b, ¬ M.cost a < M.cost b →
      M.agentUtility (Pi.single k v) b ≤ M.agentUtility t a := by
    intro b hb
    rcases hnotup b hb with rfl | hb'
    · exact hUa.le
    · have h5 := weights_mul_payment_le ht.1 (mul_le_of_isTop (hmlrp b a hb') hk')
      have hpb : M.payment (Pi.single k v) b ≤ M.payment t b := by
        rw [payment_single, hv_def, mul_div_assoc', div_le_iff₀ hFa]
        linarith
      have := hut b
      simp only [Model.agentUtility] at this ⊢
      linarith
  have hBR : M.BestResponse (Pi.single k v) a := fun b => by
    rw [hUa]
    exact agentUtility_le_of_path hzc hW ht hta hLL hlow b
  refine ⟨Pi.single k v, ⟨hLL, le_antisymm (isLUB_OPT.1 ⟨_, hLL, rfl⟩) ?_⟩, fun o ho => ?_⟩
  · rw [← ht.2, payoff_eq hta]
    calc M.profit t a = M.profit (Pi.single k v) a := by rw [Model.profit, Model.profit, hpa]
      _ ≤ payoff M (Pi.single k v) := profit_le_payoff hzc hLL hBR
  · by_cases h : o = k
    · rw [h]
      exact hk'
    · exact absurd (by simp [h]) ho

end

end LinearContractTheory
