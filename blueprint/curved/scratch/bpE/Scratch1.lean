import CurvedContracts
import LinearContractTheory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts
open Filter Topology Asymptotics

namespace BpE

#print CurvedContracts.port_corollary6_a
#print CurvedContracts.port_corollary7_a

/-- φ is "additive with a twist": `φ(x + y) = φ(x) + e^{λx} φ(y)`. -/
theorem curvedTransform_add (lam x y : ℝ) :
    curvedTransform lam (x + y) =
      curvedTransform lam x + Real.exp (lam * x) * curvedTransform lam y := by
  by_cases h : lam = 0
  · subst h; simp [curvedTransform]
  · simp only [curvedTransform, h, ↓reduceIte]
    rw [mul_add, Real.exp_add]
    field_simp
    ring

/-- Scaling: `φ_λ(k x) = k φ_{kλ}(x)`. -/
theorem curvedTransform_mul_left (lam : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    curvedTransform lam (k * x) = k * curvedTransform (k * lam) x := by
  by_cases h : lam = 0
  · subst h; simp [curvedTransform]
  · have hkl : k * lam ≠ 0 := mul_ne_zero hk h
    simp only [curvedTransform, h, hkl, ↓reduceIte]
    rw [show lam * (k * x) = k * lam * x by ring]
    field_simp

/-- `λ ↦ φ_λ(y)` is continuous at `λ = 0`. -/
theorem tendsto_curvedTransform_zero (y : ℝ) :
    Tendsto (fun l => curvedTransform l y) (𝓝 0) (𝓝 y) := by
  have hd : HasDerivAt (fun l : ℝ => Real.exp (l * y)) y 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const y).exp
    simpa using this
  have hs := hd.tendsto_slope_zero
  have h1 : Tendsto (fun l => curvedTransform l y) (𝓝[≠] 0) (𝓝 y) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl' : l ≠ 0 := hl
    simp only [curvedTransform, hl', ↓reduceIte, zero_add, zero_mul, Real.exp_zero, smul_eq_mul]
    field_simp
  have h0 : curvedTransform 0 y = y := by simp [curvedTransform]
  rw [← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
  refine ⟨h1, ?_⟩
  rw [tendsto_pure_left]
  intro s hs'
  rw [h0]
  exact mem_of_mem_nhds hs'

/-- The scaled transfer `λ e^{−λ x_ℓ} Φ_b(λ)` tends to `F_{b,ℓ}` when `ℓ` is the unique top
outcome and `x_ℓ > 0`. -/
theorem tendsto_scaled_expTransfer {A O : Type*} [Fintype O] (M : Model A O) {ℓ : O}
    (hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ) (hℓpos : 0 < M.reward ℓ) (b : A) :
    Tendsto (fun l => l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b) atTop
      (𝓝 ((M.law b).weights ℓ)) := by
  classical
  have key : ∀ l : ℝ, 0 < l → l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b =
      ∑ j, (M.law b).weights j *
        (Real.exp (l * (M.reward j - M.reward ℓ)) - Real.exp (-(l * M.reward ℓ))) := by
    intro l hl
    simp only [expTransfer, Model.payment, expectedUtility, curvedTransform, hl.ne',
      ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show l * (M.reward j - M.reward ℓ) = l * M.reward j + -(l * M.reward ℓ) by ring,
      Real.exp_add]
    field_simp
  have hlim : Tendsto (fun l => ∑ j, (M.law b).weights j *
      (Real.exp (l * (M.reward j - M.reward ℓ)) - Real.exp (-(l * M.reward ℓ)))) atTop
      (𝓝 (∑ j, (M.law b).weights j * (if j = ℓ then 1 else 0))) := by
    refine tendsto_finsetSum _ fun j _ => (tendsto_const_nhds).mul ?_
    have h2 : Tendsto (fun l => Real.exp (-(l * M.reward ℓ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hℓpos))
    by_cases hj : j = ℓ
    · subst hj
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    · have hneg : M.reward j - M.reward ℓ < 0 := sub_neg.2 (hℓ j hj)
      have h1 : Tendsto (fun l => Real.exp (l * (M.reward j - M.reward ℓ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
      simpa [hj] using h1.sub h2
  have hsum : ∑ j, (M.law b).weights j * (if j = ℓ then (1 : ℝ) else 0) =
      (M.law b).weights ℓ := by simp
  rw [hsum] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (key l hl).symm


/-- **Top-limit approximation.** If `ℓ` is the unique top outcome (`x_ℓ > 0`), `a` puts more mass
on `ℓ` than every rival, and `V ≥ (c_a − c_b) F_{a,ℓ}/(F_{a,ℓ} − F_{b,ℓ})` for every rival `b`,
then for every `η > 0` some curved contract makes `a` a best response at expected payment `V + η`. -/
theorem exists_bestResponse_curvedWage_payment_eq {A O : Type*} [Finite A] [Fintype O]
    {M : Model A O} {a : A} {ℓ : O}
    (hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ) (hℓpos : 0 < M.reward ℓ)
    (hapos : 0 < (M.law a).weights ℓ)
    {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ b, b ≠ a → (M.cost a - M.cost b) * (M.law a).weights ℓ ≤
      V * ((M.law a).weights ℓ - (M.law b).weights ℓ))
    (hgap : ∀ b, b ≠ a → (M.law b).weights ℓ < (M.law a).weights ℓ)
    {η : ℝ} (hη : 0 < η) :
    ∃ α lam : ℝ, 0 < α ∧ M.BestResponse (curvedWage M α lam) a ∧
      α * expTransfer M lam a = V + η := by
  set ψ : A → ℝ → ℝ := fun b l => l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l b with hψ
  have hlim : ∀ b, Tendsto (ψ b) atTop (𝓝 ((M.law b).weights ℓ)) :=
    fun b => tendsto_scaled_expTransfer M hℓ hℓpos b
  -- eventually: `(c_a − c_b) ψ_a < (V + η)(ψ_a − ψ_b)` for every rival, and `ψ_a > 0`
  have hev : ∀ᶠ l in atTop, 0 < l ∧ 0 < ψ a l ∧ ∀ b, b ≠ a →
      (M.cost a - M.cost b) * ψ a l < (V + η) * (ψ a l - ψ b l) := by
    have h1 := (hlim a).eventually (lt_mem_nhds hapos)
    have h2 : ∀ᶠ l in atTop, ∀ b, b ≠ a →
        (M.cost a - M.cost b) * ψ a l < (V + η) * (ψ a l - ψ b l) := by
      rw [eventually_all]
      intro b
      by_cases hb : b = a
      · exact Eventually.of_forall fun _ h => absurd hb h
      · have hcont : Tendsto (fun l => (V + η) * (ψ a l - ψ b l) - (M.cost a - M.cost b) * ψ a l)
            atTop (𝓝 ((V + η) * ((M.law a).weights ℓ - (M.law b).weights ℓ) -
              (M.cost a - M.cost b) * (M.law a).weights ℓ)) :=
          ((tendsto_const_nhds.mul ((hlim a).sub (hlim b))).sub
            (tendsto_const_nhds.mul (hlim a)))
        have hpos : 0 < (V + η) * ((M.law a).weights ℓ - (M.law b).weights ℓ) -
            (M.cost a - M.cost b) * (M.law a).weights ℓ := by
          have := hV b hb
          have := hgap b hb
          nlinarith
        filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with l hl
        intro _
        linarith
    filter_upwards [eventually_gt_atTop 0, h1, h2] with l hl0 hl1 hl2
    exact ⟨hl0, hl1, hl2⟩
  obtain ⟨l, hl0, hψa, hl⟩ := hev.exists
  have hs : 0 < l * Real.exp (-(l * M.reward ℓ)) := mul_pos hl0 (Real.exp_pos _)
  have hΦa : 0 < expTransfer M l a := by
    have : ψ a l = l * Real.exp (-(l * M.reward ℓ)) * expTransfer M l a := rfl
    rw [this] at hψa
    exact pos_of_mul_pos_right hψa hs.le
  refine ⟨(V + η) / expTransfer M l a, l, div_pos (by linarith) hΦa, fun j => ?_, ?_⟩
  · rw [DefinitionTests.agentUtility_curvedWage, DefinitionTests.agentUtility_curvedWage]
    by_cases hj : j = a
    · rw [hj]
    · have h := hl j hj
      simp only [hψ] at h
      have h' : (M.cost a - M.cost j) * expTransfer M l a <
          (V + η) * (expTransfer M l a - expTransfer M l j) := by
        have e : ∀ u w : ℝ, l * Real.exp (-(l * M.reward ℓ)) * u -
            l * Real.exp (-(l * M.reward ℓ)) * w = l * Real.exp (-(l * M.reward ℓ)) * (u - w) :=
          fun u w => by ring
        rw [e] at h
        nlinarith
      have hpay : (V + η) / expTransfer M l a * expTransfer M l a = V + η := by field_simp
      have hj' : (V + η) / expTransfer M l a * expTransfer M l j ≤
          V + η - (M.cost a - M.cost j) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hΦa]
        nlinarith
      linarith
  · field_simp


/-- Under MLR of `F` over `G`, with `F` reaching the top outcome, `G` puts strictly less mass on
the top outcome unless the laws coincide. -/
theorem weights_top_lt {O : Type*} [Fintype O] [LinearOrder O] {F G : StdSimplex ℝ O}
    (h : LikelihoodRatioMonotone F.weights G.weights) {k : O} (hk : IsTop k)
    (hpos : 0 < F.weights k) (hne : ∃ j, F.weights j ≠ G.weights j) :
    G.weights k < F.weights k := by
  have hle : G.weights k ≤ F.weights k := by
    have hs : ∑ j, F.weights j * G.weights k ≤ ∑ j, F.weights k * G.weights j :=
      Finset.sum_le_sum fun j _ => Lemma7.mul_le_of_isTop h hk j
    rw [← Finset.sum_mul, ← Finset.mul_sum, F.total_of_fintype, G.total_of_fintype] at hs
    linarith
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨j, hj⟩ := hne
  exact hj (Lemma7.eq_of_weights_top_eq h hk hpos heq j)

theorem mlrp_gap_upper_proof : mlrp_gap_upper := by
  intro n m M hM hn
  obtain ⟨⟨⟨hr, hA1, hA2, hA3⟩, -, hreach⟩, hstrict, hmlrp⟩ := hM
  have hSet : IsSetting M := ⟨hr, hA1, hA2, hA3⟩
  obtain ⟨z, hz⟩ := hA3
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨top, htop⟩ := Finite.exists_max M.cost
  have hinj := hA1.cost_injective
  have hlt : ∀ b, b ≠ top → M.cost b < M.cost top := fun b hb =>
    lt_of_le_of_ne (htop b) fun h => hb (hinj h)
  have hRlt : ∀ b, b ≠ top → expReward M b < expReward M top := fun b hb =>
    (hA1.cost_lt_iff).1 (hlt b hb)
  have hALG0 : 0 ≤ ALG M := ALG_nonneg hr
  have hCUR0 : 0 ≤ CUR M := hALG0.trans (DefinitionTests.ALG_le_CUR M)
  have hn1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- Step 1: every `a ≠ top` has `welfare a ≤ (n − 1) ALG`, in the full setting.
  have step1 : ∀ a, a ≠ top → welfare M a ≤ ((n : ℝ) - 1) * ALG M := by
    intro a hat
    obtain ⟨e, he⟩ := exists_linImplEnum M hSet
    have hNle : N M ≤ n := by simpa using N_le_card M
    rcases Nat.lt_or_ge (N M) n with hN | hN
    · have h2 := theorem2_welfare M hSet a
      have hNr : (N M : ℝ) ≤ n - 1 := by
        have : N M + 1 ≤ n := hN
        have : ((N M + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right hNr hALG0)
    · have hNn : N M = n := le_antisymm hNle hN
      have huniv : linImpl M = Set.univ := by
        refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        exact hN
      obtain ⟨k, hk, rfl⟩ := he.exists_eq (huniv ▸ Set.mem_univ a)
      obtain ⟨j, hj, hjtop⟩ := he.exists_eq (huniv ▸ Set.mem_univ top)
      have hkj : k < j := (he.expReward_lt_iff hk hj).1 (hjtop ▸ hRlt _ hat)
      have h4 := lemma4 M hSet he hk
      have hsum : ∑ i ∈ Finset.range (k + 1), (1 - chainShare M e i) * expReward M (e i) ≤
          ∑ _i ∈ Finset.range (k + 1), ALG M :=
        Finset.sum_le_sum fun i hi =>
          Theorem4.chainShare_mul_le_ALG hr hA2 he (by have := Finset.mem_range.1 hi; omega)
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n - 1 := by
        have : k + 2 ≤ n := by omega
        have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this ⊢
        linarith
      calc welfare M (e k) ≤ _ := h4
        _ ≤ _ := hsum
        _ = ((k + 1 : ℕ) : ℝ) * ALG M := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hk1 hALG0
  -- Steps 2 and 3: a limited-liability contract with `top` a best response earns at most `CUR`.
  have step23 : ∀ t, Model.LimitedLiability t → M.BestResponse t top →
      M.profit t top ≤ CUR M := by
    intro t ht hbr
    have : Nonempty (Fin m) := (M.law top).nonempty
    obtain ⟨ℓ, hℓmax⟩ := Finite.exists_max (id : Fin m → Fin m)
    have hℓtop : IsTop ℓ := hℓmax
    have hpos : 0 < (M.law top).weights ℓ := by
      obtain ⟨a', ha'⟩ := hreach ℓ
      by_cases h : a' = top
      · exact h ▸ ha'
      · exact Lemma7.weights_top_pos (hmlrp a' top (hlt a' h)) hℓtop ha'
    obtain ⟨v, hv, hriv, hmin, -⟩ := Lemma7.exists_topOnly_lowerIC hℓtop
      (fun b hb => hmlrp b top hb) (fun _ => hpos) ⟨t, ht, fun b _ => hbr b⟩
    have hpay := hmin t ht fun b _ => hbr b
    have hgap : ∀ b, b ≠ top → (M.law b).weights ℓ < (M.law top).weights ℓ := by
      intro b hb
      refine weights_top_lt (hmlrp b top (hlt b hb)) hℓtop hpos ?_
      by_contra hall
      push Not at hall
      have : expReward M top = expReward M b := by
        simp only [expReward, Model.payment, expectedUtility, hall]
      exact (hRlt b hb).ne' this
    have hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ := fun j hj =>
      hstrict (lt_of_le_of_ne (hℓtop j) hj)
    have hℓpos : 0 < M.reward ℓ := by
      have hztop : z ≠ top := by
        intro h
        obtain ⟨b, hb⟩ : ∃ b : Fin n, b ≠ z := by
          by_cases h0 : z = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
        have := hlt b (h ▸ hb)
        rw [← h, hz] at this
        linarith [M.cost_nonneg b]
      have hz1 : (M.law z).weights ℓ < 1 := (hgap z hztop).trans_le
        (by have := (M.law top).total_of_fintype
            exact this ▸ Finset.single_le_sum (fun j _ => (M.law top).nonneg j)
              (Finset.mem_univ ℓ))
      obtain ⟨j, hj⟩ : ∃ j, j ≠ ℓ := by
        by_contra hno
        push Not at hno
        have := (M.law z).total_of_fintype
        rw [Finset.sum_eq_single ℓ (fun j _ hj => absurd (hno j) hj) (by simp)] at this
        linarith
      exact (hr j).trans_lt (hℓ j hj)
    have hV : ∀ b, b ≠ top → (M.cost top - M.cost b) * (M.law top).weights ℓ ≤
        ((M.law top).weights ℓ * v) * ((M.law top).weights ℓ - (M.law b).weights ℓ) := by
      intro b hb
      have h := hriv b (hlt b hb)
      simp only [Model.agentUtility, Lemma7.payment_single] at h
      nlinarith
    have hCUR : ∀ η, 0 < η → expReward M top - ((M.law top).weights ℓ * v + η) ≤ CUR M := by
      intro η hη
      obtain ⟨α, lam, hα, hbrc, hpayc⟩ := exists_bestResponse_curvedWage_payment_eq hℓ hℓpos
        hpos (mul_nonneg hpos.le hv) hV hgap hη
      have h1 := profit_le_payoff ⟨z, hz⟩
        (DefinitionTests.limitedLiability_curvedWage M lam hα.le hr) hbrc
      rw [DefinitionTests.profit_curvedWage, hpayc] at h1
      exact h1.trans (DefinitionTests.payoff_le_CUR M lam hα.le)
    have hfin : expReward M top - (M.law top).weights ℓ * v ≤ CUR M := by
      refine le_of_forall_pos_lt_add fun η hη => ?_
      have := hCUR (η / 2) (by linarith)
      linarith
    have hprof : M.profit t top = expReward M top - M.payment t top := rfl
    linarith
  -- Step 4: every limited-liability contract.
  refine (isLUB_OPT (M := M)).2 ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a, ha⟩ := exists_implements ⟨z, hz⟩ ht
  rw [payoff_eq ha]
  by_cases hat : a = top
  · subst hat
    have := step23 t ht ha.1.1
    nlinarith
  · have h1 := profit_le_welfare ha
    have h2 := step1 a hat
    have h3 : ((n : ℝ) - 1) * ALG M ≤ ((n : ℝ) - 1) * CUR M :=
      mul_le_mul_of_nonneg_left (DefinitionTests.ALG_le_CUR M) (by linarith)
    linarith

#print axioms mlrp_gap_upper_proof

theorem port_lemma7_a_strict_proof : port_lemma7_a_strict := by
  intro A O _ _ _ M hM hstrict hmlrp a htop ha
  obtain ⟨⟨hr, hA1, -, z, hz⟩, -, hreach⟩ := hM
  have hO : Nonempty O := (M.law a).nonempty
  obtain ⟨ℓ, hℓmax⟩ := Finite.exists_max (id : O → O)
  have hℓtop : IsTop ℓ := hℓmax
  have hinj := hA1.cost_injective
  have hlower : ∀ b, b ≠ a → M.cost b < M.cost a := fun b hb =>
    lt_of_le_of_ne (htop b) (fun h => hb (hinj h))
  have hpos : (∃ b, M.cost b < M.cost a) → 0 < (M.law a).weights ℓ := by
    intro _
    obtain ⟨a', ha'⟩ := hreach ℓ
    by_cases h : a' = a
    · exact h ▸ ha'
    · exact Lemma7.weights_top_pos (hmlrp a' a (hlower a' h)) hℓtop ha'
  obtain ⟨w, hw, hbr⟩ := ha
  obtain ⟨v, hv, hriv, hmin, -⟩ := Lemma7.exists_topOnly_lowerIC hℓtop
    (fun b hb => hmlrp b a hb) hpos ⟨w, hw, fun b _ => hbr b⟩
  have hLL : Model.LimitedLiability (Pi.single ℓ v : O → ℝ) := fun o => by
    by_cases ho : o = ℓ
    · subst ho; simp [hv]
    · simp [ho]
  have hBR : M.BestResponse (Pi.single ℓ v) a := by
    intro b
    by_cases hb : b = a
    · rw [hb]
    · exact hriv b (hlower b hb)
  have hpayt : M.payment (Pi.single ℓ v) a = (M.law a).weights ℓ * v := Lemma7.payment_single M ℓ v a
  refine ⟨Pi.single ℓ v, ⟨⟨hLL, hBR, M.participates_of_zero_cost hLL hz hBR⟩,
    fun t ht htb _ => ?_⟩, ?_⟩
  · rw [hpayt]; exact hmin t ht fun b _ => htb b
  rw [hpayt]
  set V := (M.law a).weights ℓ * v with hVdef
  set S := {M.payment (curvedWage M α lam) a | (α : ℝ) (lam : ℝ)
    (_ : 0 ≤ α ∧ M.BestResponse (curvedWage M α lam) a ∧
      M.Participates 0 (curvedWage M α lam) a)} with hS
  have hlb : ∀ s ∈ S, V ≤ s := by
    rintro _ ⟨α, lam, ⟨hα, hb, -⟩, rfl⟩
    exact hmin _ (DefinitionTests.limitedLiability_curvedWage M lam hα hr) fun b _ => hb b
  have hV0 : 0 ≤ V := by
    have := hmin w hw fun b _ => hbr b
    exact mul_nonneg ((M.law a).nonneg ℓ) hv
  -- elements `≤ V + η`
  have hmem : ∀ η, 0 < η → ∃ s ∈ S, s ≤ V + η := by
    intro η hη
    by_cases hriv' : ∃ b, b ≠ a
    · obtain ⟨b₀, hb₀⟩ := hriv'
      have hpos' := hpos ⟨b₀, hlower b₀ hb₀⟩
      have hgap : ∀ b, b ≠ a → (M.law b).weights ℓ < (M.law a).weights ℓ := by
        intro b hb
        refine weights_top_lt (hmlrp b a (hlower b hb)) hℓtop hpos' ?_
        by_contra hall
        push Not at hall
        have : expReward M a = expReward M b := by
          simp only [expReward, Model.payment, expectedUtility, hall]
        exact ((hA1.cost_lt_iff).1 (hlower b hb)).ne' this
      have hℓ : ∀ j, j ≠ ℓ → M.reward j < M.reward ℓ := fun j hj =>
        hstrict (lt_of_le_of_ne (hℓtop j) hj)
      have hℓpos : 0 < M.reward ℓ := by
        have hz1 : (M.law b₀).weights ℓ < 1 := (hgap b₀ hb₀).trans_le
          (by have := (M.law a).total_of_fintype
              exact this ▸ Finset.single_le_sum (fun j _ => (M.law a).nonneg j)
                (Finset.mem_univ ℓ))
        obtain ⟨j, hj⟩ : ∃ j, j ≠ ℓ := by
          by_contra hno
          push Not at hno
          have := (M.law b₀).total_of_fintype
          rw [Finset.sum_eq_single ℓ (fun j _ hj => absurd (hno j) hj) (by simp)] at this
          linarith
        exact (hr j).trans_lt (hℓ j hj)
      have hV : ∀ b, b ≠ a → (M.cost a - M.cost b) * (M.law a).weights ℓ ≤
          V * ((M.law a).weights ℓ - (M.law b).weights ℓ) := by
        intro b hb
        have h := hriv b (hlower b hb)
        simp only [Model.agentUtility, Lemma7.payment_single] at h
        rw [hVdef]
        nlinarith
      obtain ⟨α, lam, hα, hbrc, hpayc⟩ :=
        exists_bestResponse_curvedWage_payment_eq hℓ hℓpos hpos' hV0 hV hgap hη
      refine ⟨_, ⟨α, lam, ⟨hα.le, hbrc, M.participates_of_zero_cost
        (DefinitionTests.limitedLiability_curvedWage M lam hα.le hr) hz hbrc⟩, rfl⟩, ?_⟩
      rw [DefinitionTests.payment_curvedWage, hpayc]
    · push Not at hriv'
      have hza : z = a := hriv' z
      refine ⟨_, ⟨0, 0, ⟨le_rfl, fun j => by rw [hriv' j], ?_⟩, rfl⟩, ?_⟩
      · simp [Model.Participates, DefinitionTests.agentUtility_curvedWage, ← hza, hz]
      · rw [DefinitionTests.payment_curvedWage]; linarith
  have hne : S.Nonempty := by
    obtain ⟨s, hs, -⟩ := hmem 1 one_pos
    exact ⟨s, hs⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη => ?_) (le_csInf hne hlb)
  obtain ⟨s, hs, hsle⟩ := hmem (η / 2) (by linarith)
  have := csInf_le ⟨V, hlb⟩ hs
  linarith

#print axioms port_lemma7_a_strict_proof

end BpE
