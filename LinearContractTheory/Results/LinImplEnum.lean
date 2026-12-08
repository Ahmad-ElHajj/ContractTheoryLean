/-
Copyright (c) 2026 Ahmad El Hajj. All rights reserved.
Released under Apache 2.0 license.
Authors: Ahmad El Hajj
-/
module

public import LinearContractTheory.Definition
public import LinearContractTheory.Prelims

/-!
# DRT §3: the linearly implementable actions can be indexed by expected reward

Blueprint: `blueprint/LinImplEnum.md`.
The statement is identical to `exists_linImplEnum` in `Showcase.lean`.
-/

@[expose] public section

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity

namespace LinearContractTheory

namespace LinImplEnum

variable {A : Type*}

/-- A finite set `s` on which a real function `f` is injective can be enumerated as
`e 0, …, e (|s| − 1)` in order of increasing `f`. -/
theorem exists_strictMonoOn_enum [Nonempty A] {s : Set A} (hs : s.Finite) {f : A → ℝ}
    (hf : Set.InjOn f s) :
    ∃ e : ℕ → A, StrictMonoOn (fun i => f (e i)) (Set.Iio s.ncard) ∧
      e '' Set.Iio s.ncard = s := by
  classical
  set t := hs.toFinset with ht
  set n := s.ncard with hn
  have htcard : t.card = n := (Set.ncard_eq_toFinset_card s hs).symm
  have hcard : (t.image f).card = n := by
    rw [Finset.card_image_of_injOn (by simpa [t] using hf), htcard]
  set g := (t.image f).orderEmbOfFin hcard with hg_def
  have hg : ∀ i, ∃ x ∈ s, f x = g i := by
    intro i
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 ((t.image f).orderEmbOfFin_mem hcard i)
    exact ⟨x, hs.mem_toFinset.1 hx, hfx⟩
  choose p hps hpf using hg
  let e : ℕ → A := fun i => if h : i < n then p ⟨i, h⟩ else Classical.arbitrary A
  have he : ∀ i (h : i < n), e i = p ⟨i, h⟩ := fun i h => dite_eq_left h
  refine ⟨e, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simp only [he i hi, he j hj, hpf]
    exact g.strictMono (Fin.mk_lt_mk.2 hij)
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [he i hi]
      exact hps _
    · intro hx
      have hxr : f x ∈ Set.range g := by
        rw [hg_def, Finset.range_orderEmbOfFin]
        simpa [t] using ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hxr
      refine ⟨i, i.2, ?_⟩
      rw [he i i.2]
      exact hf (hps _) hx ((hpf i).trans hi)

end LinImplEnum

section

variable {A O : Type*}
variable [Fintype A] [Fintype O] (M : Model A O)

/-- DRT §3: the linearly implementable actions can be indexed `a_1, …, a_N` by increasing
expected reward. -/
theorem exists_linImplEnum (hM : IsSetting M) : ∃ e, IsLinImplEnum M e := by
  obtain ⟨z, -⟩ := hM.hasZeroCostAction
  have : Nonempty A := ⟨z⟩
  exact LinImplEnum.exists_strictMonoOn_enum (Set.toFinite _) hM.noDominatedActions.1.injOn

end

end LinearContractTheory
