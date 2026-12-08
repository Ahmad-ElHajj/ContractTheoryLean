import CurvedContracts
import LinearContractTheory

open Domains.Economics.HiddenAction Domains.Economics.BinaryContracts
open MathlibExt.Economics.ExpectedUtility Convexity
open LinearContractTheory CurvedContracts CurvedContracts.DefinitionTests
open Filter Topology

namespace BpC

theorem eq_convexModel {M : Model (Fin 3) (Fin 3)} (h : IsConvexExample M) : M = convexModel := by
  obtain ⟨hr, hl, hc⟩ := h
  cases M with
  | mk law cost cost_nonneg reward =>
    simp only at hr hl hc
    subst hr hc
    have : law = fun i => StdSimplex.single i := funext hl
    subst this
    rfl

theorem eq_concaveModel {M : Model (Fin 2) (Fin 3)} (h : IsConcaveExample M) :
    M = concaveModel := by
  obtain ⟨hr, h0, h1, hc⟩ := h
  have hl : M.law = concaveModel.law := by
    funext i
    fin_cases i
    · apply StdSimplex.ext
      ext o
      show (M.law 0).weights o = (concaveModel.law 0).weights o
      rw [h0 o, law_concaveModel.1, gambleLaw_weights]
    · simpa [law_concaveModel.2] using h1
  cases M with
  | mk law cost cost_nonneg reward =>
    simp only at hr hl hc
    subst hr hc hl
    rfl

theorem eq_nonmonoModel {M : Model (Fin 3) (Fin 3)} (h : IsNonmonoExample M) :
    M = nonmonoModel := by
  obtain ⟨hr, h0, h1, h2, hc⟩ := h
  have hl : M.law = nonmonoModel.law := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · apply StdSimplex.ext
      ext o
      show (M.law 2).weights o = (nonmonoModel.law 2).weights o
      rw [h2 o, show nonmonoModel.law 2 = nonmonoGamble from rfl, nonmonoGamble,
        simplexOfFun_weights]
  cases M with
  | mk law cost cost_nonneg reward =>
    simp only at hr hl hc
    subst hr hc hl
    rfl

end BpC
