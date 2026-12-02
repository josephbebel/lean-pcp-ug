import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorCount

/-! Shared-cofactor incidence at actual rank-three tensor outputs. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical

/-- All shared P cofactors across actual distinct high-rank partners whose
sum has R-flattening rank exactly three. No window map is supplied. -/
def tensorSharedPCofactorsAtRankThreeOutputs {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r) :
    Finset (MatrixSpace q r) :=
  Finset.univ.filter fun B =>
    ∃ (a' : NonzeroVector p) (b' : NonzeroVector q) (A' : TensorSpace p q r)
      (C C' : MatrixSpace p r),
      a ≠ a' ∧ b ≠ b' ∧
      A = tensorOfU a.val B + tensorOfV b.val C ∧
      A' = tensorOfU a'.val B + tensorOfV b'.val C' ∧
      5 ≤ (tensorFlattenUV p q r A').rank ∧
      (tensorFlattenUV p q r (A + A')).rank = 3

/-- The actual output determines a three-dimensional kernel internally;
the resulting bound of 32 cofactors is joint over all high-rank partners. -/
theorem tensorSharedPCofactorsAtRankThreeOutputs_card_le {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r)
    (hR : 5 ≤ (tensorFlattenUV p q r A).rank)
    (hQ : 5 ≤ (tensorFlattenV p q r A).rank) :
    (tensorSharedPCofactorsAtRankThreeOutputs a b A).card ≤ 32 := by
  have hsub : tensorSharedPCofactorsAtRankThreeOutputs a b A ⊆
      tensorSharedPCofactorsInRWindows a b A := by
    intro B hB
    obtain ⟨a', b', A', C, C', haa', hbb', hA, hA', hR', houtput⟩ :=
      (Finset.mem_filter.mp hB).2
    let W := Submodule.span F2 (Set.range (tensorFlattenUV p q r (A + A')).row)
    obtain ⟨W', hWW'⟩ := W.exists_isCompl
    let L := W'.projection W hWW'.symm
    have hker : Module.finrank F2 (LinearMap.ker L) = 3 := by
      rw [Submodule.ker_projection hWW'.symm]
      exact (tensorFlattenUV p q r (A + A')).rank_eq_finrank_span_row ▸ houtput
    have hkill (i : Fin p) (j : Fin q) : L (A i j + A' i j) = 0 := by
      apply Submodule.projection_apply_of_mem_right hWW'.symm
      apply Submodule.subset_span
      refine ⟨finProdFinEquiv (i,j), ?_⟩
      funext k
      simp [tensorFlattenUV_apply]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      a', b', A', C, C', L, haa', hbb', hA, hA', hR', hker, hkill⟩
  exact (Finset.card_le_card hsub).trans (tensorSharedPCofactorsInRWindows_card_le a b A hR hQ)

end Grassmann.BilinearForms
