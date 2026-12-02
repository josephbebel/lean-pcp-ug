import Grassmann.BilinearForms.Fano.AffineColumn.DisagreementCount
import Grassmann.BilinearForms.Fano.PlanePairLine

/-!
# Scalar reindexing of affine Fano patch disagreements

Two distinct Fano planes meet in the line `{0, x}` through their common point `x`, so a common
point `y` of the two planes is `b • x` for a scalar `b : F2`. Diagonal pairs cannot disagree,
so indexing a common-point disagreement by its plane pair and `b` is injective
(`card_fanoPlanePatchPairDisagreements_le_scalarDisagreements`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- Pairs of distinct component planes `(n, m)` with a scalar `b : F2` at which the two patches
disagree at the point `b • x` of the common line. -/
def fanoPlanePatchPairScalarDisagreements
    (component : Finset (NonzeroVector 3))
    (patch : (n : NonzeroVector 3) → fanoPlane n → Sign) :
    Finset ((NonzeroVector 3 × NonzeroVector 3) × F2) :=
  Finset.univ.filter fun index ↦
    index.1.1 ∈ component ∧ index.1.2 ∈ component ∧
      ∃ hnm : index.1.1 ≠ index.1.2,
        patch index.1.2
            (fanoPlanePairLinePointRight index.1.1 index.1.2 hnm index.2) ≠
          patch index.1.1
            (fanoPlanePairLinePointLeft index.1.1 index.1.2 hnm index.2)

/-- The number of ordered common-point patch disagreements is at most the number of scalar
disagreements: the map to the plane pair and the scalar coordinate is injective. -/
theorem card_fanoPlanePatchPairDisagreements_le_scalarDisagreements
    (component : Finset (NonzeroVector 3))
    (patch : (n : NonzeroVector 3) → fanoPlane n → Sign) :
    (fanoPlanePatchPairDisagreements component patch).card ≤
      (fanoPlanePatchPairScalarDisagreements component patch).card := by
  let witness :=
    fun index : (NonzeroVector 3 × NonzeroVector 3) × (Fin 3 → F2) ↦
      (index.1, fanoPlanePairScalarCoordinate index.2)
  refine Finset.card_le_card_of_injOn witness ?_ ?_
  · rintro ⟨⟨n, m⟩, y⟩ hindex
    change ((n, m), y) ∈ fanoPlanePatchPairDisagreements component patch at hindex
    change witness ((n, m), y) ∈ fanoPlanePatchPairScalarDisagreements component patch
    simp only [fanoPlanePatchPairDisagreements, Finset.mem_filter, Finset.mem_univ,
      true_and] at hindex
    obtain ⟨hnComponent, hmComponent, hyn, hym, hdisagree⟩ := hindex
    have hnm : n ≠ m := by
      intro hequal
      subst m
      apply hdisagree
      congr 1
    have hy := eq_scalar_smul_fanoPlaneCommonPoint_of_mem
      n m hnm y hyn hym
    simp only [fanoPlanePatchPairScalarDisagreements, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨hnComponent, hmComponent, hnm, ?_⟩
    intro hequal
    apply hdisagree
    have hright :
        fanoPlanePairLinePointRight n m hnm
            (fanoPlanePairScalarCoordinate y) = ⟨y, hym⟩ := by
      apply Subtype.ext
      exact hy.symm
    have hleft :
        fanoPlanePairLinePointLeft n m hnm
            (fanoPlanePairScalarCoordinate y) = ⟨y, hyn⟩ := by
      apply Subtype.ext
      exact hy.symm
    rw [hright, hleft] at hequal
    exact hequal
  · intro first hfirst second hsecond hequal
    rcases first with ⟨⟨n, m⟩, y⟩
    rcases second with ⟨⟨n', m'⟩, y'⟩
    change ((n, m), y) ∈ fanoPlanePatchPairDisagreements component patch at hfirst
    change ((n', m'), y') ∈ fanoPlanePatchPairDisagreements component patch at hsecond
    simp only [fanoPlanePatchPairDisagreements, Finset.mem_filter, Finset.mem_univ,
      true_and] at hfirst hsecond
    obtain ⟨_, _, hyn, hym, hdisagree⟩ := hfirst
    obtain ⟨_, _, hyn', hym', hdisagree'⟩ := hsecond
    have hnm : n ≠ m := by
      intro h
      subst m
      apply hdisagree
      congr 1
    have hnm' : n' ≠ m' := by
      intro h
      subst m'
      apply hdisagree'
      congr 1
    have hn : n = n' := congrArg (fun value ↦ value.1.1) hequal
    have hm : m = m' := congrArg (fun value ↦ value.1.2) hequal
    have hb : fanoPlanePairScalarCoordinate y = fanoPlanePairScalarCoordinate y' :=
      congrArg Prod.snd hequal
    subst n'
    subst m'
    have hy := eq_scalar_smul_fanoPlaneCommonPoint_of_mem n m hnm y hyn hym
    have hy' := eq_scalar_smul_fanoPlaneCommonPoint_of_mem n m hnm y' hyn' hym'
    congr 1
    calc
      y = fanoPlanePairScalarCoordinate y • (fanoPlaneCommonPoint n m hnm).1 := hy
      _ = fanoPlanePairScalarCoordinate y' • (fanoPlaneCommonPoint n m hnm).1 := by
        rw [hb]
      _ = y' := hy'.symm

end
end Grassmann.BilinearForms
