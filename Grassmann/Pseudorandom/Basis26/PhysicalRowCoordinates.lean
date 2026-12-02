import Grassmann.Pseudorandom.NormalForm.AmbientBasis
import Grassmann.Pseudorandom.NormalForm.Blocks.Count

/-!
# Row coordinates after the Section 5.1 quotients

This file is part of the construction of basis (26) in Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006).

The physical row space of row `row` (`Basis26.PhysicalRowSpace A row`) is the row space of the
factor map `fourRowSpaceFactorMap A row` in the common ambient space, before any quotient. It maps
onto its image after quotienting first by the four-row intersection and then by the first-three
intersection (`Basis26.toTripleQuotient`). This file sets up that construction once for all four
rows and identifies the ambient coordinates of a row vector with its coordinates after the two
quotients.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The physical row space of row `row`: the row space of `fourRowSpaceFactorMap A row` in the
common generated ambient space. -/
abbrev Basis26.PhysicalRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (row : Fin 4) :=
  (FullRowRankMap.fourRowSpaceFactorMap A row).rowSpace

/-- The row space of row `row` after the two Section 5.1 quotients. -/
abbrev Basis26.TripleQuotientRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (row : Fin 4) :=
  NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A row

/-- The composite of both Section 5.1 quotient maps, applied to a physical row vector. -/
noncomputable def Basis26.toTripleQuotient
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (row : Fin 4) :
    Basis26.PhysicalRowSpace A row →ₗ[F2]
      Basis26.TripleQuotientRowSpace A row := by
  let qFour := (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
  let qThree := (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
  let q := qThree.comp qFour
  exact (q.domRestrict (Basis26.PhysicalRowSpace A row)).codRestrict
    (Basis26.TripleQuotientRowSpace A row)
    (by
      intro x
      exact ⟨qFour x, ⟨x, x.property, rfl⟩, rfl⟩)

/-- Both quotient maps are onto the twice-quotiented rowspace, by definition
of that rowspace as the iterated image of the physical one. -/
theorem Basis26.toTripleQuotient_surjective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (row : Fin 4) :
    Function.Surjective (Basis26.toTripleQuotient A row) := by
  intro y
  rcases y.property with ⟨z, hz, hy⟩
  rcases hz with ⟨x, hx, hz⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  apply Subtype.ext
  change
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ x) = y
  rw [hz, hy]

/-- The full-variable coordinates of a physical row vector in the canonical
ambient basis are its coordinates after the two Section 5.1 quotients. -/
theorem Basis26.physical_ambientCoordinate
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (row : Fin 4) (x : Basis26.PhysicalRowSpace A row)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1
        (Sum.inl (Sum.inl j)) =
      (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
        (Basis26.toTripleQuotient A row x).1 j := by
  rw [NormalForm.ambientBasis_repr_inl, NormalForm.fourwiseBasis_repr_inl]
  rfl

/-- Projecting the canonical ambient coordinates onto their full-variable
block gives the complete coordinate vector after the two Section 5.1
quotients. -/
theorem Basis26.physical_fullVariableCoordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (row : Fin 4) (x : Basis26.PhysicalRowSpace A row) :
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
          ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1)).1).1 =
      (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
        (Basis26.toTripleQuotient A row x).1 := by
  ext j
  rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
    Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  exact Basis26.physical_ambientCoordinate A hnormal hUsup row x j

end Grassmann.Pseudorandom
