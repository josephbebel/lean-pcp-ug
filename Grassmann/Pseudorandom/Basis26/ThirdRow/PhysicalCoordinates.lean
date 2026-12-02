import Grassmann.Pseudorandom.Basis26.FourthRow.Coordinates
import Grassmann.Pseudorandom.Basis26.ThirdRow.Aggregate

/-!
# Live coordinates of the third row space

`Basis26.PhysicalRowSpace A 2` is the row space of `M₃` (the row space of
`fourRowSpaceFactorMap A 2`) in the common ambient space. Its live basis-(26) coordinate map
`Basis26.Source.thirdPhysicalLiveMap` (live coordinates are those on which the factors are
Fourier-expanded in §7) factors through the two quotients of Section 5.1 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), by the rows
common to all four matrices and then by those common to `M₁, M₂, M₃`: it is the coordinate map
`Basis26.Source.thirdQuotientLiveMap` on the quotient row space composed with the quotient map
(`Basis26.Source.thirdPhysicalLiveMap_eq_quotientMap`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The simultaneous live coordinates of the third row space after the two Section 5.1
quotients: expand in `NormalForm.firstThreeBasis`, apply the full basis-(26) coordinate change
and the static/live coordinate equivalence, and keep the live part. "Simultaneous" refers to
the coordinates after the changes of basis applied to the matched `p` and `q` bases alike. -/
noncomputable def Basis26.Source.thirdQuotientLiveMap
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
    (source : Basis26.Source A hPairDis) :
    Basis26.TripleQuotientRowSpace A 2 →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (Finsupp.linearEquivFunOnFinite F2 F2
      source.simultaneousLiveIndex).toLinearMap.comp
    ((Finsupp.lcomapDomain (M := F2) Sum.inr Sum.inr_injective).comp
      ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2
          (fun j => Sum.inl (Sum.inl j))).comp
            ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
              source.finePartition).toLinearMap.comp
                ((source.sharedA2.fullBasis26CoordinateEquiv
                  A hnormal hUsup source.finePartition).toLinearMap.comp
                    ((NormalForm.firstThreeBasis
                      A hnormal hPairDis hUsup).repr.toLinearMap.comp
                        (Basis26.TripleQuotientRowSpace A 2).subtype))))))

/-- The basis-(26) live-coordinate map `basis26LiveCoordinateMap` restricted to the row space of
`M₃`. -/
noncomputable def Basis26.Source.thirdPhysicalLiveMap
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
    (source : Basis26.Source A hPairDis) :
    Basis26.PhysicalRowSpace A 2 →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (source.basis26LiveCoordinateMap A hnormal hUsup).domRestrict
    (Basis26.PhysicalRowSpace A 2)

/-- The live-coordinate map of the row space of `M₃` is the quotient coordinate map
`thirdQuotientLiveMap` composed with the quotient map `Basis26.toTripleQuotient A 2` through
both Section 5.1 quotients. -/
theorem Basis26.Source.thirdPhysicalLiveMap_eq_quotientMap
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
    (source : Basis26.Source A hPairDis) :
    source.thirdPhysicalLiveMap A hnormal hUsup =
      (source.thirdQuotientLiveMap A hnormal hUsup).comp
        (Basis26.toTripleQuotient A 2) := by
  apply LinearMap.ext
  intro x
  funext live
  change
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        x.1 (Sum.inr live) = _
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rw [source.simultaneousLive_ignoresKernelBlocks A hnormal hUsup]
  rw [Basis26.physical_fullVariableCoordinates A hnormal hUsup 2]
  rw [Finsupp.embDomain_eq_mapDomain]
  rfl

end Grassmann.Pseudorandom
