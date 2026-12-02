import Grassmann.Pseudorandom.FinePartition.A2CoordinateBasis
import Grassmann.Pseudorandom.Basis26.CoordinateRefinement

/-!
# Lemma A.2 coordinates on the full coefficient space

Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), §5.3, applies Lemma A.2 of Appendix A (the seven-block decomposition `A₁ ∪ … ∪ A₇` of
a subspace `W ⊆ A ⊕ Y ⊕ Z`) to `rowspan(M₄)`. The resulting change of coordinates acts on the
`a`, `y`, and `z` coordinates of form (18), while the core coordinates `v, p, u, q, w` stay
unchanged. This file performs that change on the complete coefficient space
(`fullA2DisplayedCoordinateEquiv`, `fullA2DisplayedAmbientBasis`). The equivalence is kept on
the full space because the later changes for the families `A₇` (§5.5 Step 2) and `A₁₁` (§5.5
Step 3) couple coordinates of `rowspan(M₄)` to core coordinates, and so cannot be constructed
inside the `M₄` coefficient submodule alone.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The complete coordinate index after Lemma A.2: the unchanged form-(18) core coordinates,
followed by the `a, y, z` copies of the first six Lemma A.2 blocks `A₁, …, A₆` and the
seventh block `A₇`. -/
abbrev FinePartition.FullA2Coordinates.FullA2DisplayedIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :=
  NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A ⊕
    (CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7)

/-- Reassociate complete form-(18) coordinates as the unchanged core block times the three
coordinate spaces of `a`, `y` and `z` on which Lemma A.2 acts. -/
noncomputable def FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2) ×
        ThreeWayProduct
          (NormalForm.BlockCount.AIndex U →₀ F2)
          (NormalForm.BlockCount.YIndex A →₀ F2)
          (NormalForm.BlockCount.ZIndex A →₀ F2)) :=
  Basis26.reassociateCoreThreeWayFinsuppEquiv

/-- The complete Lemma A.2 coordinate equivalence. It leaves the form-(18) core
coordinates unchanged and performs the seven-block change of Lemma A.2 on
`a,y,z`. -/
noncomputable def FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (FinePartition.FullA2Coordinates.FullA2DisplayedIndex A S →₀ F2) :=
  (FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U).trans
    (((LinearEquiv.refl F2 _).prodCongr
      (S.a2DisplayedCoordinateEquiv A hnormal hUsup)).trans
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm)

/-- The basis of the first-three quotient ambient space after the Lemma A.2 coordinate change.
Its representation map applies the Lemma A.2 linear equivalence to the original form-(18)
coordinates; it is not merely a relabelling of indices. -/
noncomputable def FinePartition.SevenBlockData.fullA2DisplayedAmbientBasis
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    Module.Basis (FinePartition.FullA2Coordinates.FullA2DisplayedIndex A S) F2
      (NormalForm.BlockCount.FirstThreeQuotientAmbient A) :=
  Module.Basis.ofRepr
    ((NormalForm.firstThreeBasis
      A hnormal hPairDis hUsup).repr.trans
        (S.fullA2DisplayedCoordinateEquiv A hnormal hUsup))

/-- The coordinates in the Lemma A.2 ambient basis are the Lemma A.2 transform of the original
form-(18) coordinates. -/
theorem FinePartition.SevenBlockData.fullA2DisplayedAmbientBasis_repr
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (x : NormalForm.BlockCount.FirstThreeQuotientAmbient A) :
    (S.fullA2DisplayedAmbientBasis A hnormal hUsup).repr x =
      S.fullA2DisplayedCoordinateEquiv A hnormal hUsup
        ((NormalForm.firstThreeBasis
          A hnormal hPairDis hUsup).repr x) := by
  rfl

end Grassmann.Pseudorandom
