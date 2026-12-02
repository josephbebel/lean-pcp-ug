import Grassmann.Pseudorandom.Basis26.Routing.SourceCore
import Grassmann.Pseudorandom.Basis26.MappedBasis
import Grassmann.Pseudorandom.FinePartition.A8Absorption
import Grassmann.Pseudorandom.FinePartition.A7.RestCoordinates
import Grassmann.Pseudorandom.FinePartition.A11.CorePInvariant
import Grassmann.Pseudorandom.FinePartition.FullA2.KernelCoordinates
import Grassmann.Pseudorandom.FinePartition.FullA2.MatchedP
import Grassmann.Pseudorandom.Basis26.Routing.PureLeftChart

/-!
# Fourth-row `Δ₁` coordinates

Part of the construction of basis (26) in Khot–Minzer–Safra, "Pseudorandom sets in Grassmann
graph have near-perfect expansion" (ECCC TR18-006), §§5.4–5.5. The `A₈` rows of Lemma A.3, the
family `A₈ = {p_i + σ(q) : i ∈ Δ₁}` of basis (19), are lifts of kernel vectors of the
fourth-row A2 projection (the projection onto the `a, y, z` variables of Lemma A.2). Their `P`
part is the matched `Δ₁` basis vector, while their `Q` part and other core components stay as
residual coordinates. This file shows that the `Δ₁` `P`-coordinate of an `A₈` lift equals one,
before and after the A7 coordinate change (Step 2 of §5.5) and the Step 1 and A11 (Step 3)
shears; it is the `N1` pivot (role `N` of equation (29) on the block `Δ₁`) of the fourth row of
equation (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The matched-core `P`-coordinate occupied by a Lemma A.3 `Δ₁` pivot. -/
def Basis26.FourthRow.fullA2DeltaOnePIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (j : H.delta1) :
    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H :=
  Sum.inl
    (Sum.inr
      (Sum.inl
        (Sum.inl
          (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))))

/-- The `P`-coordinate occupied by a Lemma A.3 `Δ₁` pivot after the A7 coordinate change. -/
def Basis26.FourthRow.fullA7DeltaOnePIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (j : H.delta1) :
    S.fullA7CoefficientIndex H :=
  Sum.inl
    (Sum.inl
      (Sum.inr
        (Sum.inl
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))))))

/-- An `A₈` lift has coefficient one at its matched `Δ₁` `P`-pivot. (Its `Q` component and other
form-(18) core components need not vanish.) -/
theorem Basis26.FourthRow.fineCoreLift_deltaOneP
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
    (H : Basis26.FinePartition A hPairDis) (j : H.delta1) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        ((FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl j))) :
            NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
        (Basis26.FourthRow.fullA2DeltaOnePIndex S H j) = 1 := by
  rw [S.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel A hnormal hUsup H]
  rw [Basis26.FourthRow.fullA2DeltaOnePIndex,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  simp [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates,
    FinePartition.MatchedCoreCoordinates.changeCoreBases,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
  have hp := congrArg
    (fun p : NormalForm.BlockCount.CoreP A =>
      H.pBasis.repr p (FinePartition.delta1PIndex H j))
    (FinePartition.A8.corePRead_correctionFamily A H j)
  convert hp using 1
  · congr 2
    ext p
    rfl
  · simp

/-- After the A7 coordinate change, the `A₈` lift still has coefficient one at its `Δ₁`
`P`-pivot. -/
theorem Basis26.FourthRow.fullA7CoordinateEquiv_apply_fineCoreLift_deltaOneP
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
    (H : Basis26.FinePartition A hPairDis) (j : H.delta1) :
    S.fullA7CoordinateEquiv A hnormal hUsup H
        ((FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl j))) :
            NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
        (Basis26.FourthRow.fullA7DeltaOnePIndex S H j) = 1 := by
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [Basis26.FourthRow.fullA7DeltaOnePIndex]
  rw [S.a7MatchedCoordinateEquiv_apply_nonDeltaP]
  exact Basis26.FourthRow.fineCoreLift_deltaOneP A hnormal hUsup S H j

/-- In the full basis-(26) coordinates `fullBasis26CoordinateEquiv` (the Step 1 and A11 shears,
then the A7 coordinate change), the `A₈` lift still has coefficient one at its `Δ₁` `P`-pivot. -/
theorem Basis26.FourthRow.fullBasis26CoordinateEquiv_apply_fineCoreLift_deltaOneP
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
    (H : Basis26.FinePartition A hPairDis) (j : H.delta1) :
    S.fullBasis26CoordinateEquiv A hnormal hUsup H
        ((FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl j))) :
            NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
        (Basis26.FourthRow.fullA7DeltaOnePIndex S H j) = 1 := by
  have hstep :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)
          (((FinePartition.CorePQLift.fineCorePQLift A H
            (Sum.inl (Sum.inl (Sum.inl j))) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
        (((FinePartition.CorePQLift.fineCorePQLift A H
            (Sum.inl (Sum.inl (Sum.inl j))) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    apply (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).injective
    rw [map_zero]
    change NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        ((FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl j))) :
            NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
            hPairDis) = 0
    exact (FinePartition.CorePQLift.fineCorePQLift A H
      (Sum.inl (Sum.inl (Sum.inl j)))).property
  have hstepZ :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection S H)
          (((FinePartition.CorePQLift.fineCorePQLift A H
            (Sum.inl (Sum.inl (Sum.inl j))) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
        (((FinePartition.CorePQLift.fineCorePQLift A H
            (Sum.inl (Sum.inl (Sum.inl j))) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) := by
    apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    apply (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).injective
    rw [map_zero]
    change NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        ((FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl j))) :
            NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
            hPairDis) = 0
    exact (FinePartition.CorePQLift.fineCorePQLift A H
      (Sum.inl (Sum.inl (Sum.inl j)))).property
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, FinePartition.Step1.step1AmbientShear_apply,
    map_add, Finsupp.add_apply,
    FinePartition.SevenBlockData.step1YZPostBasis26CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup S H _,
    FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap_apply_eq_zero S H _ _
      (by intro u; simp [Basis26.PureLeft.a7Index,
        Basis26.FourthRow.fullA7DeltaOnePIndex]),
    add_zero]
  rw [LinearEquiv.trans_apply, hstep, LinearEquiv.trans_apply, hstepZ,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [Basis26.FourthRow.fullA7DeltaOnePIndex]
  rw [S.a7MatchedCoordinateEquiv_apply_nonDeltaP]
  change
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A H
          (((FinePartition.CorePQLift.fineCorePQLift A H
            (Sum.inl (Sum.inl (Sum.inl j))) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)))
        (S.fullA2FineMatchedPIndex H
          (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) = 1
  rw [S.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate A hnormal hUsup H]
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_coreP]
  have hp :
      NormalForm.BlockCount.corePProj A U
          (((FinePartition.CorePQLift.fineCorePQLift A H
            (Sum.inl (Sum.inl (Sum.inl j))) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)) =
        H.pBasis (FinePartition.delta1PIndex H j) := by
    change FinePartition.A8.corePRead A
        (FinePartition.A8.correctionFamily A H j) =
      H.pBasis (FinePartition.delta1PIndex H j)
    exact FinePartition.A8.corePRead_correctionFamily A H j
  rw [hp]
  simp [FinePartition.delta1PIndex]

end Grassmann.Pseudorandom
