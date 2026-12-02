import Grassmann.Pseudorandom.Basis26.FourthRowA7.Aggregate

/-!
# Fourth-row A7 coordinates after the A7 shear

Step 2 of §5.5 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006), in the fourth row (`M₄`) of basis (26). The *A7 shear* is the
Step 2 change of coordinates on `z_{Ψ₇} × p_{Δ₀}` that splits the seventh Lemma A.2 block
`A₇ = {z_k : k ∈ Ψ₇}` along its graph map into `A₇a` and `A₇b`.

Before the A7 shear, the fourth-row lift of the seventh block is its matched core `σ` term plus
its clean `Z7` pivot (the `z_{Ψ₇}` coordinate vector without `σ(·)` terms). This file shows
that the A7 right projection (`Basis26.FourthRow.a7RightProjection`, the
`z_{Ψ₇} × p_{Δ₀}` component after the shear) of the matched coordinates of the lift is the
graph map `Basis26.FourthRow.a7GraphSplitMap` of equation (26)
(`Basis26.FourthRow.a7RightProjection_comp_inputMap`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
variable {hPairDis :
  Disjoint
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
variable (S : FinePartition.SevenBlockData A hPairDis)
variable (H : Basis26.FinePartition A hPairDis)

/-- A vector supported on the `z₇` coordinates has A7 right projection equal to its A7
coefficient coordinates with zero `Δ₀` part. -/
theorem Basis26.FourthRow.a7RightProjection_z7 (z7 : Fin S.n7 →₀ F2) :
    Basis26.FourthRow.a7RightProjection A S H
        (Finsupp.mapDomain (S.fullA2Z7Index H) z7) =
      S.a7CoefficientCoordinateEquiv H (z7, 0) := by
  change
    (Finsupp.sumFinsuppLEquivProdFinsupp F2
      (S.a7MatchedCoordinateEquiv H
        (Finsupp.mapDomain (S.fullA2Z7Index H) z7))).2 = _
  rw [S.a7MatchedCoordinateEquiv_z7]
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]

/-- On a seventh-block basis vector, the A7 right projection of the matched coordinates of the
lift is the graph coordinate `a7GraphSplitMap` of equation (26). -/
theorem Basis26.FourthRow.a7RightProjection_inputBasis
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (k : Fin S.n7) :
    Basis26.FourthRow.a7RightProjection A S H
        (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup
          (S.z7CoordinateBasis k)) =
      Basis26.FourthRow.a7GraphSplitMap A S H (S.z7CoordinateBasis k) := by
  change Basis26.FourthRow.a7RightProjection A S H
      (S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Basis26.FourthRow.a7CoefficientLift A S H (S.z7CoordinateBasis k))) = _
  calc
    _ = Basis26.FourthRow.a7RightProjection A S H
        (Finsupp.mapDomain Sum.inl
            (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
              (Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr k)))) +
          Finsupp.single (Sum.inr (Sum.inr k)) 1) :=
      congrArg (Basis26.FourthRow.a7RightProjection A S H)
        (Basis26.FourthRow.fullA2FineMatchedCoordinates_a7Basis
          A S H hnormal hUsup k)
    _ = _ := by
      have hz7 :
          (Finsupp.single (Sum.inr (Sum.inr k)) 1 :
              FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) =
            Finsupp.mapDomain (S.fullA2Z7Index H)
              (S.z7CoordinateBasis.repr (S.z7CoordinateBasis k)) := by
        rw [S.z7CoordinateBasis.repr_self, Finsupp.mapDomain_single]
        rfl
      have hpure :
          Basis26.FourthRow.a7RightProjection A S H
              (Finsupp.single (Sum.inr (Sum.inr k)) 1) =
            S.a7CoefficientCoordinateEquiv H
              (S.z7CoordinateBasis.repr (S.z7CoordinateBasis k), 0) := by
        calc
          _ = Basis26.FourthRow.a7RightProjection A S H
                (Finsupp.mapDomain (S.fullA2Z7Index H)
                  (S.z7CoordinateBasis.repr (S.z7CoordinateBasis k))) :=
            congrArg (Basis26.FourthRow.a7RightProjection A S H) hz7
          _ = _ := Basis26.FourthRow.a7RightProjection_z7 A S H _
      calc
        _ = Basis26.FourthRow.a7RightProjection A S H
              (Finsupp.mapDomain Sum.inl
                (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
                  (Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr k))))) +
            Basis26.FourthRow.a7RightProjection A S H
              (Finsupp.single (Sum.inr (Sum.inr k)) 1) :=
          LinearMap.map_add (Basis26.FourthRow.a7RightProjection A S H) _ _
        _ = S.a7CoefficientCoordinateEquiv H
              (0, FinePartition.Wiring.finePartitionDelta0Proj H
                (NormalForm.BlockCount.corePProjOnFourth A hPairDis
                  (Basis26.FourthRow.a7CoefficientLift A S H
                    (S.z7CoordinateBasis k)))) +
            S.a7CoefficientCoordinateEquiv H
              (S.z7CoordinateBasis.repr (S.z7CoordinateBasis k), 0) :=
          congrArg₂ (fun x y => x + y)
            (Basis26.FourthRow.a7RightProjection_coreSigma A S H k) hpure
        _ =
          S.a7CoefficientCoordinateEquiv H
            (S.z7CoordinateBasis.repr (S.z7CoordinateBasis k),
              FinePartition.Wiring.finePartitionDelta0Proj H
                (NormalForm.BlockCount.corePProjOnFourth A hPairDis
                  (Basis26.FourthRow.a7CoefficientLift A S H
                    (S.z7CoordinateBasis k)))) := by
          calc
            _ = S.a7CoefficientCoordinateEquiv H
                ((0, FinePartition.Wiring.finePartitionDelta0Proj H
                    (NormalForm.BlockCount.corePProjOnFourth A hPairDis
                      (Basis26.FourthRow.a7CoefficientLift A S H
                        (S.z7CoordinateBasis k)))) +
                  (S.z7CoordinateBasis.repr (S.z7CoordinateBasis k), 0)) :=
              (map_add (S.a7CoefficientCoordinateEquiv H) _ _).symm
            _ = _ := by
              simp
        _ = Basis26.FourthRow.a7LiftCoordinateMap A S H
              (S.z7CoordinateBasis k) :=
          (Basis26.FourthRow.a7LiftCoordinateMap_apply A S H _).symm
        _ = Basis26.FourthRow.a7GraphSplitMap A S H
              (S.z7CoordinateBasis k) :=
          LinearMap.congr_fun
            (Basis26.FourthRow.a7LiftCoordinateMap_eq_graphSplitMap A S H) _

/-- On the whole `z₇` subspace, the A7 right projection of the matched coordinates of the lift is
the graph map `a7GraphSplitMap` of equation (26). -/
theorem Basis26.FourthRow.a7RightProjection_comp_inputMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    (Basis26.FourthRow.a7RightProjection A S H).comp
        (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup) =
      Basis26.FourthRow.a7GraphSplitMap A S H := by
  apply S.z7CoordinateBasis.ext
  intro k
  exact Basis26.FourthRow.a7RightProjection_inputBasis
    A S H hnormal hUsup k

end

end Grassmann.Pseudorandom
