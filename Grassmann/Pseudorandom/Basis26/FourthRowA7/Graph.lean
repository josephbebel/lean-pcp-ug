import Grassmann.Pseudorandom.Basis26.FourthRow.A2Decomposition
import Grassmann.Pseudorandom.FinePartition.A7.DomainCoordinates

/-!
# Fourth-row A7 graph coordinates

Step 2 of §5.5 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006), in the fourth row (`M₄`) of basis (26). Step 2 writes the seventh
Lemma A.2 block `A₇ = {z_k : k ∈ Ψ₇}` as a graph over its `z_{Ψ₇}` coordinates with values in
the `p_{Δ₀}` coordinates (the *A7 graph map*), and splits it into `A₇a` (lifts of a basis of
the range, indexed by `Ψ₇a`, paired with `Δ₀'`) and `A₇b` (a basis of the kernel, indexed by
`Ψ₇b`). The *A7 shear* is the resulting change of coordinates on `z_{Ψ₇} × p_{Δ₀}`
(`FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv`).

The seventh displayed Lemma A.2 block (the `z₇` subspace, spanned by `z_{Ψ₇}`) is lifted
linearly into the fourth-row coefficient space (`Basis26.FourthRow.a7CoefficientLift`). Before
the A7 shear, the lift is its matched core `σ` term plus the clean `Z7` coordinate vector (the
`z_{Ψ₇}` coordinate vector without `σ(·)` terms), and its matched `p_{Δ₀}` coordinates are the
A7 graph map from which the A7 range/kernel basis is built. Consequently a range-basis vector
has exactly the paired live `Ψ₇a` and `Δ₀'` coordinates of equation (26), and a kernel-basis
vector has exactly its static `Ψ₇b` coordinate.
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
variable (H :
  FinePartition.TriangularPartition
    (K := F2) (P := NormalForm.BlockCount.CoreP A)
    (Q := NormalForm.BlockCount.CoreQ A)
    (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
    (NormalForm.BlockCount.corePQBlock A hPairDis))

/-- The linear lift of the `z₇` subspace into the fourth-row coefficient submodule, defined on
the basis `z7CoordinateBasis` by the Lemma A.2 coefficient lifts of the seventh block. -/
noncomputable def Basis26.FourthRow.a7CoefficientLift :
    S.z7Submodule →ₗ[F2]
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis :=
  S.z7CoordinateBasis.constr F2 fun k =>
    S.a2CoefficientLift H (Sum.inr (Sum.inr k))

/-- The seventh-block lift on a basis vector is the corresponding Lemma A.2 coefficient lift. -/
theorem Basis26.FourthRow.a7CoefficientLift_apply_basis
    (k : Fin S.n7) :
    Basis26.FourthRow.a7CoefficientLift A S H (S.z7CoordinateBasis k) =
      S.a2CoefficientLift H (Sum.inr (Sum.inr k)) := by
  exact S.z7CoordinateBasis.constr_basis F2
    (fun j => S.a2CoefficientLift H (Sum.inr (Sum.inr j))) k

/-- Before the A7 shear, the lift of a seventh-block basis vector has matched coordinates equal to
its matched core `σ` vector plus the clean `Z7` coordinate vector. -/
theorem Basis26.FourthRow.fullA2FineMatchedCoordinates_a7Basis
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (k : Fin S.n7) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Basis26.FourthRow.a7CoefficientLift A S H (S.z7CoordinateBasis k)) =
      Finsupp.mapDomain Sum.inl
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
            (Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr k)))) +
        Finsupp.single (Sum.inr (Sum.inr k)) 1 := by
  rw [Basis26.FourthRow.a7CoefficientLift_apply_basis]
  rw [Basis26.FourthRow.fullA2FineMatchedCoordinateEquiv_a2CoefficientLift
    (A := A) (U := U) (hPairDis := hPairDis) hnormal hUsup S H
      (Sum.inr (Sum.inr k))]
  simp [Basis26.FourthRow.cleanA2Row, Basis26.FourthRow.a2SigmaYTail]

/-- The matched coordinates, before the A7 shear, of the seventh-block lift, as a linear map on
the `z₇` subspace. -/
noncomputable def Basis26.FourthRow.a7FineMatchedInputMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    S.z7Submodule →ₗ[F2]
      (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) :=
  (S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H).toLinearMap.comp
    ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis).subtype.comp (Basis26.FourthRow.a7CoefficientLift A S H))

/-- The matched core `σ` term of the seventh-block lift, as a linear map on the `z₇` subspace. -/
noncomputable def Basis26.FourthRow.a7MatchedCoreSigmaMap :
    S.z7Submodule →ₗ[F2]
      (FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H →₀ F2) :=
  S.z7CoordinateBasis.constr F2 fun k =>
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
      (Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr k)))

/-- `a7MatchedCoreSigmaMap` on a `Z7` basis vector is the matched core `σ` term of that vector. -/
theorem Basis26.FourthRow.a7MatchedCoreSigmaMap_apply_basis (k : Fin S.n7) :
    Basis26.FourthRow.a7MatchedCoreSigmaMap A S H (S.z7CoordinateBasis k) =
      FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
        (Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr k))) := by
  exact S.z7CoordinateBasis.constr_basis F2
    (fun j => FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
      (Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr j)))) k

/-- Before the A7 shear, the matched coordinates of the seventh-block lift are its matched core
`σ` term plus the clean `Z7` coordinate vector, as linear maps on the `z₇` subspace. -/
theorem Basis26.FourthRow.a7FineMatchedInputMap_eq_sigma_add_z7
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup =
      (Finsupp.lmapDomain F2 F2 Sum.inl).comp
          (Basis26.FourthRow.a7MatchedCoreSigmaMap A S H) +
        (Finsupp.lmapDomain F2 F2 (fun k => Sum.inr (Sum.inr k))).comp
          S.z7CoordinateBasis.repr.toLinearMap := by
  apply S.z7CoordinateBasis.ext
  intro k
  change
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Basis26.FourthRow.a7CoefficientLift A S H (S.z7CoordinateBasis k)) = _
  calc
    _ = Finsupp.mapDomain Sum.inl
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
            (Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr k)))) +
        Finsupp.single (Sum.inr (Sum.inr k)) 1 :=
      Basis26.FourthRow.fullA2FineMatchedCoordinates_a7Basis
        A S H hnormal hUsup k
    _ = _ := by
      change _ =
        Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.a7MatchedCoreSigmaMap A S H
              (S.z7CoordinateBasis k)) +
          Finsupp.mapDomain (fun j => Sum.inr (Sum.inr j))
            (S.z7CoordinateBasis.repr (S.z7CoordinateBasis k))
      have hsigma :=
        Basis26.FourthRow.a7MatchedCoreSigmaMap_apply_basis A S H k
      have hright :
          (Finsupp.single (Sum.inr (Sum.inr k)) 1 :
            FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) =
            Finsupp.mapDomain (fun j : Fin S.n7 =>
              (Sum.inr (Sum.inr j) :
                FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H))
              (S.z7CoordinateBasis.repr (S.z7CoordinateBasis k)) := by
        rw [S.z7CoordinateBasis.repr_self, Finsupp.mapDomain_single]
      exact congrArg₂ (fun x y => x + y)
        (congrArg (Finsupp.mapDomain Sum.inl) hsigma.symm) hright

/-- The `p_{Δ₀}` coordinates of the seventh-block lift are the graph map from which the A7
range/kernel basis is built. -/
theorem Basis26.FourthRow.a7CoefficientLift_deltaZeroMap :
    (FinePartition.Wiring.finePartitionDelta0Proj H).comp
        ((NormalForm.BlockCount.corePProjOnFourth A hPairDis).comp
          (Basis26.FourthRow.a7CoefficientLift A S H)) =
      S.a7CoefficientGraphMap H := by
  apply S.z7CoordinateBasis.ext
  intro k
  simp only [LinearMap.comp_apply,
    Basis26.FourthRow.a7CoefficientLift_apply_basis]
  rw [FinePartition.SevenBlockData.a7CoefficientGraphMap_apply_basis]
  rw [FinePartition.SevenBlockData.a7CoefficientGraphValue]
  rfl

/-- In the A7 coefficient coordinates, the lift of the `j`-th range-basis vector is the sum of
its `Ψ₇a` coordinate and its matched `p_{Δ₀}` coordinate (equation (26)). -/
theorem Basis26.FourthRow.a7CoefficientCoordinateEquiv_apply_rangeLift
    (j : Fin (S.a7RangeRank H)) :
    S.a7CoefficientCoordinateEquiv H
        (S.z7CoordinateBasis.repr (S.a7RangeVector H j),
          FinePartition.Wiring.finePartitionDelta0Proj H
            (NormalForm.BlockCount.corePProjOnFourth A hPairDis
              (Basis26.FourthRow.a7CoefficientLift A S H
                (S.a7RangeVector H j)))) =
      Finsupp.single (Sum.inl (Sum.inl j)) 1 +
        Finsupp.single (Sum.inr (Sum.inl j)) 1 := by
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  have hdelta :
    FinePartition.Wiring.finePartitionDelta0Proj H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis
          (Basis26.FourthRow.a7CoefficientLift A S H (S.a7RangeVector H j))) =
      S.a7CoefficientGraphMap H (S.a7RangeVector H j) :=
    LinearMap.congr_fun
      (Basis26.FourthRow.a7CoefficientLift_deltaZeroMap A S H) _
  calc
    _ = S.a7CoefficientCoordinateEquiv H
          (S.z7CoordinateBasis.repr (S.a7RangeVector H j),
            S.a7CoefficientGraphMap H (S.a7RangeVector H j)) := by
      exact congrArg (S.a7CoefficientCoordinateEquiv H) (Prod.ext rfl hdelta)
    _ = _ := by
      unfold FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv
        FinePartition.SevenBlockData.a7RangeVector
      exact FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_image
        S.z7CoordinateBasis (S.a7CoefficientGraphMap H) j

/-- The lift of the `j`-th kernel-basis vector has zero graph value, so in the A7 coefficient
coordinates it is its static `Ψ₇b` coordinate (equation (26)). -/
theorem Basis26.FourthRow.a7CoefficientCoordinateEquiv_apply_kernelLift
    (j : Fin (S.a7KernelRank H)) :
    S.a7CoefficientCoordinateEquiv H
        (S.z7CoordinateBasis.repr (S.a7KernelVector H j),
          FinePartition.Wiring.finePartitionDelta0Proj H
            (NormalForm.BlockCount.corePProjOnFourth A hPairDis
              (Basis26.FourthRow.a7CoefficientLift A S H
                (S.a7KernelVector H j)))) =
      Finsupp.single (Sum.inl (Sum.inr j)) 1 := by
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  have hdelta :
      FinePartition.Wiring.finePartitionDelta0Proj H
          (NormalForm.BlockCount.corePProjOnFourth A hPairDis
            (Basis26.FourthRow.a7CoefficientLift A S H
              (S.a7KernelVector H j))) = 0 := by
    calc
      _ = S.a7CoefficientGraphMap H (S.a7KernelVector H j) :=
        LinearMap.congr_fun
          (Basis26.FourthRow.a7CoefficientLift_deltaZeroMap A S H) _
      _ = 0 := by
        unfold FinePartition.SevenBlockData.a7KernelVector
        change S.a7CoefficientGraphMap H
            ((linearMapKernelFinBasis (S.a7CoefficientGraphMap H) j :
              LinearMap.ker (S.a7CoefficientGraphMap H)) : S.z7Submodule) = 0
        exact (linearMapKernelFinBasis (S.a7CoefficientGraphMap H) j).property
  calc
    _ = S.a7CoefficientCoordinateEquiv H
          (S.z7CoordinateBasis.repr (S.a7KernelVector H j), 0) := by
      exact congrArg (S.a7CoefficientCoordinateEquiv H) (Prod.ext rfl hdelta)
    _ = _ := by
      unfold FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv
        FinePartition.SevenBlockData.a7KernelVector
      exact FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureKernel
        S.z7CoordinateBasis (S.a7CoefficientGraphMap H) j

end

end Grassmann.Pseudorandom
