import Grassmann.Pseudorandom.Basis26.FourthRowA7.Graph
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Split

/-!
# Fourth-row A7 coordinates on the whole seventh block

Step 2 of §5.5 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006), as it appears in the fourth row (`M₄`) of basis (26). Step 2
splits the seventh Lemma A.2 block `A₇ = {z_k : k ∈ Ψ₇}` along the graph map
`f : z_{Ψ₇} → p_{Δ₀}` read off its `p_{Δ₀}` components, into
`A₇a = {z_k + p_s | k ∈ Ψ₇a, s ∈ Δ₀'}` (range of `f`) and `A₇b` (kernel of `f`). The *A7
coordinates* are the coordinates on `z_{Ψ₇} × p_{Δ₀}` after this change of coordinates (the
*A7 shear*, `FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv`), indexed by
`(Ψ₇a ⊕ Ψ₇b) ⊕ (Δ₀' ⊕ Δ₀'')`.

The fourth-row lift of the seventh Lemma A.2 block is linear on the whole `z₇` subspace (the
span of the `A₇` vectors `z_{Ψ₇}`). This file proves that its A7 coordinates
(`Basis26.FourthRow.a7LiftCoordinateMap`) are the map of equation (26)
(`Basis26.FourthRow.a7GraphSplitMap`): all `Ψ₇a ⊕ Ψ₇b` coordinates are kept, and the `Ψ₇a`
coefficients are repeated in the matched `p_{Δ₀}` coordinates. It combines the computations on
the range and kernel generators of the A7 graph map.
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

/-- Reading a `Δ₀` coordinate after the matched-core basis change is the
same as first projecting to the core-`p` axis and then reading that
coordinate in the fine-partition basis. -/
theorem FinePartition.MatchedCoreCoordinates.deltaZeroCoordinate
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2)
    (delta : H.delta0) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H x
        (Sum.inr (Sum.inl (Sum.inl
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta))))))) =
      FinePartition.Wiring.finePartitionDelta0Proj H
        (Finsupp.comapDomain
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
          x
          (Function.Injective.injOn
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)))
        delta := by
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  unfold FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates
    FinePartition.MatchedCoreCoordinates.changeCoreBases
    FinePartition.Wiring.finePartitionDelta0Proj
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
  apply congrArg (fun p : NormalForm.BlockCount.CoreP A =>
    H.pBasis.repr p
      (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta))))))
  ext p
  rfl

/-- The right component of the A7 shear on the matched coordinate space: the A7 coefficient
coordinates of a matched coordinate vector. It is a named definition so that the nested
coordinate equivalences are elaborated once. -/
noncomputable def Basis26.FourthRow.a7RightProjection :
    (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) →ₗ[F2]
      (S.a7CoefficientIndex H →₀ F2) :=
  (LinearMap.snd F2 _ _).comp
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2).toLinearMap.comp
      (S.a7MatchedCoordinateEquiv H).toLinearMap)

/-- The A7 right projection applies the A7 coefficient coordinate change to the `Z7 ⊕ Δ₀` part of
its input. -/
theorem Basis26.FourthRow.a7RightProjection_apply
    (x : FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) :
    Basis26.FourthRow.a7RightProjection A S H x =
      S.a7CoefficientCoordinateEquiv H
        (Finsupp.sumFinsuppLEquivProdFinsupp F2
          (Finsupp.sumFinsuppLEquivProdFinsupp F2
            (Finsupp.equivMapDomain (S.separateA7CoefficientIndexEquiv H) x)).2) := by
  unfold Basis26.FourthRow.a7RightProjection
    FinePartition.SevenBlockData.a7MatchedCoordinateEquiv
  simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  rw [LinearEquiv.apply_symm_apply]

/-- The matched core `σ` term of a seventh-block basis vector has no `Z7` component, and its
`Δ₀` part is the `Δ₀` projection of the core-`p` part of the A7 coefficient lift. -/
theorem Basis26.FourthRow.a7RightProjection_coreSigma (k : Fin S.n7) :
    Basis26.FourthRow.a7RightProjection A S H
        (Finsupp.mapDomain Sum.inl
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
            (Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr k))))) =
      S.a7CoefficientCoordinateEquiv H
        (0, FinePartition.Wiring.finePartitionDelta0Proj H
          (NormalForm.BlockCount.corePProjOnFourth A hPairDis
            (Basis26.FourthRow.a7CoefficientLift A S H
              (S.z7CoordinateBasis k)))) := by
  refine (Basis26.FourthRow.a7RightProjection_apply A S H _).trans ?_
  apply congrArg (S.a7CoefficientCoordinateEquiv H)
  apply Prod.ext
  · ext z7
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    cases hj
  · ext delta
    simp [FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv]
    let sigma := Basis26.FourthRow.a2CoreSigma A S H (Sum.inr (Sum.inr k))
    let deltaIndex :
        FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H :=
      Sum.inr (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta))))))
    have hhead :
        (FinePartition.Wiring.fiveBlockHeadEquiv
          H.delta0 H.delta1 H.deltaTail H.omega1 H.omega2).symm (Sum.inl delta) =
          Sum.inl (Sum.inl (Sum.inl (Sum.inl delta))) := rfl
    calc
      (Finsupp.mapDomain Sum.inl
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H sigma))
          (Sum.inl (Sum.inr (Sum.inl (Sum.inl
            ((FinePartition.Wiring.fiveBlockHeadEquiv
              H.delta0 H.delta1 H.deltaTail H.omega1 H.omega2).symm
                (Sum.inl delta)))))) =
        FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H sigma
          deltaIndex := by
            rw [hhead]
            dsimp only [deltaIndex]
            exact Finsupp.mapDomain_apply_of_injective
              (f := fun j :
                FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H =>
                  (Sum.inl j :
                    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H))
              (fun _ _ h => Sum.inl.inj h)
              (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H sigma)
              _
      _ = FinePartition.Wiring.finePartitionDelta0Proj H
          (Finsupp.comapDomain
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
            sigma
            (Function.Injective.injOn
              (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)))
          delta :=
        FinePartition.MatchedCoreCoordinates.deltaZeroCoordinate A H sigma delta
      _ = _ := by
        dsimp only [sigma]
        rw [Basis26.FourthRow.a7CoefficientLift_apply_basis]
        rfl

/-- The A7 coordinates of the fourth-row lift of a `z₇` vector: its `z₇` coordinates together
with the `Δ₀` projection of the core-`p` part of its coefficient lift, under the A7 coefficient
coordinate change. -/
noncomputable def Basis26.FourthRow.a7LiftCoordinateMap :
    S.z7Submodule →ₗ[F2] (S.a7CoefficientIndex H →₀ F2) :=
  (S.a7CoefficientCoordinateEquiv H).toLinearMap.comp
    (S.z7CoordinateBasis.repr.toLinearMap.prod
      ((FinePartition.Wiring.finePartitionDelta0Proj H).comp
        ((NormalForm.BlockCount.corePProjOnFourth A hPairDis).comp
          (Basis26.FourthRow.a7CoefficientLift A S H))))

/-- `a7LiftCoordinateMap` evaluated at `z`. -/
theorem Basis26.FourthRow.a7LiftCoordinateMap_apply (z : S.z7Submodule) :
    Basis26.FourthRow.a7LiftCoordinateMap A S H z =
      S.a7CoefficientCoordinateEquiv H
        (S.z7CoordinateBasis.repr z,
          FinePartition.Wiring.finePartitionDelta0Proj H
            (NormalForm.BlockCount.corePProjOnFourth A hPairDis
              (Basis26.FourthRow.a7CoefficientLift A S H z))) := by
  rfl

/-- The coordinate row prescribed by equation (26) for an A7 range or kernel basis index: a
range index `j` gives the `Ψ₇a` coordinate `j` plus the matched `p_{Δ₀}` coordinate `j`; a kernel
index gives its `Ψ₇b` coordinate. -/
def Basis26.FourthRow.a7GraphCoordinate
    (j : S.a7DomainIndex H) : S.a7CoefficientIndex H →₀ F2 :=
  match j with
  | Sum.inl range =>
      (Finsupp.single (Sum.inl (Sum.inl range)) 1 :
          S.a7CoefficientIndex H →₀ F2) +
        (Finsupp.single (Sum.inr (Sum.inl range)) 1 :
          S.a7CoefficientIndex H →₀ F2)
  | Sum.inr kernel =>
      (Finsupp.single (Sum.inl (Sum.inr kernel)) 1 :
        S.a7CoefficientIndex H →₀ F2)

/-- The A7 map of equation (26), defined on the range/kernel basis of the `z₇` subspace by
`a7GraphCoordinate`: it keeps all `Ψ₇a ⊕ Ψ₇b` coordinates and repeats the `Ψ₇a` coefficients in
the matched `p_{Δ₀}` coordinates. -/
noncomputable def Basis26.FourthRow.a7GraphSplitMap :
    S.z7Submodule →ₗ[F2] (S.a7CoefficientIndex H →₀ F2) :=
  (S.a7DomainSplitBasis H).constr F2 fun j =>
    Basis26.FourthRow.a7GraphCoordinate A S H j

/-- `a7LiftCoordinateMap` sends the `j`-th A7 range generator to its `Ψ₇a` coordinate plus its
matched `p_{Δ₀}` coordinate. -/
theorem Basis26.FourthRow.a7LiftCoordinateMap_apply_range
    (j : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.a7LiftCoordinateMap A S H (S.a7RangeVector H j) =
      ((Finsupp.single (Sum.inl (Sum.inl j)) 1 +
          Finsupp.single (Sum.inr (Sum.inl j)) 1) :
        S.a7CoefficientIndex H →₀ F2) := by
  rw [Basis26.FourthRow.a7LiftCoordinateMap_apply]
  exact Basis26.FourthRow.a7CoefficientCoordinateEquiv_apply_rangeLift A S H j

/-- `a7LiftCoordinateMap` sends the `j`-th A7 kernel generator to its `Ψ₇b` coordinate. -/
theorem Basis26.FourthRow.a7LiftCoordinateMap_apply_kernel
    (j : Fin (S.a7KernelRank H)) :
    Basis26.FourthRow.a7LiftCoordinateMap A S H (S.a7KernelVector H j) =
      (Finsupp.single (Sum.inl (Sum.inr j)) 1 :
        S.a7CoefficientIndex H →₀ F2) := by
  rw [Basis26.FourthRow.a7LiftCoordinateMap_apply]
  exact Basis26.FourthRow.a7CoefficientCoordinateEquiv_apply_kernelLift A S H j

/-- `a7GraphSplitMap` takes the same value as `a7LiftCoordinateMap` on a range generator. -/
theorem Basis26.FourthRow.a7GraphSplitMap_apply_range
    (j : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.a7GraphSplitMap A S H (S.a7RangeVector H j) =
      ((Finsupp.single (Sum.inl (Sum.inl j)) 1 +
          Finsupp.single (Sum.inr (Sum.inl j)) 1) :
        S.a7CoefficientIndex H →₀ F2) := by
  calc
    _ = Basis26.FourthRow.a7GraphSplitMap A S H
          (S.a7DomainSplitBasis H (Sum.inl j)) := by
      exact congrArg (Basis26.FourthRow.a7GraphSplitMap A S H)
        (S.a7DomainSplitBasis_apply_range H j).symm
    _ = _ := by
      exact (S.a7DomainSplitBasis H).constr_basis F2 _ (Sum.inl j)

/-- `a7GraphSplitMap` takes the same value as `a7LiftCoordinateMap` on a kernel generator. -/
theorem Basis26.FourthRow.a7GraphSplitMap_apply_kernel
    (j : Fin (S.a7KernelRank H)) :
    Basis26.FourthRow.a7GraphSplitMap A S H (S.a7KernelVector H j) =
      (Finsupp.single (Sum.inl (Sum.inr j)) 1 :
        S.a7CoefficientIndex H →₀ F2) := by
  calc
    _ = Basis26.FourthRow.a7GraphSplitMap A S H
          (S.a7DomainSplitBasis H (Sum.inr j)) := by
      exact congrArg (Basis26.FourthRow.a7GraphSplitMap A S H)
        (S.a7DomainSplitBasis_apply_kernel H j).symm
    _ = _ := by
      exact (S.a7DomainSplitBasis H).constr_basis F2 _ (Sum.inr j)

/-- `a7LiftCoordinateMap` and `a7GraphSplitMap` agree on every vector of the range/kernel
basis. -/
theorem Basis26.FourthRow.a7LiftCoordinateMap_eq_on_splitBasis
    (j : S.a7DomainIndex H) :
    Basis26.FourthRow.a7LiftCoordinateMap A S H (S.a7DomainSplitBasis H j) =
      Basis26.FourthRow.a7GraphSplitMap A S H (S.a7DomainSplitBasis H j) := by
  rcases j with range | kernel
  · calc
      _ = Basis26.FourthRow.a7LiftCoordinateMap A S H
            (S.a7RangeVector H range) := by
        exact congrArg (Basis26.FourthRow.a7LiftCoordinateMap A S H)
          (S.a7DomainSplitBasis_apply_range H range)
      _ = Basis26.FourthRow.a7GraphSplitMap A S H
            (S.a7RangeVector H range) :=
        (Basis26.FourthRow.a7LiftCoordinateMap_apply_range A S H range).trans
          (Basis26.FourthRow.a7GraphSplitMap_apply_range A S H range).symm
      _ = _ := by
        exact congrArg (Basis26.FourthRow.a7GraphSplitMap A S H)
          (S.a7DomainSplitBasis_apply_range H range).symm
  · calc
      _ = Basis26.FourthRow.a7LiftCoordinateMap A S H
            (S.a7KernelVector H kernel) := by
        exact congrArg (Basis26.FourthRow.a7LiftCoordinateMap A S H)
          (S.a7DomainSplitBasis_apply_kernel H kernel)
      _ = Basis26.FourthRow.a7GraphSplitMap A S H
            (S.a7KernelVector H kernel) :=
        (Basis26.FourthRow.a7LiftCoordinateMap_apply_kernel A S H kernel).trans
          (Basis26.FourthRow.a7GraphSplitMap_apply_kernel A S H kernel).symm
      _ = _ := by
        exact congrArg (Basis26.FourthRow.a7GraphSplitMap A S H)
          (S.a7DomainSplitBasis_apply_kernel H kernel).symm

/-- On the whole `z₇` subspace, the A7 coordinates of the lift are given by the map of equation
(26): `a7LiftCoordinateMap = a7GraphSplitMap`. -/
theorem Basis26.FourthRow.a7LiftCoordinateMap_eq_graphSplitMap :
    Basis26.FourthRow.a7LiftCoordinateMap A S H =
      Basis26.FourthRow.a7GraphSplitMap A S H := by
  apply (S.a7DomainSplitBasis H).ext
  intro j
  exact Basis26.FourthRow.a7LiftCoordinateMap_eq_on_splitBasis A S H j

end

end Grassmann.Pseudorandom
