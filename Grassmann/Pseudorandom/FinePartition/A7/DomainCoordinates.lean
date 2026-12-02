import Grassmann.Pseudorandom.FinePartition.A7.CoefficientShear
import Grassmann.Pseudorandom.FinePartition.A7.PureDomainCoordinates

/-!
# A7 domain coordinates

Step 2 of Section 5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), splits the seventh Lemma A.2 block, the family
`A₇ = {z_k : k ∈ Ψ₇}` of basis (19), along the A7 graph map `f : z_{Ψ₇} → p_{Δ₀}`
(`a7CoefficientGraphMap`) into `A₇a` (lifts of a basis of `range f`, indexed by `Ψ₇a`) and
`A₇b` (a basis of `ker f`, indexed by `Ψ₇b`). This file constructs that basis of the domain
`z7Submodule` (`a7DomainSplitBasis`, with parts `Psi7a` and `Psi7b`) and the corresponding
coordinate change `a7DomainCoordinateEquiv`, used by the second and fourth rows (`M₂`, `M₄`)
of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The `j`-th `Psi7a` vector: a chosen preimage in `z7Submodule` of the `j`-th basis vector
of the range of the A7 graph map. -/
noncomputable def FinePartition.SevenBlockData.a7RangeVector
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : Fin (S.a7RangeRank H)) :
    S.z7Submodule := by
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  let f := S.a7CoefficientGraphMap H
  letI : Module.Finite F2 S.z7Submodule :=
    Module.Finite.of_basis S.z7CoordinateBasis
  letI : Module.Finite F2 (LinearMap.range f) := Module.Finite.range f
  exact linearMapRangeBasisLift f j

/-- The `j`-th `Psi7b` vector: the `j`-th vector of a chosen basis of the kernel of the A7
graph map, as an element of `z7Submodule`. -/
noncomputable def FinePartition.SevenBlockData.a7KernelVector
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : Fin (S.a7KernelRank H)) :
    S.z7Submodule := by
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  let f := S.a7CoefficientGraphMap H
  letI : Module.Finite F2 S.z7Submodule :=
    Module.Finite.of_basis S.z7CoordinateBasis
  letI : Module.Finite F2 (LinearMap.ker f) := inferInstance
  exact linearMapKernelBasisInclusion f j

/-- The basis of `z7Submodule` indexed by `Ψ₇a ⊕ Ψ₇b`: the range lifts `a7RangeVector`
together with the kernel basis `a7KernelVector`. -/
noncomputable def FinePartition.SevenBlockData.a7DomainSplitBasis
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Basis (S.a7DomainIndex H) F2 S.z7Submodule := by
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  let f := S.a7CoefficientGraphMap H
  letI : Module.Finite F2 (H.delta0 →₀ F2) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne (R := F2) (ι := H.delta0))
  letI : Module.Finite F2 S.z7Submodule :=
    Module.Finite.of_basis S.z7CoordinateBasis
  letI : Module.Finite F2 (LinearMap.range f) := Module.Finite.range f
  letI : Module.Finite F2 (LinearMap.ker f) := inferInstance
  exact NormalForm.PullbackBasis.pullbackCompletionBasis f
    (linearMapRangeBasisLift f) (linearMapKernelBasisInclusion f)
    (linearMapRangeBasisLift_projected_linearIndependent f)
    (linearMapRangeBasisLift_span f)
    (linearMapKernelBasisInclusion_linearIndependent f)
    (linearMapKernelBasisInclusion_span f)

/-- The range branch of the A7 domain basis is the chosen `Psi7a` lift. -/
theorem FinePartition.SevenBlockData.a7DomainSplitBasis_apply_range
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : Fin (S.a7RangeRank H)) :
    S.a7DomainSplitBasis H (Sum.inl j) = S.a7RangeVector H j := by
  unfold FinePartition.SevenBlockData.a7DomainSplitBasis
    FinePartition.SevenBlockData.a7RangeVector
    FinePartition.SevenBlockData.a7DomainIndex
    FinePartition.SevenBlockData.a7RangeRank
    FinePartition.SevenBlockData.a7KernelRank
  simp only [NormalForm.PullbackBasis.pullbackCompletionBasis,
    Module.Basis.mk_apply]
  rfl

/-- The kernel branch of the A7 domain basis is the chosen `Psi7b` vector. -/
theorem FinePartition.SevenBlockData.a7DomainSplitBasis_apply_kernel
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : Fin (S.a7KernelRank H)) :
    S.a7DomainSplitBasis H (Sum.inr j) = S.a7KernelVector H j := by
  unfold FinePartition.SevenBlockData.a7DomainSplitBasis
    FinePartition.SevenBlockData.a7KernelVector
    FinePartition.SevenBlockData.a7DomainIndex
    FinePartition.SevenBlockData.a7RangeRank
    FinePartition.SevenBlockData.a7KernelRank
  simp only [NormalForm.PullbackBasis.pullbackCompletionBasis,
    Module.Basis.mk_apply]
  rfl

/-- The change from the original `Fin n₇` coordinates of `z7Submodule` (basis
`z7CoordinateBasis`) to the `Psi7a ⊕ Psi7b` coordinates of `a7DomainSplitBasis`. -/
noncomputable def FinePartition.SevenBlockData.a7DomainCoordinateEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    (Fin S.n7 →₀ F2) ≃ₗ[F2] (S.a7DomainIndex H →₀ F2) :=
  S.z7CoordinateBasis.repr.symm.trans (S.a7DomainSplitBasis H).repr

end Grassmann.Pseudorandom
