import Grassmann.Pseudorandom.Basis26.SecondRowZ.Range
import Grassmann.Pseudorandom.FinePartition.A7.DomainCoordinates

/-!
# The `A₇` shear on the `Z7` block

Here `Z7` is the coordinate block `z_{Ψ₇}` of the Lemma A.2 family `A₇ = {z_k : k ∈ Ψ₇}`, and
`Psi7a ⊕ Psi7b` is its split in Step 2 of §5.5 into the index sets `Ψ₇a` of `A₇a` and `Ψ₇b` of
`A₇b`. The `A₇` coefficient coordinate change (`a7CoefficientCoordinateEquiv`) restricted to the
`Z7` axis agrees with the splitting of `Z7` into its `Psi7a ⊕ Psi7b` coordinates
(`FinePartition.SevenBlockData.a7Z7Shear_eq_split`), as linear maps on all of the `Z7`
coordinate space. This is part of the construction of basis (26) in Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The `A₇` coefficient coordinate change applied to vectors of the `Z7` axis (embedded as the
left summand, with zero `Δ₀` part). -/
noncomputable def FinePartition.SevenBlockData.a7Z7Shear
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (Fin S.n7 →₀ F2) →ₗ[F2] (S.a7CoefficientIndex H →₀ F2) :=
  (S.a7CoefficientCoordinateEquiv H).toLinearMap.comp
    (LinearMap.inl F2 (Fin S.n7 →₀ F2) (H.delta0 →₀ F2))

/-- The `Z7` coordinates split by `a7DomainCoordinateEquiv` into `Psi7a ⊕ Psi7b` and placed in
the left summand of the `A₇` coefficient index. -/
noncomputable def FinePartition.SevenBlockData.a7Z7Split
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (Fin S.n7 →₀ F2) →ₗ[F2] (S.a7CoefficientIndex H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 Sum.inl).comp
    (S.a7DomainCoordinateEquiv H).toLinearMap

/-- On the whole `Z7` coordinate space, `a7Z7Shear` equals the `Psi7a ⊕ Psi7b` split
`a7Z7Split`. -/
theorem FinePartition.SevenBlockData.a7Z7Shear_eq_split
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.a7Z7Shear H = S.a7Z7Split H := by
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  apply LinearMap.ext
  intro z7
  unfold FinePartition.SevenBlockData.a7Z7Shear
    FinePartition.SevenBlockData.a7Z7Split
    FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv
    FinePartition.SevenBlockData.a7DomainCoordinateEquiv
  exact FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureDomain
    S.z7CoordinateBasis (S.a7CoefficientGraphMap H) (S.a7DomainSplitBasis H)
    (S.a7DomainSplitBasis_apply_range H) (S.a7DomainSplitBasis_apply_kernel H) z7

end Grassmann.Pseudorandom
