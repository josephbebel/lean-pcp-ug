import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientBasis

/-!
# Fourth-kernel ambient basis

The complete A8--A13 basis is already constructed inside the post-A2
fourth-row kernel.  This leaf includes that family in the full form-(18)
coefficient ambient and extends it once to a basis.  Thus later M4 coordinate
proofs can read A8--A13 as genuine coordinate axes instead of recovering them
indirectly from separate matched `p` and `q` coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Local short name for the general Appendix A.3 partition type.  Keeping it
here avoids an import cycle through the later routing-source module. -/
abbrev Basis26.FourthKernelAmbientBasis.FourthKernelFinePartition
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :=
  FinePartition.TriangularPartition
    (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
    (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
    (NormalForm.BlockCount.corePQBlock A hPairDis)

/-- The complete A8--A13 family included in the full form-(18) coefficient
ambient. -/
noncomputable def Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FourthKernelAmbientBasis.FourthKernelFinePartition A hPairDis) :
    Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U :=
  let S := NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis
  S.subtype ∘ Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace A H

/-- The included A8--A13 family stays linearly independent in the full
coefficient ambient. -/
theorem Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FourthKernelAmbientBasis.FourthKernelFinePartition A hPairDis) :
    LinearIndependent F2
      (Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace A H) := by
  let S := NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis
  let : AddCommGroup ↥S := Submodule.addCommGroup S
  have independent :=
    @Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace_linearIndependent
      i l A U hPairDis H
  exact independent.map' S.subtype (Submodule.ker_subtype S)

/-- The complement index chosen when extending A8--A13 to the full coefficient
ambient.  Its implementation is intentionally hidden from paper-facing
statements; only the distinguished left summand has semantic meaning. -/
abbrev Basis26.FourthKernelAmbientBasis.FourthKernelAmbientComplementIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FourthKernelAmbientBasis.FourthKernelFinePartition A hPairDis) :=
  Module.Basis.sumExtendIndex
    (Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace_linearIndependent
      A H)

/-- A basis of the full form-(18) coefficient ambient whose left summand is
exactly the complete A8--A13 fourth-row kernel basis. -/
noncomputable def Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FourthKernelAmbientBasis.FourthKernelFinePartition A hPairDis) :
    Module.Basis
      (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H ⊕
        Basis26.FourthKernelAmbientBasis.FourthKernelAmbientComplementIndex A H)
      F2 (NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U) :=
  Module.Basis.sumExtend
    (Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace_linearIndependent
      A H)

/-- Exact coordinate-axis law for every A8--A13 generator in the extended
ambient basis. -/
theorem Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis_apply_kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FourthKernelAmbientBasis.FourthKernelFinePartition A hPairDis)
    (s : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) :
    Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis A H (Sum.inl s) =
      Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace A H s := by
  rw [Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis, Module.Basis.sumExtend,
    Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
  rfl

/-- Reading an A8--A13 generator in the adapted ambient basis gives its
distinguished coordinate and no complement coordinates. -/
theorem Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis_repr_kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FourthKernelAmbientBasis.FourthKernelFinePartition A hPairDis)
    (s : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) :
    (Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis A H).repr
        (Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace A H s) =
      Finsupp.single (Sum.inl s) 1 := by
  rw [← Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis_apply_kernel A H s]
  exact (Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis A H).repr_self (Sum.inl s)

section CoordinateProjection

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (H : Basis26.FourthKernelAmbientBasis.FourthKernelFinePartition A hPairDis)

/-- The coefficient space on the distinguished A8--A13 axes. -/
abbrev Basis26.FourthKernelAmbientBasis.FourthKernelCoordinateSpace :=
  Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2

/-- Project full ambient coefficients onto the distinguished A8--A13
coordinates of the adapted basis. -/
noncomputable def Basis26.FourthKernelAmbientBasis.fourthKernelAmbientCoordinateProjection :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U →ₗ[F2]
      Basis26.FourthKernelAmbientBasis.FourthKernelCoordinateSpace A H :=
  (Finsupp.lcomapDomain (M := F2) Sum.inl Sum.inl_injective).comp
    (Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis A H).repr.toLinearMap

/-- Every genuine A8--A13 generator is read as exactly its own distinguished
ambient coordinate. -/
theorem Basis26.FourthKernelAmbientBasis.fourthKernelAmbientCoordinateProjection_apply
    (s : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) :
    Basis26.FourthKernelAmbientBasis.fourthKernelAmbientCoordinateProjection A H
        (Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace A H s) =
      Finsupp.single s 1 := by
  apply Finsupp.ext
  intro t
  change
    (Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis A H).repr
        (Basis26.FourthKernelAmbientBasis.fourthKernelBasisInFullCoefficientSpace A H s) (Sum.inl t) =
      Finsupp.single s 1 t
  rw [Basis26.FourthKernelAmbientBasis.fourthKernelAmbientBasis_repr_kernel]
  classical
  by_cases h : s = t
  · subst t
    simp
  · simp [h]

end CoordinateProjection

end Grassmann.Pseudorandom
