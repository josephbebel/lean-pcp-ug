import Grassmann.Pseudorandom.Basis26.FirstRow.PrivateStaticAtoms
import Grassmann.Pseudorandom.Basis26.SecondRow.Space
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.Basic

/-!
# The common first-three-intersection static family

The `rRows` block in equation (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*, is the basis-(26) copy of the intersection of the first three rowspaces.
This file defines its basis vectors (`rRowsStaticFamily`) and coordinate readout
(`rRowsStaticReadout`), shows that the readout of the family is the identity and that the family has
zero live coordinates (the coordinates `K₁ … K₄` that are Fourier-expanded in §7), and proves that
the family lies in each of the first three rowspaces
`(FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace`, `s = 0, 1, 2`. These facts are used to place
the shared `R` rows in the first three rows of basis (26), alongside the live blocks `K₁`, `K₂` and
`K₃`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

namespace Basis26.NormalForm

/-- The index type of the `rRows` block: `Fin` of the dimension of the intersection of the first
three rowspaces. -/
abbrev RRowsIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (_data : Basis26.NormalForm A) :=
  Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))

/-- The static coordinate of basis (26) that carries the `j`-th `rRows` vector. -/
def rRowsStaticIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (j : RRowsIndex data) :
    data.source.simultaneousStaticIndex A :=
  cleanKStaticRRowsIndex
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount j

/-- Distinct `rRows` indices give distinct static
coordinates. -/
theorem rRowsStaticIndex_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective (rRowsStaticIndex data) := by
  intro first second h
  simp only [rRowsStaticIndex, cleanKStaticRRowsIndex, Sum.inl.injEq,
    Sum.inr.injEq] at h
  exact h

/-- The basis-(26) vector at the `j`-th `rRows` coordinate. -/
noncomputable def rRowsStaticFamily
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (j : RRowsIndex data) :
    Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
  data.source.basis26StaticLiveOriginalAmbientBasis
    A data.hnormal data.hUsup (Sum.inl (rRowsStaticIndex data j))

/-- The `rRows` coordinates of a vector of the ambient space in basis (26). -/
noncomputable def rRowsStaticReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      (RRowsIndex data → F2) :=
  LinearMap.pi fun j =>
    (Finsupp.lapply (Sum.inl (rRowsStaticIndex data j))).comp
      (data.source.basis26StaticLiveOriginalAmbientBasis
        A data.hnormal data.hUsup).repr.toLinearMap

/-- The `rRows` readout of the `j`-th `rRows` vector is the unit vector `Pi.single j 1`. -/
@[simp] theorem rRowsStaticReadout_family
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (j : RRowsIndex data) :
    rRowsStaticReadout data (rRowsStaticFamily data j) = Pi.single j 1 := by
  classical
  funext target
  change (data.source.basis26StaticLiveOriginalAmbientBasis
          A data.hnormal data.hUsup).repr
      (data.source.basis26StaticLiveOriginalAmbientBasis
        A data.hnormal data.hUsup (Sum.inl (rRowsStaticIndex data j)))
      (Sum.inl (rRowsStaticIndex data target)) = _
  rw [Module.Basis.repr_self_apply]
  by_cases h : j = target
  · subst target
    simp
  · have hstatic :
        rRowsStaticIndex data j ≠ rRowsStaticIndex data target :=
      fun heq => h (rRowsStaticIndex_injective data heq)
    have hindex :
        (Sum.inl (rRowsStaticIndex data j) :
            data.source.simultaneousSplitIndex A) ≠
          Sum.inl (rRowsStaticIndex data target) :=
      fun heq => hstatic (Sum.inl.inj heq)
    simp [h, hindex]

/-- Every `rRows` basis vector has zero live coordinates. -/
theorem basis26LiveCoordinateMap_rRowsStaticFamily_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (j : RRowsIndex data) :
    data.source.basis26LiveCoordinateMap A data.hnormal data.hUsup
        (rRowsStaticFamily data j) = 0 := by
  classical
  unfold Basis26.Source.basis26LiveCoordinateMap rRowsStaticFamily
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(data.source.basis26StaticLiveOriginalAmbientBasis
    A data.hnormal data.hUsup).repr_self]
  funext live
  rw [Finsupp.linearEquivFunOnFinite_apply, Finsupp.lcomapDomain_apply,
    Finsupp.comapDomain_apply]
  simp

/-- The `rRows` family lies in the first rowspace. -/
theorem rRowsStaticFamily_mem_firstRowSpace
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (j : RRowsIndex data) :
    rRowsStaticFamily data j ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  exact data.source.firstKernelStaticBasis_mem_firstRowSpace
    A data.hnormal data.hUsup j

/-- The `rRows` family lies in the second rowspace. -/
theorem rRowsStaticFamily_mem_secondRowSpace
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (j : RRowsIndex data) :
    rRowsStaticFamily data j ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  unfold rRowsStaticFamily rRowsStaticIndex
  rw [← data.source.firstKernelStaticBasis_eq_ambientBasis
    A data.hnormal data.hUsup j]
  apply Basis26.span_secondRowBlock_le_secondRowSpace
    A data.hnormal data.hPairDis data.hUsup
  apply Submodule.subset_span
  exact Set.mem_image_of_mem _ trivial

/-- The `rRows` family lies in the third rowspace. -/
theorem rRowsStaticFamily_mem_thirdRowSpace
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (j : RRowsIndex data) :
    rRowsStaticFamily data j ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace := by
  unfold rRowsStaticFamily rRowsStaticIndex
  rw [← data.source.firstKernelStaticBasis_eq_ambientBasis
    A data.hnormal data.hUsup j,
    Basis26.originalBasis_apply_firstThree
      A data.hnormal data.hPairDis data.hUsup]
  have hx :
      NormalForm.ambientLift A data.hnormal data.hPairDis data.hUsup
          (Sum.inr j) ∈
        Submodule.comap
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) := by
    rw [Submodule.mem_comap,
      NormalForm.ambientLift_mkQ A data.hnormal data.hPairDis data.hUsup,
      Basis26.quotientBasis_apply_firstThreeKernel
        A data.hnormal data.hPairDis data.hUsup]
    exact (Module.finBasisOfFinrankEq F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) rfl j).property.2
  have hN :
      NormalForm.Assembly.generatedFactorFourwiseIntersection A ≤
        NormalForm.Assembly.generatedFactorRowSpace A 2 := by
    rw [NormalForm.Assembly.generatedFactorFourwiseIntersection]
    exact inf_le_left.trans inf_le_right
  rw [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace,
    Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hN] at hx
  exact hx

end Basis26.NormalForm

end Grassmann.Pseudorandom
