import Grassmann.Pseudorandom.Basis26.FourthRow.SourceSplit
import Grassmann.Pseudorandom.Eq30.BasisCoordinates

/-!
# The fourth-row source frequency of equation (29)

In §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), the inputs of the restriction `λ₄` of `f_{=i}` to `M₄x` are split into the
variables `K₄`, on which `λ₄` is Fourier-expanded in (29) (the live coordinates), and `J₄`, held
fixed (the static coordinates). This file expresses the fourth row's original source in the
complete `K4 ⊕ Static` coefficient basis of basis (26), via
`Basis26.NormalForm.fourthCoefficientSourceMap`, which is surjective. The fourth live-coordinate
map factors through it (`fourthLiveMap_factorization`, `paperLiveMap_fourth_factorization`), and
the resulting live frequency is the clean `K4` frequency (with the `σ(·)` shifts removed) plus
the `σ` frequency on `K4 ⊕ Static` (`dualFrequencyAction_fourthLiveMap`), which is equation (29)
for the fourth row.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The fourth row's coefficient map `data.HN.coeffMap 3`, with codomain restricted to the
fourth row space `Basis26.PhysicalRowSpace A 3` inside the common generated ambient. -/
noncomputable def Basis26.NormalForm.fourthSourceToPhysical
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin idx.1 → F2) →ₗ[F2] Basis26.PhysicalRowSpace A 3 :=
  (data.HN.coeffMap 3).codRestrict
    (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace
    (by
      intro x
      rw [← data.HN.normalForm.rowSpace_eq 3]
      exact LinearMap.mem_range_self _ x)

/-- The fourth row's original source expressed in the complete `K4 ⊕ Static` coefficient basis
`liveStaticCoefficientBasis`, after the two quotients of Section 5.1. -/
noncomputable def Basis26.NormalForm.fourthCoefficientSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
        data.source.finePartition → F2) :=
  (Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
      data.source.finePartition).equivFun.toLinearMap.comp
    ((Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
        data.hUsup).comp
      data.fourthSourceToPhysical)

/-- The projection of the fourth row's complete coefficient source onto the eight row-specific
`K4` blocks of equation (29). The remaining source coordinates are the `J4` variables, which
are held fixed (not Fourier-expanded) in the first Cauchy–Schwarz step of equation (30). -/
noncomputable def Basis26.NormalForm.fourthK4SourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      (Basis26.FourthRow.K4Index data.source.sharedA2
        data.source.finePartition → F2) :=
  (LinearMap.funLeft F2 F2
    (fun k : Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition => Sum.inl k)).comp
    (data.fourthCoefficientSourceMap hnormal)

/-- The map from the fourth row's original source to the complete fourth coefficient source is
surjective. -/
theorem Basis26.NormalForm.fourthCoefficientSourceMap_surjective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Function.Surjective (data.fourthCoefficientSourceMap hnormal) := by
  apply (Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
    data.source.finePartition).equivFun.surjective.comp
  apply (Basis26.FourthRow.physicalToCoefficient_surjective
    A hnormal data.hPairDis data.hUsup).comp
  intro physical
  have hmem : physical.1 ∈ (data.HN.normalForm.C 3).rowSpace := by
    rw [data.HN.normalForm.rowSpace_eq]
    exact physical.property
  rcases hmem with ⟨x, hx⟩
  refine ⟨x, Subtype.ext ?_⟩
  unfold Basis26.NormalForm.fourthSourceToPhysical
  exact hx

/-- The fourth live-coordinate map `data.physicalLiveMap hnormal (data.HN.normalForm.C 3)`
factors as the fourth source live map after `fourthCoefficientSourceMap`. -/
theorem Basis26.NormalForm.fourthLiveMap_factorization
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    data.physicalLiveMap hnormal (data.HN.normalForm.C 3) =
      (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
        (data.fourthCoefficientSourceMap hnormal) := by
  apply LinearMap.ext
  intro x
  let physical := data.fourthSourceToPhysical x
  have hcoordinates := LinearMap.congr_fun
    (data.source.fourthRowLiveCoordinates_eq_coefficientMap
      A hnormal data.hUsup) physical
  change data.source.basis26LiveCoordinateMap A hnormal data.hUsup physical.1 =
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
      (Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
        data.hUsup physical) at hcoordinates
  have hphysical :
      physical.1 = data.HN.coeffMap 3 x := rfl
  change data.source.basis26LiveCoordinateMap A hnormal data.hUsup
      (data.HN.coeffMap 3 x) = _
  rw [← hphysical]
  simpa only [Basis26.Source.fourthSourceLiveMap,
    Basis26.NormalForm.fourthCoefficientSourceMap,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] using hcoordinates

/-- Equation (29) of Khot–Minzer–Safra for the fourth row: the live frequency of a source
frequency is the K4 action `clearedFourthMap` on the `K4` part of its coefficient source plus
the sigma action `fourthSigmaMap` on the whole coefficient source, which also depends on the
static part. -/
theorem Basis26.NormalForm.dualFrequencyAction_fourthLiveMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (frequency : Fin idx.1 → V) :
    dualFrequencyAction
        (data.physicalLiveMap hnormal (data.HN.normalForm.C 3)) frequency =
      dualFrequencyAction (data.source.clearedFourthMap A)
          (fun k => dualFrequencyAction (data.fourthCoefficientSourceMap hnormal)
            frequency (Sum.inl k)) +
        dualFrequencyAction
          (data.source.fourthSigmaMap A hnormal data.hUsup)
          (dualFrequencyAction (data.fourthCoefficientSourceMap hnormal)
            frequency) := by
  classical
  rw [data.fourthLiveMap_factorization hnormal, ← dualFrequencyAction_comp]
  exact data.source.dualFrequencyAction_fourthSourceLiveMap A hnormal
    data.hUsup (dualFrequencyAction (data.fourthCoefficientSourceMap hnormal)
      frequency)

/-- The live map of the canonical paper representative of `M₄` factors as the fourth source live
map after `fourthCoefficientSourceMap`. -/
theorem Basis26.NormalForm.paperLiveMap_fourth_factorization
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    data.paperLiveMap (data.paperRows hnormal 3) =
      (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
        (data.fourthCoefficientSourceMap hnormal) := by
  apply LinearMap.ext
  intro frequency
  funext live
  rw [show data.paperRows hnormal 3 =
      data.paperRow hnormal (data.HN.normalForm.C 3) by rfl]
  rw [data.paperLiveMap_paperRow_apply hnormal]
  rw [data.fourthLiveMap_factorization hnormal]

end Grassmann.Pseudorandom
