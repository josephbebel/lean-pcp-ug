import Grassmann.Pseudorandom.Basis26.FourthRow.SourceSplit
import Grassmann.Pseudorandom.Basis26.ThirdRow.ShearInteractions

/-!
# The fourth row after clearing the third row

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the triangular `A₄`-to-`Y` shear `a4YShear`
(`A₄ = {a_i + σ(·)}` the fourth family of basis (19)) is applied to all four live coefficient
maps, the maps sending a coefficient vector of `M_s`'s rows to its coordinates on the Fourier
variables `K₁ … K₄` of §7. It fixes `K₁` and `K₂` and clears the third row to `K₃`; its
correction `a4YCorrection` is zero, because Step 1 of §5.5 absorbs nothing into the `a` pivots.
This file computes its effect on the fourth source map: after the shear, the fourth map is the
clean (`σ`-free) `K₄` projection plus a residual
(`Basis26.Source.fourthMapAfterThirdShear_eq_eq29Map`), which is the form used in
equation (29).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- If `fourth = clean + sigma`, then `(id + correction) ∘ fourth` is
`clean + (sigma + correction ∘ fourth)`. -/
theorem LinearMap.addCorrection_comp
    {X Y : Type*} [AddCommMonoid X] [Module F2 X]
    [AddCommMonoid Y] [Module F2 Y]
    (fourth clean sigma : X →ₗ[F2] Y) (correction : Y →ₗ[F2] Y)
    (hfourth : fourth = clean + sigma) :
    ((LinearMap.id : Y →ₗ[F2] Y) + correction).comp fourth =
      clean + (sigma + correction.comp fourth) := by
  apply LinearMap.ext
  intro frequency
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [LinearMap.congr_fun hfourth frequency]
  simp only [LinearMap.add_apply]
  abel

/-- The fourth-row residual after the third-row shear: the sigma part `fourthSigmaMap` plus
the correction `a4YCorrection` applied to the fourth source map. -/
noncomputable def Basis26.Source.fourthResidualAfterThirdShear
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
    (source : Basis26.Source A hPairDis) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  source.fourthSigmaMap A hnormal hUsup +
    (source.a4YCorrection A hnormal hUsup).comp
      (source.fourthSourceLiveMap A hnormal hUsup)

/-- The fourth source map after applying the third-row shear `a4YShear` to it. -/
noncomputable def Basis26.Source.fourthMapAfterThirdShear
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
    (source : Basis26.Source A hPairDis) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (source.a4YShear A hnormal hUsup).toLinearMap.comp
    (source.fourthSourceLiveMap A hnormal hUsup)

/-- The equation-(29) fourth source map: the clean `K₄` map `fourthCleanSourceMap` plus the
residual `fourthResidualAfterThirdShear`. -/
noncomputable def Basis26.Source.fourthEq29Map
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
    (source : Basis26.Source A hPairDis) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  source.fourthCleanSourceMap A +
    source.fourthResidualAfterThirdShear A hnormal hUsup

/-- Applying the third-row shear puts the fourth source map in its equation-(29) form: clean
`K₄` plus the residual. -/
theorem Basis26.Source.fourthMapAfterThirdShear_eq_eq29Map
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
    (source : Basis26.Source A hPairDis) :
    source.fourthMapAfterThirdShear A hnormal hUsup =
      source.fourthEq29Map A hnormal hUsup := by
  let fourth := source.fourthSourceLiveMap A hnormal hUsup
  let clean := source.fourthCleanSourceMap A
  let sigma := source.fourthSigmaMap A hnormal hUsup
  let correction := source.a4YCorrection A hnormal hUsup
  have hfourth : fourth = clean + sigma :=
    source.fourthSourceLiveMap_eq_clean_add_sigma A hnormal hUsup
  exact LinearMap.addCorrection_comp fourth clean sigma correction hfourth

end Grassmann.Pseudorandom
