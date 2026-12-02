import Grassmann.Pseudorandom.Section7.FrequencyMaps
import Grassmann.Pseudorandom.Fourier.SumDualFrequency

/-!
# Section 7 ambient dual-frequency embeddings

In Section 7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), the frequency maps are stated on the index set
`AmbientIndex = Fin (ambientDim ...)` of the `d` coordinates of Lemma 7.1. Each input of (26) is
split as `(J_s, K_s)`, and `λ_s = f_{=i}(J_s, ·)` is Fourier-expanded in `K_s`; the *cleaned* `K`
expansion is this expansion with the `σ(·)` terms of (26) removed. Its variables (the *live*
coordinates, `CleanKVariableIndex`) appear as the right summand of
`CleanKAmbientSplitIndex = CleanKAmbientStaticIndex ⊕ CleanKVariableIndex`, the left summand
being the remaining (*static*) ambient coordinates, held fixed. This file relates the two
descriptions: embedding a coefficient vector on the live coordinates into the ambient
coordinates, with zeros on the static coordinates, has dual action `ambientFrequency`.

This is the normal form of the row-to-variable coefficient maps of the basis (20) of §5.5
(displayed as (26) in §7), once the ambient basis equivalence is fixed.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
The linear inclusion of coefficient vectors on the cleaned `K` variables into coefficient
vectors on the Section 7 ambient index set: transport along
`cleanKAmbientSplitEquivAmbient.symm` to `static ⊕ live` coordinates and put the vector on the
right summand, with zeros on all static coordinates.
-/
def cleanKLiveAmbientCoordinateMap
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left) :
    (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2) →ₗ[F2]
      (AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b →
          F2) :=
  sumInrCoordinateMapThroughEquiv
    (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1 deltaTail
      omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a psi7b hpsi).symm

@[simp] theorem cleanKLiveAmbientCoordinateMap_apply_static
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (c :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2)
    (s : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    cleanKLiveAmbientCoordinateMap g rRows v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a psi7b hpsi c
        (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi (Sum.inl s)) =
      0 := by
  exact sumInrCoordinateMapThroughEquiv_apply_left
    (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1 deltaTail
      omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a psi7b hpsi).symm c s

@[simp] theorem cleanKLiveAmbientCoordinateMap_apply_live
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (c :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2)
    (live :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) :
    cleanKLiveAmbientCoordinateMap g rRows v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a psi7b hpsi c
        (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi (Sum.inr live)) =
      c live := by
  exact sumInrCoordinateMapThroughEquiv_apply_right
    (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1 deltaTail
      omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a psi7b hpsi).symm c live

/--
The dual action of `cleanKLiveAmbientCoordinateMap` on a frequency tuple `T` is
`ambientFrequency T`: the cleaned `K` coordinates carry `T` and the static coordinates carry zero.
-/
@[simp] theorem dualFrequencyAction_cleanKLiveAmbientCoordinateMap
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (T :
      CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) :
    dualFrequencyAction
        (cleanKLiveAmbientCoordinateMap g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi) T =
      Eq29.ClearedFrequency.ambientFrequency g rRows v d0Left d0Right
        delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a psi7b hpsi T := by
  unfold cleanKLiveAmbientCoordinateMap
  rw [dualFrequencyAction_sumInrCoordinateMapThroughEquiv]
  unfold Eq29.ClearedFrequency.ambientFrequency
  ext i
  cases (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
    deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5
    phi6 psi7a psi7b hpsi).symm i <;> rfl

@[simp] theorem dualFrequencyAction_cleanKLiveAmbientCoordinateMap_static
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (T :
      CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1)
    (s : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    dualFrequencyAction
        (cleanKLiveAmbientCoordinateMap g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi) T
        (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi (Sum.inl s)) =
      0 := by
  rw [dualFrequencyAction_cleanKLiveAmbientCoordinateMap]
  exact Eq29.ClearedFrequency.ambientFrequency_static
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi T s

@[simp] theorem dualFrequencyAction_cleanKLiveAmbientCoordinateMap_live
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (T :
      CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1)
    (live :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) :
    dualFrequencyAction
        (cleanKLiveAmbientCoordinateMap g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi) T
        (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi (Sum.inr live)) =
      T live := by
  rw [dualFrequencyAction_cleanKLiveAmbientCoordinateMap]
  exact Eq29.ClearedFrequency.ambientFrequency_live
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi T live

end Fourier.NormalForm
end Grassmann.Pseudorandom
