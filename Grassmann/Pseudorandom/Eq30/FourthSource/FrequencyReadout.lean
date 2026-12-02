import Grassmann.Pseudorandom.Eq30.FourthSource.StaticFrequency
import Grassmann.Pseudorandom.Eq30.Diagonal.CanonicalSource

/-!
# The M4 static frequencies on the fourth coefficient source

The `Psi7b` and private-Delta static frequencies of the M4 amplitude in equation (30)
(Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC
TR18-006) are the dual actions of the corresponding readouts on the complete fourth coefficient
source frequency. This file defines these dual actions (`Basis26.Source.fourthPsiFrequency`,
`fourthPrivateDeltaFrequency`) and proves the identification
(`fourthSourceStaticFrequency_psi`, `fourthSourceStaticFrequency_privateDelta`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The `Psi7b` frequency of a complete fourth coefficient-source frequency `target`: at each
`psi`, the dual action of the readout `fourthSourcePsiReadout psi` on `target`. -/
noncomputable def Basis26.Source.fourthPsiFrequency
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
    (source : Basis26.Source A hPairDis)
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (target : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → V) :
    Fin source.a7KernelCount → V := by
  classical
  exact fun psi => dualFrequencyAction
    (LinearMap.pi (fun _ : Unit =>
      source.fourthSourcePsiReadout A hnormal hUsup psi)) target ()

/-- The two private-Delta frequencies of a complete fourth coefficient-source frequency `target`:
at each slot, the dual action of the readout `fourthSourcePrivateDeltaReadout slot` on `target`. -/
noncomputable def Basis26.Source.fourthPrivateDeltaFrequency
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
    (source : Basis26.Source A hPairDis)
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (target : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → V) :
    (Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) → V := by
  classical
  exact fun slot => dualFrequencyAction
    (LinearMap.pi (fun _ : Unit =>
      source.fourthSourcePrivateDeltaReadout A hnormal hUsup slot)) target ()

/-- The M4 `Psi7b` static frequency of a source frequency is `fourthPsiFrequency` of its
complete coefficient-source frequency. -/
theorem Basis26.NormalForm.fourthSourceStaticFrequency_psi
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V) (psi : Fin data.source.a7KernelCount) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 frequency (Sum.inr psi) =
      data.source.fourthPsiFrequency A hnormal data.hUsup
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency) psi := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency
    MainTheorem.Eq30.Canonical.fourthSource
    Basis26.Source.fourthPsiFrequency
  rw [dualFrequencyAction_comp]
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  simp only [LinearMap.comp_apply]
  rw [LinearMap.pi_apply]
  exact congrArg (fun coefficient : F2 => coefficient • frequency k)
    (data.fourthSourcePsiReadout_apply
      hnormal (Pi.single k 1) psi).symm

/-- Each private-Delta static frequency of M4 is `fourthPrivateDeltaFrequency` of the complete
coefficient-source frequency. -/
theorem Basis26.NormalForm.fourthSourceStaticFrequency_privateDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V)
    (slot : Fin data.source.deltaTailCount ⊕ Fin data.source.deltaTailCount) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 frequency
        (data.source.privateDeltaStaticIndex A slot) =
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency) slot := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency
    MainTheorem.Eq30.Canonical.fourthSource
    Basis26.Source.fourthPrivateDeltaFrequency
  rw [dualFrequencyAction_comp]
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  simp only [LinearMap.comp_apply]
  rw [LinearMap.pi_apply]
  exact congrArg (fun coefficient : F2 => coefficient • frequency k)
    (data.fourthSourcePrivateDeltaReadout_apply
      hnormal (Pi.single k 1) slot).symm

end Grassmann.Pseudorandom
