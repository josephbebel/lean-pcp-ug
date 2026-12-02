import Grassmann.Pseudorandom.Lemma72.Disintegration.SourceFiberFubini

/-!
# Lemma 7.2 raw-source Fubini

In the frequency-disintegration step of the proof of Lemma 7.2 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), which bounds
`Term₁` of equation (30), a sum over four raw form-(18) static frequencies of four Fourier
coefficients times a joint kernel is rewritten as a sum over four source frequencies (frequencies
`T : Fin i → V` on the rows of `M₁` or `M₃`) of the original table
(`sum_four_rawStaticCoefficients_mul_kernel`). The step is stated on its own so that the four
large Fourier coefficient expressions are elaborated once.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Four form-(18) coefficients at fixed `M₁`/`M₃` live frequencies `firstLive`, `thirdLive`,
summed over their static frequencies against an arbitrary kernel, equal the sum over four row
sources of the coefficients of `theorem213ZoomLevelTable F idx`, each multiplied by the indicator
that its live frequency is the fixed one, with the kernel evaluated at the static frequencies of
the sources. -/
theorem MainTheorem.Eq30.sum_four_rawStaticCoefficients_mul_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (firstLive thirdLive : termOneD1LiveIndex data → V)
    (kernel :
      (termOneD1StaticIndex data → V) →
      (termOneD1StaticIndex data → V) →
      (termOneD1StaticIndex data → V) →
      (termOneD1StaticIndex data → V) → ℝ) :
    (∑ fourthStatic, ∑ thirdStatic, ∑ secondStatic, ∑ firstStatic,
      fourierCoeff B
            (CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) 0)
            (MainTheorem.Eq30.rawSplitFrequency
              data firstStatic firstLive) *
        fourierCoeff B
            (CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) 0)
            (MainTheorem.Eq30.rawSplitFrequency
              data secondStatic firstLive) *
        fourierCoeff B
            (CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) 2)
            (MainTheorem.Eq30.rawSplitFrequency
              data thirdStatic thirdLive) *
        fourierCoeff B
            (CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) 2)
            (MainTheorem.Eq30.rawSplitFrequency
              data fourthStatic thirdLive) *
        kernel firstStatic secondStatic thirdStatic fourthStatic) =
      ∑ source4 : Fin idx.1 → V, ∑ source3 : Fin idx.1 → V,
        ∑ source2 : Fin idx.1 → V, ∑ source1 : Fin idx.1 → V,
          (fourierCoeff B (theorem213ZoomLevelTable F idx) source1 *
              if termOneD1RowSourceLiveFrequency data 0 source1 = firstLive
                then 1 else 0) *
            (fourierCoeff B (theorem213ZoomLevelTable F idx) source2 *
              if termOneD1RowSourceLiveFrequency data 0 source2 = firstLive
                then 1 else 0) *
            (fourierCoeff B (theorem213ZoomLevelTable F idx) source3 *
              if termOneD1RowSourceLiveFrequency data 2 source3 = thirdLive
                then 1 else 0) *
            (fourierCoeff B (theorem213ZoomLevelTable F idx) source4 *
              if termOneD1RowSourceLiveFrequency data 2 source4 = thirdLive
                then 1 else 0) *
            kernel
              (termOneD1RowSourceStaticFrequency data 0 source1)
              (termOneD1RowSourceStaticFrequency data 0 source2)
              (termOneD1RowSourceStaticFrequency data 2 source3)
              (termOneD1RowSourceStaticFrequency data 2 source4) := by
  simp_rw [MainTheorem.Eq30.form18Coefficient_eq_rawStaticFiber
    data B hB F]
  rw [sum_four_deltaFiberValue_reverse_mul]

end Grassmann.Pseudorandom
