import Grassmann.Pseudorandom.Section7.DeltaFubini
import Grassmann.Pseudorandom.Fourier.Pullback

/-!
# Four-factor Fourier diagonal for coordinate pullbacks

For four functions `fᵢ` pulled back along linear coordinate maps `Aᵢ`, the zero-sum diagonal of
the Fourier coefficients of the pullbacks is rewritten as a diagonal over the Fourier
coefficients of the `fᵢ` themselves, with frequencies transported by `dualFrequencyAction Aᵢ`.
This is the form in which the zero-sum diagonal of equation (30) of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), is read in
the source variables of the four factors.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/-- For an orthogonal pairing, the sum over live frequencies with `live1 + ... + live4 = 0` of
the product of the Fourier coefficients of the pullbacks `fᵢ ∘ tupleLinearMapAction Aᵢ` equals the
sum over source frequencies `sourceᵢ` of `∏ fourierCoeff B fᵢ sourceᵢ`, restricted to
`∑ dualFrequencyAction Aᵢ sourceᵢ = 0`. -/
theorem fourierDiagonal_tupleLinearMapAction
    {K1 K2 K3 K4 Live : Type u} {V : Type v}
    [Fintype K1] [DecidableEq K1] [Fintype K2] [DecidableEq K2]
    [Fintype K3] [DecidableEq K3] [Fintype K4] [DecidableEq K4]
    [Fintype Live] [DecidableEq Live]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A1 : (K1 → F2) →ₗ[F2] (Live → F2))
    (A2 : (K2 → F2) →ₗ[F2] (Live → F2))
    (A3 : (K3 → F2) →ₗ[F2] (Live → F2))
    (A4 : (K4 → F2) →ₗ[F2] (Live → F2))
    (f1 : HVertex K1 V → ℝ) (f2 : HVertex K2 V → ℝ)
    (f3 : HVertex K3 V → ℝ) (f4 : HVertex K4 V → ℝ) :
    (∑ live1 : Live → V, ∑ live2 : Live → V,
      ∑ live3 : Live → V, ∑ live4 : Live → V,
        fourierCoeff B (fun x => f1 (tupleLinearMapAction A1 x)) live1 *
            fourierCoeff B (fun x => f2 (tupleLinearMapAction A2 x)) live2 *
          fourierCoeff B (fun x => f3 (tupleLinearMapAction A3 x)) live3 *
            fourierCoeff B (fun x => f4 (tupleLinearMapAction A4 x)) live4 *
          (if live1 + live2 + live3 + live4 = 0 then 1 else 0)) =
      ∑ source1 : K1 → V, ∑ source4 : K4 → V,
        ∑ source3 : K3 → V, ∑ source2 : K2 → V,
          fourierCoeff B f1 source1 * fourierCoeff B f2 source2 *
              fourierCoeff B f3 source3 * fourierCoeff B f4 source4 *
            (if dualFrequencyAction A1 source1 + dualFrequencyAction A2 source2 +
                  dualFrequencyAction A3 source3 + dualFrequencyAction A4 source4 = 0
              then 1 else 0) := by
  classical
  have coefficient_eq_fiber
      {K : Type u} [Fintype K] [DecidableEq K]
      (A : (K → F2) →ₗ[F2] (Live → F2)) (f : HVertex K V → ℝ)
      (frequency : Live → V) :
      fourierCoeff B (fun x => f (tupleLinearMapAction A x)) frequency =
        deltaFiberValue (fourierCoeff B f) (dualFrequencyAction A) frequency := by
    rw [fourierCoeff_tupleLinearMapAction_eq_sum_if B hB]
    unfold deltaFiberValue
    apply Finset.sum_congr rfl
    intro source _
    by_cases hfrequency : dualFrequencyAction A source = frequency <;>
      simp [hfrequency]
  simp_rw [coefficient_eq_fiber]
  exact sum_four_deltaFiberValue_indicator_eq
    (fourierCoeff B f1) (dualFrequencyAction A1)
    (fourierCoeff B f2) (dualFrequencyAction A2)
    (fourierCoeff B f3) (dualFrequencyAction A3)
    (fourierCoeff B f4) (dualFrequencyAction A4)

end Grassmann.Pseudorandom
