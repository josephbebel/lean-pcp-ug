import Grassmann.Pseudorandom.Eq30.TermOne
import Grassmann.Pseudorandom.Eq30.TermTwo

/-!
# Fourier expansion of the four-row correlation

The starting point of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The four-row correlation
`MainTheorem.Boundary.commonAmbientCorrelation F idx C`, the average over a common ambient
assignment `y` of the product of the four row factors, is expanded in the Fourier coefficients
of the zoom-level table `theorem213ZoomLevelTable F idx`: it is the sum over four frequencies
`T1, …, T4` of the product of their coefficients, times the indicator that the transported
frequencies (the dual actions of the four row maps) sum to zero. The last theorem states this sum
on the frequency type `MainTheorem.FourierBounds.SourceFourFreq`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The four-row correlation is the sum over frequencies `T1, …, T4` of the product of the four
Fourier coefficients of the zoom-level table and the average over `y` of the character of the
sum of the transported frequencies; the rows are taken in the order of the paper. -/
theorem MainTheorem.Boundary.commonAmbientCorrelation_eq_sum_sourceFourFreq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx C =
      ∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            Probability.avg (fun y : HVertex (Fin d) V =>
              hCharacter B
                (fun i =>
                  dualFrequencyAction
                        (MainTheorem.Boundary.commonAmbientCoeffMap C 0) T1 i +
                    dualFrequencyAction
                          (MainTheorem.Boundary.commonAmbientCoeffMap C 1) T2 i +
                      dualFrequencyAction
                            (MainTheorem.Boundary.commonAmbientCoeffMap C 2) T3 i +
                        dualFrequencyAction
                          (MainTheorem.Boundary.commonAmbientCoeffMap C 3) T4 i)
                y) := by
  let coeff : (Fin idx.1 → V) → ℝ := fun T =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) T
  let freq (s : Fin 4) : (Fin idx.1 → V) → Fin d → V := fun T =>
    dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T
  have hfactor (s : Fin 4) :
      ∀ y : HVertex (Fin d) V,
        hCharacterCombination B coeff (freq s) y =
          CommonAmbient.Factor.commonAmbientFactor F idx C s y := by
    intro y
    unfold CommonAmbient.Factor.commonAmbientFactor
    have hinv :
        hCharacterCombination B coeff (fun T : Fin idx.1 → V => T)
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) =
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) := by
      simpa [coeff] using congrFun
        (hCharacterCombination_fourierCoeff_eq B hB
          (theorem213ZoomLevelTable F idx))
        (tupleLinearMapAction
          (MainTheorem.Boundary.commonAmbientCoeffMap C s) y)
    calc
      hCharacterCombination B coeff (freq s) y =
          hCharacterCombination B coeff (fun T : Fin idx.1 → V => T)
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) := by
            rw [hCharacterCombination_tupleLinearMapAction B
              (MainTheorem.Boundary.commonAmbientCoeffMap C s) coeff
              (fun T : Fin idx.1 → V => T) y]
      _ = theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) := hinv
  rw [show MainTheorem.Boundary.commonAmbientCorrelation F idx C =
      Probability.avg (fun y : HVertex (Fin d) V =>
        CommonAmbient.Factor.commonAmbientFactor F idx C 0 y *
          CommonAmbient.Factor.commonAmbientFactor F idx C 1 y *
          CommonAmbient.Factor.commonAmbientFactor F idx C 2 y *
          CommonAmbient.Factor.commonAmbientFactor F idx C 3 y) from by
      unfold MainTheorem.Boundary.commonAmbientCorrelation
      apply congrArg Probability.avg
      funext y
      rw [Fin.prod_univ_four]]
  rw [show
      (fun y : HVertex (Fin d) V =>
        CommonAmbient.Factor.commonAmbientFactor F idx C 0 y *
          CommonAmbient.Factor.commonAmbientFactor F idx C 1 y *
          CommonAmbient.Factor.commonAmbientFactor F idx C 2 y *
          CommonAmbient.Factor.commonAmbientFactor F idx C 3 y) =
        fun y : HVertex (Fin d) V =>
          ∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
            ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
              coeff T1 * coeff T2 * coeff T3 * coeff T4 *
                hCharacter B
                  (fun i => freq 0 T1 i + freq 1 T2 i +
                    freq 2 T3 i + freq 3 T4 i) y from by
      funext y
      rw [← hfactor 0 y, ← hfactor 1 y, ← hfactor 2 y, ← hfactor 3 y]
      exact hCharacterCombination_mul_four B coeff coeff coeff coeff
        (freq 0) (freq 1) (freq 2) (freq 3) y]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T4 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T3 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T2 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T1 _
  rw [Probability.avg_mul_left]

/-- By character orthogonality, the average of the character in
`commonAmbientCorrelation_eq_sum_sourceFourFreq` is the indicator that the four transported
frequencies sum to zero: the constraint at the start of §7. -/
theorem MainTheorem.Boundary.commonAmbientCorrelation_eq_sum_sourceFourFreqIndicator
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx C =
      ∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if ∀ i : Fin d,
                dualFrequencyAction
                      (MainTheorem.Boundary.commonAmbientCoeffMap C 0) T1 i +
                  dualFrequencyAction
                        (MainTheorem.Boundary.commonAmbientCoeffMap C 1) T2 i +
                    dualFrequencyAction
                          (MainTheorem.Boundary.commonAmbientCoeffMap C 2) T3 i +
                      dualFrequencyAction
                        (MainTheorem.Boundary.commonAmbientCoeffMap C 3) T4 i =
                  0
              then 1 else 0) := by
  rw [MainTheorem.Boundary.commonAmbientCorrelation_eq_sum_sourceFourFreq
    B hB F idx C]
  apply Finset.sum_congr rfl
  intro T4 _
  apply Finset.sum_congr rfl
  intro T3 _
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T1 _
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
  simp

/-- The expansion of `commonAmbientCorrelation_eq_sum_sourceFourFreqIndicator`, written as one
sum over `MainTheorem.FourierBounds.SourceFourFreq` of `sourceFourFreqCoeff` times
`sourceFourFreqIndicator`. -/
theorem MainTheorem.Boundary.commonAmbientCorrelation_eq_sourceFourFreqSum
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx C =
      ∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V,
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q *
          MainTheorem.RoleReindexing.sourceFourFreqIndicator (Equiv.refl (Fin d))
            (MainTheorem.Boundary.commonAmbientCoeffMap C 0)
            (MainTheorem.Boundary.commonAmbientCoeffMap C 1)
            (MainTheorem.Boundary.commonAmbientCoeffMap C 2)
            (MainTheorem.Boundary.commonAmbientCoeffMap C 3) q := by
  classical
  let e :
      MainTheorem.FourierBounds.SourceFourFreq idx.1 V ≃
        MainTheorem.FourierBounds.SourceFourFreq idx.1 V := {
    toFun := fun q => ((q.2.2, q.2.1), (q.1.2, q.1.1))
    invFun := fun q => ((q.2.2, q.2.1), (q.1.2, q.1.1))
    left_inv := by
      intro q
      rcases q with ⟨⟨T1, T2⟩, ⟨T3, T4⟩⟩
      rfl
    right_inv := by
      intro q
      rcases q with ⟨⟨T1, T2⟩, ⟨T3, T4⟩⟩
      rfl }
  let weight : MainTheorem.FourierBounds.SourceFourFreq idx.1 V → ℝ := fun q =>
    MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q *
      MainTheorem.RoleReindexing.sourceFourFreqIndicator (Equiv.refl (Fin d))
        (MainTheorem.Boundary.commonAmbientCoeffMap C 0)
        (MainTheorem.Boundary.commonAmbientCoeffMap C 1)
        (MainTheorem.Boundary.commonAmbientCoeffMap C 2)
        (MainTheorem.Boundary.commonAmbientCoeffMap C 3) q
  change MainTheorem.Boundary.commonAmbientCorrelation F idx C = ∑ q, weight q
  rw [MainTheorem.Boundary.commonAmbientCorrelation_eq_sum_sourceFourFreqIndicator
    B hB F idx C]
  trans ∑ q, weight (e.symm q)
  · simp only [Fintype.sum_prod_type, weight,
      MainTheorem.FourierBounds.sourceFourFreqCoeff,
      MainTheorem.RoleReindexing.sourceFourFreqIndicator, Equiv.refl_symm,
      Equiv.refl_apply]
    rfl
  · exact Equiv.sum_comp e.symm weight

end Grassmann.Pseudorandom
