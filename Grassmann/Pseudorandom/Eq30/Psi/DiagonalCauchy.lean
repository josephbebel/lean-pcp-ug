import Grassmann.Pseudorandom.Eq30.Psi.CoefficientCauchy

/-!
# Cauchy–Schwarz over `Psi7b` on the live-frequency diagonal

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006): the step "we Cauchy–Schwarz over `z_{Ψ₇b}`".
The `Psi7b` batch is the static coordinates `z_{Ψ₇b}` of the family `A₇b` (the kernel part of
`A₇` split off in Step 2 of §5.5); a *batch* is a group of static coordinates averaged in one
Cauchy–Schwarz step of (30), and the *live* coordinates are the variables of `K₁, …, K₄` (§7)
on which the four factors are Fourier-expanded. The bound
`MainTheorem.Eq30.paperFourierCoefficients_psi_cauchySchwarz` is applied to each summand of the
four-frequency diagonal of equation (29), in which the four live frequencies sum to zero, and then
summed over the diagonal, with the outer static coordinates and the other batches (`GammaBar` =
`u_{Γ̄}` and the two private `Δ_{[2:m]}` batches) fixed
(`MainTheorem.Eq30.psiBatch_fourierDiagonal_abs_le`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The bound for one diagonal summand after Cauchy–Schwarz over `Psi7b`: the product of
`|M₁ coefficient at Psi7b = 0|`, `√(avg_{Psi7b} M₂²)`, `|M₃ coefficient at Psi7b = 0|` and
`√(avg_{Psi7b} M₄²)`, times the indicator that the four live frequencies sum to zero. -/
noncomputable def MainTheorem.Eq30.psiCauchyDiagonalTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (firstFrequency secondFrequency thirdFrequency fourthFrequency :
      data.source.simultaneousLiveIndex → V) : ℝ := by
  classical
  exact |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
      deltaP deltaQ 0 firstFrequency 0| *
      Real.sqrt (Probability.avg (fun psiValues =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 1 secondFrequency psiValues ^ 2)) *
    |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
      deltaP deltaQ 2 thirdFrequency 0| *
      Real.sqrt (Probability.avg (fun psiValues =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 3 fourthFrequency psiValues ^ 2)) *
    if ∀ live,
        firstFrequency live + secondFrequency live + thirdFrequency live +
          fourthFrequency live = 0 then 1 else 0

/-- If the average of `|a b c d|` is at most `bound`, then the average of `|a b c d · 1_p|` is at
most `bound · 1_p`. -/
theorem avg_abs_four_mul_indicator_le
    {X : Type*} [Fintype X] [Nonempty X]
    (a b c d : X → ℝ) (bound : ℝ) (p : Prop) [Decidable p]
    (h : Probability.avg (fun x => |a x * b x * c x * d x|) ≤ bound) :
    Probability.avg (fun x => |a x * b x * c x * d x * if p then 1 else 0|) ≤
      bound * if p then 1 else 0 := by
  by_cases hp : p
  · simpa only [ite_eq_left hp, mul_one] using h
  · simp only [ite_eq_right hp, mul_zero, abs_zero]
    rw [Probability.avg_const]

/-- One summand of the live-frequency diagonal: its `Psi7b` average in absolute value is at most
`psiCauchyDiagonalTerm`. -/
theorem MainTheorem.Eq30.avg_abs_fourierDiagonalTerm_le_psiCauchyTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (firstFrequency secondFrequency thirdFrequency fourthFrequency :
      data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP deltaQ 0 firstFrequency psiValues *
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP deltaQ 1 secondFrequency psiValues *
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP deltaQ 2 thirdFrequency psiValues *
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP deltaQ 3 fourthFrequency psiValues *
        if ∀ live,
            firstFrequency live + secondFrequency live + thirdFrequency live +
              fourthFrequency live = 0 then 1 else 0|) ≤
      MainTheorem.Eq30.psiCauchyDiagonalTerm data B F rows outer
        gammaBarValues deltaP deltaQ firstFrequency secondFrequency
        thirdFrequency fourthFrequency := by
  classical
  unfold MainTheorem.Eq30.psiCauchyDiagonalTerm
  exact avg_abs_four_mul_indicator_le
    (fun psiValues => MainTheorem.Eq30.paperBatchFourierCoeff data B F rows
      outer gammaBarValues deltaP deltaQ 0 firstFrequency psiValues)
    (fun psiValues => MainTheorem.Eq30.paperBatchFourierCoeff data B F rows
      outer gammaBarValues deltaP deltaQ 1 secondFrequency psiValues)
    (fun psiValues => MainTheorem.Eq30.paperBatchFourierCoeff data B F rows
      outer gammaBarValues deltaP deltaQ 2 thirdFrequency psiValues)
    (fun psiValues => MainTheorem.Eq30.paperBatchFourierCoeff data B F rows
      outer gammaBarValues deltaP deltaQ 3 fourthFrequency psiValues)
    (|MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ 0 firstFrequency 0| *
      Real.sqrt (Probability.avg (fun psiValues =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 1 secondFrequency psiValues ^ 2)) *
      |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ 2 thirdFrequency 0| *
      Real.sqrt (Probability.avg (fun psiValues =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 3 fourthFrequency psiValues ^ 2)))
    (∀ live,
      firstFrequency live + secondFrequency live + thirdFrequency live +
        fourthFrequency live = 0)
    (MainTheorem.Eq30.paperFourierCoefficients_psi_cauchySchwarz
      data hnormal B hB F rows hrows outer gammaBarValues deltaP deltaQ
      firstFrequency secondFrequency thirdFrequency fourthFrequency)

/-- For fixed outer, `GammaBar` and private `Δ_{[2:m]}` values (`deltaP`, `deltaQ`), the absolute
value of the `Psi7b` average of the live average of the product of the four row factors is at
most the sum of `psiCauchyDiagonalTerm` over four live frequencies. -/
theorem MainTheorem.Eq30.psiBatch_fourierDiagonal_abs_le
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    |Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun live : HVertex data.source.simultaneousLiveIndex V =>
          ∏ s : Fin 4,
            MainTheorem.Eq30.paperSplitRowFactor data F rows s
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues psiValues deltaP deltaQ) live))| ≤
      ∑ fourthFrequency : data.source.simultaneousLiveIndex → V,
        ∑ thirdFrequency : data.source.simultaneousLiveIndex → V,
          ∑ secondFrequency : data.source.simultaneousLiveIndex → V,
            ∑ firstFrequency : data.source.simultaneousLiveIndex → V,
              MainTheorem.Eq30.psiCauchyDiagonalTerm data B F rows outer
                gammaBarValues deltaP deltaQ firstFrequency secondFrequency
                thirdFrequency fourthFrequency := by
  classical
  let Frequency := data.source.simultaneousLiveIndex → V
  let staticAt := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
      psiValues deltaP deltaQ
  let coefficient := fun row frequency psiValues =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
      deltaP deltaQ row frequency psiValues
  have hdiagonal (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      Probability.avg (fun live : HVertex data.source.simultaneousLiveIndex V =>
        ∏ s : Fin 4,
          MainTheorem.Eq30.paperSplitRowFactor data F rows s
            (staticAt psiValues) live) =
        ∑ fourthFrequency : Frequency, ∑ thirdFrequency : Frequency,
          ∑ secondFrequency : Frequency, ∑ firstFrequency : Frequency,
            coefficient 0 firstFrequency psiValues *
              coefficient 1 secondFrequency psiValues *
              coefficient 2 thirdFrequency psiValues *
              coefficient 3 fourthFrequency psiValues *
              if ∀ live,
                  firstFrequency live + secondFrequency live +
                    thirdFrequency live + fourthFrequency live = 0
                then 1 else 0 := by
    exact MainTheorem.Eq30.fixedStaticLiveAvg_eq_fourierDiagonal
      data B hB F rows (staticAt psiValues)
  rw [show (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      Probability.avg (fun live : HVertex data.source.simultaneousLiveIndex V =>
        ∏ s : Fin 4,
          MainTheorem.Eq30.paperSplitRowFactor data F rows s
            (staticAt psiValues) live)) = fun psiValues =>
          ∑ fourthFrequency : Frequency, ∑ thirdFrequency : Frequency,
            ∑ secondFrequency : Frequency, ∑ firstFrequency : Frequency,
              coefficient 0 firstFrequency psiValues *
                coefficient 1 secondFrequency psiValues *
                coefficient 2 thirdFrequency psiValues *
                coefficient 3 fourthFrequency psiValues *
                if ∀ live,
                    firstFrequency live + secondFrequency live +
                      thirdFrequency live + fourthFrequency live = 0
                  then 1 else 0 by
    funext psiValues
    exact hdiagonal psiValues]
  calc
    |Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        ∑ fourthFrequency : Frequency, ∑ thirdFrequency : Frequency,
          ∑ secondFrequency : Frequency, ∑ firstFrequency : Frequency,
            coefficient 0 firstFrequency psiValues *
              coefficient 1 secondFrequency psiValues *
              coefficient 2 thirdFrequency psiValues *
              coefficient 3 fourthFrequency psiValues *
              if ∀ live,
                  firstFrequency live + secondFrequency live +
                    thirdFrequency live + fourthFrequency live = 0
                then 1 else 0)| ≤
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          |∑ fourthFrequency : Frequency, ∑ thirdFrequency : Frequency,
            ∑ secondFrequency : Frequency, ∑ firstFrequency : Frequency,
              coefficient 0 firstFrequency psiValues *
                coefficient 1 secondFrequency psiValues *
                coefficient 2 thirdFrequency psiValues *
                coefficient 3 fourthFrequency psiValues *
                if ∀ live,
                    firstFrequency live + secondFrequency live +
                      thirdFrequency live + fourthFrequency live = 0
                  then 1 else 0|) := by
      exact abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        ∑ fourthFrequency : Frequency, ∑ thirdFrequency : Frequency,
          ∑ secondFrequency : Frequency, ∑ firstFrequency : Frequency,
            |coefficient 0 firstFrequency psiValues *
              coefficient 1 secondFrequency psiValues *
              coefficient 2 thirdFrequency psiValues *
              coefficient 3 fourthFrequency psiValues *
              if ∀ live,
                  firstFrequency live + secondFrequency live +
                    thirdFrequency live + fourthFrequency live = 0
                then 1 else 0|) := by
      apply Probability.avg_le_avg
      intro psiValues
      exact abs_sum_four_le_sum_abs (fun fourthFrequency thirdFrequency
        secondFrequency firstFrequency =>
          coefficient 0 firstFrequency psiValues *
            coefficient 1 secondFrequency psiValues *
            coefficient 2 thirdFrequency psiValues *
            coefficient 3 fourthFrequency psiValues *
            if ∀ live,
                firstFrequency live + secondFrequency live +
                  thirdFrequency live + fourthFrequency live = 0
              then 1 else 0)
    _ = ∑ fourthFrequency : Frequency, ∑ thirdFrequency : Frequency,
        ∑ secondFrequency : Frequency, ∑ firstFrequency : Frequency,
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            |coefficient 0 firstFrequency psiValues *
              coefficient 1 secondFrequency psiValues *
              coefficient 2 thirdFrequency psiValues *
              coefficient 3 fourthFrequency psiValues *
              if ∀ live,
                  firstFrequency live + secondFrequency live +
                    thirdFrequency live + fourthFrequency live = 0
                then 1 else 0|) := by
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro fourthFrequency _
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro thirdFrequency _
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro secondFrequency _
      rw [Probability.avg_sum_comm]
    _ ≤ ∑ fourthFrequency : Frequency, ∑ thirdFrequency : Frequency,
        ∑ secondFrequency : Frequency, ∑ firstFrequency : Frequency,
          MainTheorem.Eq30.psiCauchyDiagonalTerm data B F rows outer
            gammaBarValues deltaP deltaQ firstFrequency secondFrequency
            thirdFrequency fourthFrequency := by
      apply Finset.sum_le_sum
      intro fourthFrequency _
      apply Finset.sum_le_sum
      intro thirdFrequency _
      apply Finset.sum_le_sum
      intro secondFrequency _
      apply Finset.sum_le_sum
      intro firstFrequency _
      simpa only [coefficient] using
        (MainTheorem.Eq30.avg_abs_fourierDiagonalTerm_le_psiCauchyTerm
          data hnormal B hB F rows hrows outer gammaBarValues deltaP deltaQ
          firstFrequency secondFrequency thirdFrequency fourthFrequency)

end Grassmann.Pseudorandom
