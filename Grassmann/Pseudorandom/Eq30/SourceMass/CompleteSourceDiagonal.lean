import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoFiber
import Grassmann.Pseudorandom.Section7.PullbackDiagonal

/-!
# Completed equation-(30) source diagonal

The complete Section 5 row presentation is expanded in the four original row
frequencies.  M4 is placed first so its exact Section 5.5 source fiber can be
formed before the Lemma 7.3 M2 Parseval fold.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The four physical source-frequency diagonal for the completed equation
(26) rows, ordered M4, M1, M2, M3. -/
noncomputable def MainTheorem.Eq30.completeSourceDiagonal
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ := by
  classical
  let rows := construction.physicalEquation26Rows hnormal
  let coefficient := fourierCoeff B (theorem213ZoomLevelTable F idx)
  exact ∑ fourth : Fin idx.1 → V, ∑ first : Fin idx.1 → V,
    ∑ second : Fin idx.1 → V, ∑ third : Fin idx.1 → V,
      coefficient fourth * coefficient third * coefficient second * coefficient first *
        (if dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap rows 3) fourth +
              dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap rows 2) third +
              dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap rows 1) second +
              dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap rows 0) first = 0
          then 1 else 0)

/-- The completed equation-(30) correlation is exactly its physical
four-source Fourier diagonal. -/
theorem MainTheorem.Eq30.completeCorrelation_eq_sourceDiagonal
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    MainTheorem.Eq30.completeCorrelation construction F =
      MainTheorem.Eq30.completeSourceDiagonal construction hnormal B F := by
  classical
  let rows := construction.physicalEquation26Rows hnormal
  let factor : Fin 4 → HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V → ℝ :=
    fun row assignment => theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        (MainTheorem.Boundary.commonAmbientCoeffMap rows row) assignment)
  rw [MainTheorem.Eq30.completeCorrelation_eq_physicalRows
    construction hnormal F hBasis]
  unfold MainTheorem.Boundary.commonAmbientCorrelation
  change Probability.avg (fun assignment => ∏ row : Fin 4, factor row assignment) = _
  rw [show (fun assignment => ∏ row : Fin 4, factor row assignment) =
      fun assignment => factor 0 assignment * factor 1 assignment *
        factor 2 assignment * factor 3 assignment by
    funext assignment
    rw [Fin.prod_univ_four]]
  rw [avg_fourierExpansion_product_four B hB]
  unfold MainTheorem.Eq30.completeSourceDiagonal
  change _ =
    ∑ fourth : Fin idx.1 → V, ∑ first : Fin idx.1 → V,
      ∑ second : Fin idx.1 → V, ∑ third : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) fourth *
            fourierCoeff B (theorem213ZoomLevelTable F idx) third *
          fourierCoeff B (theorem213ZoomLevelTable F idx) second *
            fourierCoeff B (theorem213ZoomLevelTable F idx) first *
          (if dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap rows 3) fourth +
                dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap rows 2) third +
                dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap rows 1) second +
                dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap rows 0) first = 0
            then 1 else 0)
  calc
    _ = ∑ fourth : Fin (FullRowRankMap.fourRowSpaceDim A) → V,
        ∑ third : Fin (FullRowRankMap.fourRowSpaceDim A) → V,
          ∑ second : Fin (FullRowRankMap.fourRowSpaceDim A) → V,
            ∑ first : Fin (FullRowRankMap.fourRowSpaceDim A) → V,
              fourierCoeff B (fun assignment => factor 3 assignment) fourth *
                  fourierCoeff B (fun assignment => factor 2 assignment) third *
                fourierCoeff B (fun assignment => factor 1 assignment) second *
                  fourierCoeff B (fun assignment => factor 0 assignment) first *
                (if fourth + third + second + first = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
      by_cases hzero : ∀ coordinate,
          first coordinate + second coordinate + third coordinate +
            fourth coordinate = 0
      · have hzero' : fourth + third + second + first = 0 := by
          funext coordinate
          simp only [Pi.add_apply, Pi.zero_apply]
          calc
            fourth coordinate + third coordinate + second coordinate +
                first coordinate =
              first coordinate + second coordinate + third coordinate +
                fourth coordinate := by abel
            _ = 0 := hzero coordinate
        rw [ite_eq_left hzero, ite_eq_left hzero']
        ring
      · have hzero' : fourth + third + second + first ≠ 0 := by
          intro h
          apply hzero
          intro coordinate
          have hcoordinate := congrFun h coordinate
          simp only [Pi.add_apply, Pi.zero_apply] at hcoordinate
          calc
            first coordinate + second coordinate + third coordinate +
                fourth coordinate =
              fourth coordinate + third coordinate + second coordinate +
                first coordinate := by abel
            _ = 0 := hcoordinate
        rw [ite_eq_right hzero, ite_eq_right hzero']
        ring
    _ = _ := fourierDiagonal_tupleLinearMapAction B hB
      (MainTheorem.Boundary.commonAmbientCoeffMap rows 3)
      (MainTheorem.Boundary.commonAmbientCoeffMap rows 2)
      (MainTheorem.Boundary.commonAmbientCoeffMap rows 1)
      (MainTheorem.Boundary.commonAmbientCoeffMap rows 0)
      (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)
      (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)

end

end Grassmann.Pseudorandom
