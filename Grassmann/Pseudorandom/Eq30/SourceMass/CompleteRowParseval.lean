import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteOuterLive

/-!
# Parseval for a completed equation-(26) row

For a fixed outer H3/H4 assignment, ordinary Fourier Parseval sums the live
form-(18) coefficient squares.  Averaging over the outer assignment restores
the full simultaneous ambient cube, whose row pullback has exactly the
intrinsic zoom-level square mass by full row rank.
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

/-- The full live Fourier square mass of one completed row at a fixed outer
H3/H4 assignment. -/
noncomputable def MainTheorem.Eq30.completeOuterRowFourierMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (row : Fin 4)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact ∑ liveFrequency,
    MainTheorem.Eq30.completeOuterRowFourierCoeff
      construction hnormal B F row outer liveFrequency ^ 2

/-- The full fixed-outer Fourier square mass of the completed physical M2 row. -/
noncomputable def MainTheorem.Eq30.completeOuterSecondFourierMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ :=
  MainTheorem.Eq30.completeOuterRowFourierMass construction hnormal B F 1 outer

/-- Averaging the full live Fourier square mass of any completed physical row
over the outer coordinates gives the intrinsic zoom-level square mass. -/
theorem MainTheorem.Eq30.completeOuterRowParseval_eq_zoomAvgSq
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (row : Fin 4) :
    Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        MainTheorem.Eq30.completeOuterRowFourierMass
          construction hnormal B F row outer) =
      Probability.avg (fun source : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx source) ^ 2) := by
  classical
  letI := construction.form18Fintype
  let rows := construction.physicalEquation26Rows hnormal
  let split := construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv
  let square : HVertex
      (construction.OuterIndex ⊕ CompleteForm18Index A construction.removedBlock
        construction.complement) V → ℝ := fun assignment =>
    (CommonAmbient.Factor.commonAmbientFactor F idx rows row
      (fun coordinate => assignment (split coordinate))) ^ 2
  change Probability.avg (fun outer : HVertex construction.OuterIndex V =>
      ∑ liveFrequency, MainTheorem.Eq30.completeOuterRowFourierCoeff
        construction hnormal B F row outer liveFrequency ^ 2) = _
  calc
    Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        ∑ liveFrequency, MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F row outer liveFrequency ^ 2) =
        Probability.avg (fun outer : HVertex construction.OuterIndex V =>
          Probability.avg (fun live =>
            MainTheorem.Eq30.completeOuterRowFactor
              construction hnormal F row outer live ^ 2)) := by
      apply congrArg Probability.avg
      funext outer
      exact sum_fourierCoeff_sq_eq_avg_sq B hB
        (MainTheorem.Eq30.completeOuterRowFactor construction hnormal F row outer)
    _ = Probability.avg square := by
      exact (Fourier.NormalForm.avg_sumElim_eq_avg_avg square).symm
    _ = Probability.avg (fun assignment : HVertex
        (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
          (CommonAmbient.Factor.commonAmbientFactor F idx rows row assignment) ^ 2) := by
      rw [← avg_comp_equiv
        (Equiv.arrowCongr split (Equiv.refl V)) square]
      apply congrArg Probability.avg
      funext assignment
      simp [square, Equiv.arrowCongr_apply]
    _ = _ := by
      exact MainTheorem.Boundary.commonAmbientFactor_sq_avg_eq F idx rows row

end

end Grassmann.Pseudorandom
