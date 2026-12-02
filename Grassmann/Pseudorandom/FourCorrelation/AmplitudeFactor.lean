import Grassmann.Pseudorandom.Eq30.FourthPsi.K4Square
import Grassmann.Pseudorandom.Eq30.FourthSquare.DeltaOrthogonality

/-!
# The M4 `GammaBar` amplitude factorization

Salvaged from `Eq30/FourthGammaBarPsiGuard.lean` (2026-08-21): the old-coordinate
`GammaBar` clearing leaf `fourthGammaBarFrequency_eq_of_k4_psi_qDelta_eq` and its
sole consumer were deleted as a confirmed dead end (their only downstream
theorem, `paperStaticLiveCorrelation_abs_le_batchMasses`, has no consumer
anywhere in the tree).  This lemma, however, is a genuine, independently
useful Fourier-amplitude factorization with no remaining live use in this
file, so it is kept here rather than deleted with the rest.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The `GammaBar` assignment multiplies one M4 source amplitude by the
character at its own complete-source `GammaBar` frequency.  This is
`MainTheorem.Eq30.fourthRowCharacter_gammaBar_factor` read at the amplitude
rather than at the bare character. -/
theorem MainTheorem.Eq30.fourthSourceAmplitude_gammaBar_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F
        (data.paperRows hnormal) 3
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues psiValues deltaP deltaQ) frequency =
      hCharacter B
          (data.source.fourthGammaBarFrequency A hnormal data.hUsup
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency))
          gammaBarValues *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer 0
            psiValues deltaP deltaQ) frequency := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  rw [MainTheorem.Eq30.fourthRowCharacter_gammaBar_factor data hnormal B
    outer gammaBarValues psiValues deltaP deltaQ frequency _ rfl]
  ring

end Grassmann.Pseudorandom
