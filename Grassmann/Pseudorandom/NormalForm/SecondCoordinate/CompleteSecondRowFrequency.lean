import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.GeneratedSecondRowCoordinates
import Grassmann.Pseudorandom.Fourier.Pullback

/-!
# Second-row frequency cancellation in the complete basis

The exact semantic support of every physical M2 row is lifted to the
dual-frequency cancellation used in the Term2 part of equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

universe v

/-- Coordinates of a generated physical row in the complete basis (26). -/
noncomputable def CompleteBasis26.rowCoordinateMap {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (construction : CompleteBasis26 A) (row : Fin 4) :
    (Fin i → F2) →ₗ[F2]
      (CompleteBasis26Index A construction.removedBlock construction.complement → F2) :=
  (Finsupp.linearEquivFunOnFinite F2 F2
      (CompleteBasis26Index A construction.removedBlock construction.complement)).toLinearMap.comp
    (construction.ambientBasis.repr.toLinearMap.comp
      ((FullRowRankMap.fourRowSpaceFactorMap A row :
          FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
        (Fin i → F2) →ₗ[F2] GeneratedAmbient A))

/-- Every dual M2 frequency vanishes outside the exact semantic M2 support of
the complete basis (26). -/
theorem CompleteBasis26.secondRow_frequency_zero {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (construction : CompleteBasis26 A)
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (frequency : Fin i → V)
    (coordinate :
      CompleteBasis26Index A construction.removedBlock construction.complement)
    (hcoordinate : ¬completeBasis26IsSecondRow A construction.removedBlock
      construction.complement coordinate) :
    dualFrequencyAction (construction.rowCoordinateMap 1) frequency
        coordinate = 0 := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro source _
  have hrow :
      ((FullRowRankMap.fourRowSpaceFactorMap A 1 :
          FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
        (Fin i → F2) →ₗ[F2]
          (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
          (Pi.single source 1) ∈ Assembly.generatedFactorRowSpace A 1 :=
    ⟨Pi.single source 1, rfl⟩
  have hzero := construction.secondRow_coordinate_zero
    (((FullRowRankMap.fourRowSpaceFactorMap A 1 :
        FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
      (Fin i → F2) →ₗ[F2]
        (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
      (Pi.single source 1))
    hrow coordinate hcoordinate
  change construction.ambientBasis.repr
      (((FullRowRankMap.fourRowSpaceFactorMap A 1 :
          FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
        (Fin i → F2) →ₗ[F2]
          (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
        (Pi.single source 1))
        coordinate • frequency source = 0
  rw [hzero]
  simp

end Grassmann.Pseudorandom.NormalForm.Generated
