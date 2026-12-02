import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.DeltaSupport
import Grassmann.Pseudorandom.Eq30.Psi.Support

/-!
# M3 frequency on the private-Delta pair

Every vector of the rowspace of the third row `M3` has equal basis-(26) coordinates on the `P`
and `Q` copies of each private `Delta` coordinate (`thirdRow_pDelta_eq_qDelta`). This file
transfers that equality to the paper coordinates of any map with the same rowspace as `M3`, and
then to the dual source frequency of `M3` used in equation (30) of the proof of Lemma 7.2 of
Khot–Minzer–Safra (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- If `C` has the same rowspace as the third paper row, then every vector `C x` has equal paper
coordinates on the `P` and `Q` copies of each private `Delta` coordinate. -/
theorem MainTheorem.Eq30.thirdRow_pDelta_coordinate_eq_qDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hC : (data.paperRows hnormal 2).rowSpace = C.rowSpace)
    (x : Fin idx.1 → F2) (delta : Fin data.source.deltaTailCount) :
    ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm
          (Sum.inl (data.source.pDeltaStaticIndex A delta))) =
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm
          (Sum.inl (data.source.qDeltaStaticIndex A delta))) := by
  have hx :
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x) ∈
        (data.paperRows hnormal 2).rowSpace := by
    rw [hC]
    exact LinearMap.mem_range_self
      (C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x
  change ((C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin data.paperDimension → F2)) x) ∈
    (data.paperRow hnormal (data.HN.normalForm.C 2)).rowSpace at hx
  rw [data.paperRow_rowSpace] at hx
  rcases hx with ⟨z, hz, hzx⟩
  have hzPhysical : z ∈ Basis26.PhysicalRowSpace A 2 := by
    change z ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace
    rw [← data.HN.normalForm.rowSpace_eq 2]
    exact hz
  rw [← hzx]
  calc
    data.paperCoordinateEquiv hnormal z
          (data.paperSplit.symm
            (Sum.inl (data.source.pDeltaStaticIndex A delta))) =
        (data.basis26Basis hnormal).repr z
          (Sum.inl (data.source.pDeltaStaticIndex A delta)) :=
      data.paperCoordinateEquiv_apply_static hnormal z
        (data.source.pDeltaStaticIndex A delta)
    _ = (data.basis26Basis hnormal).repr z
          (Sum.inl (data.source.qDeltaStaticIndex A delta)) :=
      data.source.thirdRow_pDelta_eq_qDelta A hnormal data.hUsup
        ⟨z, hzPhysical⟩ delta
    _ = data.paperCoordinateEquiv hnormal z
          (data.paperSplit.symm
            (Sum.inl (data.source.qDeltaStaticIndex A delta))) :=
      (data.paperCoordinateEquiv_apply_static hnormal z
        (data.source.qDeltaStaticIndex A delta)).symm

/-- The `M3` dual source frequency takes equal values on the `P`-`Delta` and `Q`-`Delta` copies of
each private `Delta` coordinate. -/
theorem MainTheorem.Eq30.thirdRowSourceStaticFrequency_pDelta_eq_qDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V) (delta : Fin data.source.deltaTailCount) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency
        (data.source.pDeltaStaticIndex A delta) =
      MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency
        (data.source.qDeltaStaticIndex A delta) := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_congr rfl
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  rw [MainTheorem.Eq30.thirdRow_pDelta_coordinate_eq_qDelta
    data hnormal (rows 2) (hrows 2) (Pi.single k 1) delta]

end Grassmann.Pseudorandom
