import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PrivateStaticSupport
import Grassmann.Pseudorandom.Eq30.Third.DeltaFrequency

/-!
# M3 frequency on every private static `P`/`Q` pair

`Eq30.Third.DeltaFrequency` transfers the `Δ_[2:m]` case of equation (26) of Khot–Minzer–Safra
(ECCC TR18-006), equality of the `M3` coordinates on the `P` and `Q` copies, to the paper
coordinates and then to the dual source frequency of equation (30). This file does the same at
every private static slot, including those of `Ω₁` and `Ω₂`, using
`Basis26.Source.thirdRow_privateP_eq_privateQ_physical`. The result is used in the proof of
`MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- If `C` has the same rowspace as the third paper row, then every vector `C x` has equal paper
coordinates on the `P` and `Q` copies of any private static slot. -/
theorem MainTheorem.Eq30.thirdRow_privateStatic_coordinate_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hC : (data.paperRows hnormal 2).rowSpace = C.rowSpace)
    (x : Fin idx.1 → F2)
    (slot : CleanKStaticPrivatePQIndex data.source.deltaTailCount
      data.source.omega1Count data.source.omega2Count) :
    ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm
          (Sum.inl (data.source.privatePStaticIndex A slot))) =
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm
          (Sum.inl (data.source.privateQStaticIndex A slot))) := by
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
            (Sum.inl (data.source.privatePStaticIndex A slot))) =
        (data.basis26Basis hnormal).repr z
          (Sum.inl (data.source.privatePStaticIndex A slot)) :=
      data.paperCoordinateEquiv_apply_static hnormal z
        (data.source.privatePStaticIndex A slot)
    _ = (data.basis26Basis hnormal).repr z
          (Sum.inl (data.source.privateQStaticIndex A slot)) :=
      data.source.thirdRow_privateP_eq_privateQ_physical A hnormal data.hUsup
        ⟨z, hzPhysical⟩ slot
    _ = data.paperCoordinateEquiv hnormal z
          (data.paperSplit.symm
            (Sum.inl (data.source.privateQStaticIndex A slot))) :=
      (data.paperCoordinateEquiv_apply_static hnormal z
        (data.source.privateQStaticIndex A slot)).symm

/-- The `M₃` dual source frequency agrees on the `P` and `Q` copies of every
private static slot. -/
theorem MainTheorem.Eq30.thirdRowSourceStaticFrequency_privateP_eq_privateQ
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V)
    (slot : CleanKStaticPrivatePQIndex data.source.deltaTailCount
      data.source.omega1Count data.source.omega2Count) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency
        (data.source.privatePStaticIndex A slot) =
      MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency
        (data.source.privateQStaticIndex A slot) := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_congr rfl
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  rw [MainTheorem.Eq30.thirdRow_privateStatic_coordinate_eq
    data hnormal (rows 2) (hrows 2) (Pi.single k 1) slot]

end Grassmann.Pseudorandom
