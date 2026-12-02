import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PsiSupport
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperRowSource

/-!
# The first and third rows do not read `Psi7b`

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The first and third rows have no component on
the static `Psi7b` block of basis (26). This file transfers that fact through the coordinate
equivalence `paperCoordinateEquiv` and to any row with the same row space. Consequently the
amplitudes and fibers of these rows do not depend on the `Psi7b` values, which is what makes
Cauchy–Schwarz over `Psi7b` in equation (30) apply to `M₂` and `M₄` alone.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v w

/-- `paperCoordinateEquiv` evaluates a static coordinate as the corresponding `Sum.inl`
coordinate in basis (26). -/
theorem Basis26.NormalForm.paperCoordinateEquiv_apply_static
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (z : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (static : data.source.simultaneousStaticIndex A) :
    data.paperCoordinateEquiv hnormal z
        (data.paperSplit.symm (Sum.inl static)) =
      (data.basis26Basis hnormal).repr z (Sum.inl static) := by
  change
    (LinearEquiv.funCongrLeft F2 F2
      (Fintype.equivFin (data.source.simultaneousSplitIndex A)).symm)
        ((Finsupp.linearEquivFunOnFinite F2 F2
          (data.source.simultaneousSplitIndex A))
            ((data.basis26Basis hnormal).repr z))
        ((Fintype.equivFin (data.source.simultaneousSplitIndex A))
          (Sum.inl static)) =
      (data.basis26Basis hnormal).repr z (Sum.inl static)
  rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rw [Equiv.symm_apply_apply, Finsupp.linearEquivFunOnFinite_apply]

/-- Every vector in the image of a row with the same row space as the first row has zero
`Psi7b` coordinates. -/
theorem MainTheorem.Eq30.firstRow_psi_coordinate_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hC : (data.paperRows hnormal 0).rowSpace = C.rowSpace)
    (x : Fin idx.1 → F2) (psi : Fin data.source.a7KernelCount) :
    ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm (Sum.inl (Sum.inr psi))) = 0 := by
  have hx :
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x) ∈
        (data.paperRows hnormal 0).rowSpace := by
    rw [hC]
    exact LinearMap.mem_range_self
      (C : (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) x
  change ((C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin data.paperDimension → F2)) x) ∈
    (data.paperRow hnormal (data.HN.normalForm.C 0)).rowSpace at hx
  rw [data.paperRow_rowSpace] at hx
  rcases hx with ⟨z, hz, hzx⟩
  rw [← hzx]
  exact (data.paperCoordinateEquiv_apply_static hnormal z (Sum.inr psi)).trans
    (data.source.basis26FirstRowPsi_eq_zero A hnormal data.hUsup
      ⟨z, data.HN.normalForm.rowSpace_eq 0 ▸ hz⟩ psi)

/-- Every vector in the image of a row with the same row space as the third row has zero
`Psi7b` coordinates. -/
theorem MainTheorem.Eq30.thirdRow_psi_coordinate_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hC : (data.paperRows hnormal 2).rowSpace = C.rowSpace)
    (x : Fin idx.1 → F2) (psi : Fin data.source.a7KernelCount) :
    ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm (Sum.inl (Sum.inr psi))) = 0 := by
  have hx :
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x) ∈
        (data.paperRows hnormal 2).rowSpace := by
    rw [hC]
    exact LinearMap.mem_range_self
      (C : (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) x
  change ((C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin data.paperDimension → F2)) x) ∈
    (data.paperRow hnormal (data.HN.normalForm.C 2)).rowSpace at hx
  rw [data.paperRow_rowSpace] at hx
  rcases hx with ⟨z, hz, hzx⟩
  rw [← hzx]
  exact (data.paperCoordinateEquiv_apply_static hnormal z (Sum.inr psi)).trans
    (data.source.basis26ThirdRowPsi_eq_zero A hnormal data.hUsup
      ⟨z, data.HN.normalForm.rowSpace_eq 2 ▸ hz⟩ psi)

/-- The first row's dual source frequency is zero on every static `Psi7b`
coordinate. -/
theorem MainTheorem.Eq30.firstRowSourceStaticFrequency_psi_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V) (psi : Fin data.source.a7KernelCount) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency
        data rows 0 frequency (Sum.inr psi) = 0 := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  rw [MainTheorem.Eq30.firstRow_psi_coordinate_eq_zero
    data hnormal (rows 0) (hrows 0) (Pi.single k 1) psi]
  simp

/-- The third row's dual source frequency is zero on every static `Psi7b`
coordinate. -/
theorem MainTheorem.Eq30.thirdRowSourceStaticFrequency_psi_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V) (psi : Fin data.source.a7KernelCount) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency
        data rows 2 frequency (Sum.inr psi) = 0 := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  rw [MainTheorem.Eq30.thirdRow_psi_coordinate_eq_zero
    data hnormal (rows 2) (hrows 2) (Pi.single k 1) psi]
  simp

/-- A character on a sum type `Left ⊕ Right` is unchanged when its assignments agree on
the left and its frequency vanishes on the right. -/
theorem hCharacter_eq_of_right_frequency_zero
    {Left Right V : Type*} [Fintype Left] [Fintype Right]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (frequency : Left ⊕ Right → V)
    (x y : Left ⊕ Right → V)
    (hright : ∀ right, frequency (Sum.inr right) = 0)
    (hleft : ∀ left, x (Sum.inl left) = y (Sum.inl left)) :
    hCharacter B frequency x = hCharacter B frequency y := by
  classical
  unfold hCharacter
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro left _
    rw [hleft left]
  · apply Finset.prod_congr rfl
    intro right _
    rw [hright right]
    simp [walsh]

/-- A row amplitude whose static frequency vanishes on `Psi7b` takes the same value at two static
assignments that agree off the `Psi7b` block. -/
theorem MainTheorem.Eq30.paperRowSourceAmplitude_eq_of_psi_frequency_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (frequency : Fin idx.1 → V)
    (hpsi : ∀ psi : Fin data.source.a7KernelCount,
      MainTheorem.Eq30.paperRowSourceStaticFrequency
        data rows s frequency (Sum.inr psi) = 0)
    (static static' : HVertex (data.source.simultaneousStaticIndex A) V)
    (hrest : ∀ rest,
      static (Sum.inl rest) = static' (Sum.inl rest)) :
    MainTheorem.Eq30.paperRowSourceAmplitude
        data B F rows s static frequency =
      MainTheorem.Eq30.paperRowSourceAmplitude
        data B F rows s static' frequency := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  apply congrArg (fun character =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) frequency * character)
  exact hCharacter_eq_of_right_frequency_zero B
    (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows s frequency)
    static static' hpsi hrest

/-- If the static frequencies of a row vanish on `Psi7b`, then every fiber of its amplitudes takes
the same value at two static assignments that agree off the `Psi7b` block. -/
theorem MainTheorem.Eq30.deltaFiberValue_paperRowSourceAmplitude_eq_of_psi_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Target : Type w} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (hpsi : ∀ (frequency : Fin idx.1 → V)
        (psi : Fin data.source.a7KernelCount),
      MainTheorem.Eq30.paperRowSourceStaticFrequency
        data rows s frequency (Sum.inr psi) = 0)
    (static static' : HVertex (data.source.simultaneousStaticIndex A) V)
    (hrest : ∀ rest,
      static (Sum.inl rest) = static' (Sum.inl rest))
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static)
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s static')
        sourceFrequency target := by
  classical
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro frequency _
  rw [MainTheorem.Eq30.paperRowSourceAmplitude_eq_of_psi_frequency_zero
    data B F rows s frequency (hpsi frequency) static static' hrest]

end Grassmann.Pseudorandom
