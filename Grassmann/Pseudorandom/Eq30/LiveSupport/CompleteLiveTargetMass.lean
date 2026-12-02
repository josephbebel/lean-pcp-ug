import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteLiveTargetCauchy

/-!
# Signed live-target square masses for equation (30)

Cauchy--Schwarz is applied only after the signed M1/M3 live amplitude has
been formed.  Targets outside its support are masked, so their irrelevant
M4/M2 amplitudes introduce no spurious square mass.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

namespace MainTheorem.Eq30

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The signed M1/M3 target amplitude is squared only after summing inside
each completed live-frequency fiber. -/
noncomputable def firstThirdLiveSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact ∑ target,
    construction.firstThirdLiveAmplitude hnormal B F outer target ^ 2

/-- The affine M4 square mass summed over completed live targets. -/
noncomputable def fourthTargetSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact ∑ target,
    fourthLiveSquareMass construction hnormal B F outer target

/-- The complete fixed-outer target pairing is bounded by the geometric mean
of the signed M1/M3 square mass and the exact M2-times-M4 square mass. -/
theorem fixedOuterTargetPairing_abs_le_liveMasses
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    |completeFixedOuterTargetPairing construction hnormal B F outer| ≤
      Real.sqrt (firstThirdLiveSquareMass construction hnormal B F outer) *
        Real.sqrt
          (secondLiveSquareMass construction hnormal B F outer *
            fourthTargetSquareMass construction hnormal B F outer) := by
  classical
  letI := construction.form18Fintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  let firstAmplitude := construction.firstThirdLiveAmplitude hnormal B F outer
  let secondAmplitude := fun target =>
    liveTargetTermTwoConvolution construction hnormal B F outer target
  let supportedSecond := fun target =>
    if firstAmplitude target = 0 then 0 else secondAmplitude target
  have hpairing :
      completeFixedOuterTargetPairing construction hnormal B F outer =
        ∑ target, firstAmplitude target * supportedSecond target := by
    unfold completeFixedOuterTargetPairing
    simp_rw [fourthSecondLiveAmplitude_eq_liveTargetConvolution
      construction hnormal B hB F outer]
    apply Finset.sum_congr rfl
    intro target _
    change firstAmplitude target * secondAmplitude target =
      firstAmplitude target * supportedSecond target
    by_cases htarget : firstAmplitude target = 0
    · simp [supportedSecond, htarget]
    · simp [supportedSecond, htarget]
  have hsecond_nonneg :
      0 ≤ secondLiveSquareMass construction hnormal B F outer := by
    unfold secondLiveSquareMass fixedSharedSecondSquareMass
    positivity
  have hfourth_nonneg (target) :
      0 ≤ fourthLiveSquareMass construction hnormal B F outer target := by
    unfold fourthLiveSquareMass fixedSharedFourthSquareMass
    positivity
  have hsupported (target) :
      supportedSecond target ^ 2 ≤
        secondLiveSquareMass construction hnormal B F outer *
          fourthLiveSquareMass construction hnormal B F outer target := by
    by_cases htarget : firstAmplitude target = 0
    · rw [show supportedSecond target = 0 by simp [supportedSecond, htarget]]
      rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      exact mul_nonneg hsecond_nonneg (hfourth_nonneg target)
    · rw [show supportedSecond target = secondAmplitude target by
        simp [supportedSecond, htarget]]
      apply liveTargetTermTwoConvolution_sq_le
      intro shared
      exact firstThirdLiveAmplitude_sharedProjection_eq_zero
        construction hnormal B hB F outer target htarget shared
  have hsquares :
      (∑ target, supportedSecond target ^ 2) ≤
        secondLiveSquareMass construction hnormal B F outer *
          fourthTargetSquareMass construction hnormal B F outer := by
    calc
      _ ≤ ∑ target,
          secondLiveSquareMass construction hnormal B F outer *
            fourthLiveSquareMass construction hnormal B F outer target := by
        apply Finset.sum_le_sum
        intro target _
        exact hsupported target
      _ = _ := by
        unfold fourthTargetSquareMass
        rw [Finset.mul_sum]
  rw [hpairing]
  have hcauchy := two_factor_sum_mul_abs_le_sqrt_sums
    firstAmplitude supportedSecond
  have hsqrt :
      Real.sqrt (∑ target, supportedSecond target ^ 2) ≤
        Real.sqrt
          (secondLiveSquareMass construction hnormal B F outer *
            fourthTargetSquareMass construction hnormal B F outer) :=
    Real.sqrt_le_sqrt hsquares
  apply hcauchy.trans
  unfold firstThirdLiveSquareMass
  exact mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
