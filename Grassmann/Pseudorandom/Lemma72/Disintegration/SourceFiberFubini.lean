import Grassmann.Pseudorandom.Section7.FiberReindex
import Grassmann.Pseudorandom.Eq30.RowSource
import Grassmann.Pseudorandom.Lemma72.Kernel.SourceFiberCovariance
import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound

/-!
# Source fibers and finite Fubini for Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30). Frequencies are
split into a static part (on the coordinates held fixed) and a live part (on the variables that
§7 Fourier-expands). A Fourier coefficient of the common-ambient factor
`CommonAmbient.Factor.commonAmbientFactor` at a form-(18) frequency is a fiber sum
`deltaFiberValue`: the sum of the Fourier coefficients of the zoom-level table
`theorem213ZoomLevelTable` (the rank-`i` level `f_{=i}`) over the source frequencies whose
transported static part equals the given static frequency, restricted to those whose live part
equals the given live frequency. This is proved for frequencies written in basis-(26) coordinates
(`form18Coefficient_eq_semanticStaticFiber`) and in form-(18) coordinates
(`form18Coefficient_eq_rawStaticFiber`). The rest of the file proves finite Fubini identities that
turn sums of products of such fiber sums over target frequencies into sums over source
frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v

/-- The Fourier coefficient of the common-ambient factor at the form-(18) frequency obtained from
a basis-(26) frequency `(staticFrequency, liveFrequency)` is the fiber sum, over source
frequencies with basis-(26) static part `staticFrequency`, of the zoom-level table's Fourier
coefficient restricted to source frequencies with live part `liveFrequency`. -/
theorem MainTheorem.Eq30.form18Coefficient_eq_semanticStaticFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (staticFrequency : data.source.simultaneousStaticIndex A → V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) s)
        (dualFrequencyAction
          (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
          (Sum.elim staticFrequency liveFrequency)) =
      deltaFiberValue
        (fun sourceFrequency : Fin idx.1 → V =>
          fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency *
            if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                (data.paperRows hnormal) s sourceFrequency = liveFrequency
              then 1 else 0)
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) s)
        staticFrequency := by
  classical
  rw [MainTheorem.Eq30.form18Coefficient_eq_paperSourceFiber
    data hnormal B hB F s staticFrequency liveFrequency]
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro sourceFrequency _
  by_cases hstatic :
      MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) s sourceFrequency = staticFrequency
  · by_cases hlive :
        MainTheorem.Eq30.paperRowSourceLiveFrequency data
            (data.paperRows hnormal) s sourceFrequency = liveFrequency
    · simp [hstatic, hlive]
    · simp [hstatic, hlive]
  · simp [hstatic]

/-- The Fourier coefficient of the common-ambient factor at the form-(18) frequency with static
part `staticFrequency` and live part `liveFrequency` is the fiber sum, over source frequencies
with form-(18) static part `staticFrequency`, of the zoom-level table's Fourier coefficient
restricted to source frequencies with live part `liveFrequency`. -/
theorem MainTheorem.Eq30.form18Coefficient_eq_rawStaticFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (staticFrequency : termOneD1StaticIndex data → V)
    (liveFrequency : termOneD1LiveIndex data → V) :
    fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) s)
        (MainTheorem.Eq30.rawSplitFrequency data
          staticFrequency liveFrequency) =
      deltaFiberValue
        (fun sourceFrequency : Fin idx.1 → V =>
          fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency *
            if termOneD1RowSourceLiveFrequency data s sourceFrequency =
                liveFrequency
              then 1 else 0)
        (termOneD1RowSourceStaticFrequency data s)
        staticFrequency := by
  classical
  change
    fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) s)
        (fun coord =>
          Sum.elim staticFrequency liveFrequency
            (termOneReprSplit data coord)) =
      deltaFiberValue
        (fun sourceFrequency : Fin idx.1 → V =>
          fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency *
            if termOneD1RowSourceLiveFrequency data s sourceFrequency =
                liveFrequency
              then 1 else 0)
        (termOneD1RowSourceStaticFrequency data s)
        staticFrequency
  rw [CommonAmbient.Factor.commonAmbientFactor_fourierCoeff_eq_sum_if
    B hB F idx (termOneCreprFin data) s]
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro sourceFrequency _
  let rawStatic :=
    termOneD1RowSourceStaticFrequency data s sourceFrequency
  let rawLive :=
    termOneD1RowSourceLiveFrequency data s sourceFrequency
  have hiff :
      dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap
            (termOneCreprFin data) s)
          sourceFrequency =
          (fun coord =>
            Sum.elim staticFrequency liveFrequency
              (termOneReprSplit data coord)) ↔
        rawStatic = staticFrequency ∧ rawLive = liveFrequency := by
    constructor
    · intro hfull
      constructor
      · funext static
        have h := congrFun hfull
          ((termOneReprSplit data).symm (Sum.inl static))
        simpa [rawStatic, termOneD1RowSourceStaticFrequency,
          MainTheorem.Boundary.commonAmbientCoeffMap] using h
      · funext live
        have h := congrFun hfull
          ((termOneReprSplit data).symm (Sum.inr live))
        simpa [rawLive, termOneD1RowSourceLiveFrequency,
          MainTheorem.Boundary.commonAmbientCoeffMap] using h
    · rintro ⟨hstatic, hlive⟩
      funext coord
      generalize hcoord : termOneReprSplit data coord = splitCoord
      rcases splitCoord with static | live
      · have hcoord' :
            coord = (termOneReprSplit data).symm (Sum.inl static) := by
          apply (termOneReprSplit data).injective
          rw [hcoord, (termOneReprSplit data).apply_symm_apply]
        rw [hcoord']
        simpa [rawStatic, termOneD1RowSourceStaticFrequency,
          MainTheorem.Boundary.commonAmbientCoeffMap] using
          congrFun hstatic static
      · have hcoord' :
            coord = (termOneReprSplit data).symm (Sum.inr live) := by
          apply (termOneReprSplit data).injective
          rw [hcoord, (termOneReprSplit data).apply_symm_apply]
        rw [hcoord']
        simpa [rawLive, termOneD1RowSourceLiveFrequency,
          MainTheorem.Boundary.commonAmbientCoeffMap] using
          congrFun hlive live
  change
    fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap
                (termOneCreprFin data) s)
              sourceFrequency =
            (fun coord =>
              Sum.elim staticFrequency liveFrequency
                (termOneReprSplit data coord))
          then 1 else 0) =
      if rawStatic = staticFrequency then
        fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency *
          (if rawLive = liveFrequency then 1 else 0)
      else 0
  by_cases hstatic : rawStatic = staticFrequency
  · by_cases hlive : rawLive = liveFrequency
    · rw [ite_eq_left hstatic, ite_eq_left hlive, ite_eq_left (hiff.mpr ⟨hstatic, hlive⟩)]
    · have hfull : ¬ dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap
            (termOneCreprFin data) s) sourceFrequency =
          (fun coord => Sum.elim staticFrequency liveFrequency
            (termOneReprSplit data coord)) := fun h => hlive (hiff.mp h).2
      rw [ite_eq_left hstatic, ite_eq_right hlive, ite_eq_right hfull, mul_zero]
  · have hfull : ¬ dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap
          (termOneCreprFin data) s) sourceFrequency =
        (fun coord => Sum.elim staticFrequency liveFrequency
          (termOneReprSplit data coord)) := fun h => hstatic (hiff.mp h).1
    rw [ite_eq_right hstatic, ite_eq_right hfull, mul_zero]

/-- Finite Fubini for two fiber sums against a kernel: summing
`deltaFiberValue first firstFrequency a * deltaFiberValue second secondFrequency b * kernel a b`
over all targets `a, b` equals summing `first x * second y * kernel (firstFrequency x)
(secondFrequency y)` over all sources `x, y`. -/
theorem sum_two_deltaFiberValue_mul_kernel
    {S T L M : Type*}
    [Fintype S] [Fintype T] [Fintype L] [Fintype M]
    [DecidableEq L] [DecidableEq M]
    (first : S → ℝ) (firstFrequency : S → L)
    (second : T → ℝ) (secondFrequency : T → M)
    (kernel : L → M → ℝ) :
    (∑ firstTarget : L, ∑ secondTarget : M,
      deltaFiberValue first firstFrequency firstTarget *
        deltaFiberValue second secondFrequency secondTarget *
          kernel firstTarget secondTarget) =
      ∑ firstSource : S, ∑ secondSource : T,
        first firstSource * second secondSource *
          kernel (firstFrequency firstSource) (secondFrequency secondSource) := by
  calc
    _ = ∑ firstTarget : L,
        deltaFiberValue first firstFrequency firstTarget *
          (∑ secondTarget : M,
            deltaFiberValue second secondFrequency secondTarget *
              kernel firstTarget secondTarget) := by
          apply Finset.sum_congr rfl
          intro firstTarget _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro secondTarget _
          ring
    _ = ∑ firstTarget : L,
        deltaFiberValue first firstFrequency firstTarget *
          (∑ secondSource : T,
            second secondSource *
              kernel firstTarget (secondFrequency secondSource)) := by
          apply Finset.sum_congr rfl
          intro firstTarget _
          rw [sum_deltaFiberValue_mul]
    _ = ∑ firstSource : S,
        first firstSource *
          (∑ secondSource : T,
            second secondSource *
              kernel (firstFrequency firstSource)
                (secondFrequency secondSource)) := by
          rw [sum_deltaFiberValue_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro firstSource _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro secondSource _
      ring

/-- The special case of `sum_two_deltaFiberValue_mul_kernel` whose kernel is a product of two
characters and two indicators `firstKey a = firstKey b`, `secondKey a = secondKey b`. -/
theorem sum_two_deltaFiberValue_mul_character_guards
    {S T L K M : Type*}
    [Fintype S] [Fintype T] [Fintype L]
    [DecidableEq L] [DecidableEq K] [DecidableEq M]
    (first : S → ℝ) (firstFrequency : S → L)
    (second : T → ℝ) (secondFrequency : T → L)
    (firstCharacter secondCharacter : L → ℝ)
    (firstKey : L → K) (secondKey : L → M) :
    (∑ firstTarget : L, ∑ secondTarget : L,
      ((((deltaFiberValue first firstFrequency firstTarget *
                deltaFiberValue second secondFrequency secondTarget) *
              firstCharacter firstTarget) *
            secondCharacter secondTarget) *
          (if firstKey firstTarget = firstKey secondTarget then 1 else 0)) *
        (if secondKey firstTarget = secondKey secondTarget then 1 else 0)) =
      ∑ firstSource : S, ∑ secondSource : T,
        ((((first firstSource * second secondSource) *
              firstCharacter (firstFrequency firstSource)) *
            secondCharacter (secondFrequency secondSource)) *
          (if firstKey (firstFrequency firstSource) =
              firstKey (secondFrequency secondSource) then 1 else 0)) *
        (if secondKey (firstFrequency firstSource) =
            secondKey (secondFrequency secondSource) then 1 else 0) := by
  let kernel : L → L → ℝ := fun firstTarget secondTarget =>
    firstCharacter firstTarget * secondCharacter secondTarget *
      (if firstKey firstTarget = firstKey secondTarget then 1 else 0) *
        (if secondKey firstTarget = secondKey secondTarget then 1 else 0)
  calc
    _ = ∑ firstTarget : L, ∑ secondTarget : L,
        deltaFiberValue first firstFrequency firstTarget *
          deltaFiberValue second secondFrequency secondTarget *
            kernel firstTarget secondTarget := by
          apply Finset.sum_congr rfl
          intro firstTarget _
          apply Finset.sum_congr rfl
          intro secondTarget _
          unfold kernel
          ring
    _ = ∑ firstSource : S, ∑ secondSource : T,
        first firstSource * second secondSource *
          kernel (firstFrequency firstSource)
            (secondFrequency secondSource) :=
      sum_two_deltaFiberValue_mul_kernel first firstFrequency
        second secondFrequency kernel
    _ = _ := by
      apply Finset.sum_congr rfl
      intro firstSource _
      apply Finset.sum_congr rfl
      intro secondSource _
      unfold kernel
      ring

/-- Finite Fubini for four fiber sums against a joint kernel, with the product of the four fiber
sums written in the order `4, 3, 2, 1`; it is `sum_four_deltaFiberValue_mul` after reordering the
factors. -/
theorem sum_four_deltaFiberValue_reverse_mul
    {S1 S2 S3 S4 : Type u} {L1 L2 L3 L4 : Type v}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [Fintype L1] [Fintype L2] [Fintype L3] [Fintype L4]
    [DecidableEq L1] [DecidableEq L2] [DecidableEq L3] [DecidableEq L4]
    (amplitude1 : S1 → ℝ) (frequency1 : S1 → L1)
    (amplitude2 : S2 → ℝ) (frequency2 : S2 → L2)
    (amplitude3 : S3 → ℝ) (frequency3 : S3 → L3)
    (amplitude4 : S4 → ℝ) (frequency4 : S4 → L4)
    (joint : L1 → L2 → L3 → L4 → ℝ) :
    (∑ target1 : L1, ∑ target2 : L2, ∑ target3 : L3, ∑ target4 : L4,
      ((((deltaFiberValue amplitude4 frequency4 target4 *
                deltaFiberValue amplitude3 frequency3 target3) *
              deltaFiberValue amplitude2 frequency2 target2) *
            deltaFiberValue amplitude1 frequency1 target1) *
          joint target1 target2 target3 target4)) =
      ∑ source1 : S1, ∑ source2 : S2, ∑ source3 : S3, ∑ source4 : S4,
        ((((amplitude4 source4 * amplitude3 source3) *
              amplitude2 source2) *
            amplitude1 source1) *
          joint (frequency1 source1) (frequency2 source2)
            (frequency3 source3) (frequency4 source4)) := by
  calc
    _ = ∑ target1 : L1, ∑ target2 : L2, ∑ target3 : L3, ∑ target4 : L4,
        deltaFiberValue amplitude1 frequency1 target1 *
          (deltaFiberValue amplitude2 frequency2 target2 *
            (deltaFiberValue amplitude3 frequency3 target3 *
              (deltaFiberValue amplitude4 frequency4 target4 *
                joint target1 target2 target3 target4))) := by
          apply Finset.sum_congr rfl
          intro target1 _
          apply Finset.sum_congr rfl
          intro target2 _
          apply Finset.sum_congr rfl
          intro target3 _
          apply Finset.sum_congr rfl
          intro target4 _
          ring
    _ = ∑ source1 : S1, ∑ source2 : S2, ∑ source3 : S3, ∑ source4 : S4,
        amplitude1 source1 *
          (amplitude2 source2 *
            (amplitude3 source3 *
              (amplitude4 source4 *
                joint (frequency1 source1) (frequency2 source2)
                  (frequency3 source3) (frequency4 source4)))) :=
      sum_four_deltaFiberValue_mul amplitude1 frequency1
        amplitude2 frequency2 amplitude3 frequency3 amplitude4 frequency4 joint
    _ = _ := by
      apply Finset.sum_congr rfl
      intro source1 _
      apply Finset.sum_congr rfl
      intro source2 _
      apply Finset.sum_congr rfl
      intro source3 _
      apply Finset.sum_congr rfl
      intro source4 _
      ring

end Grassmann.Pseudorandom
