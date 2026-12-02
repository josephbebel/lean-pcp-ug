import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.FirstThird.Transport
import Grassmann.Pseudorandom.Eq30.Diagonal.ConstraintReindex
import Grassmann.Pseudorandom.Eq30.StaticBatch.Shear

/-!
# Equation (30) translated first/third source mass

This leaf records the source-expanded M1/M3 mass produced by the obsolete
complete-source route.  It deliberately does not identify that translated
mass with the clean Term1 mass: the published proof removes the sigma shifts
during the preceding batchwise Cauchy--Schwarz steps.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The product of two transported source fibers is the single fiber on the
product source and product target. -/
theorem deltaFiberValue_mul_eq_productFiber
    {S T : Type*} {L M : Type*}
    [Fintype S] [Fintype T] [DecidableEq L] [DecidableEq M]
    (first : S → ℝ) (firstFrequency : S → L) (firstTarget : L)
    (third : T → ℝ) (thirdFrequency : T → M) (thirdTarget : M) :
    deltaFiberValue first firstFrequency firstTarget *
        deltaFiberValue third thirdFrequency thirdTarget =
      deltaFiberValue
        (fun source : S × T => first source.1 * third source.2)
        (fun source : S × T =>
          (firstFrequency source.1, thirdFrequency source.2))
        (firstTarget, thirdTarget) := by
  classical
  unfold deltaFiberValue
  rw [Finset.sum_mul]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro sourceFirst _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro sourceThird _
  by_cases hfirst : firstFrequency sourceFirst = firstTarget <;>
    by_cases hthird : thirdFrequency sourceThird = thirdTarget <;>
      simp [hfirst, hthird]

/-- The joint M1/M3 transported fiber for one pair of delta batches and one
physical source tuple. -/
noncomputable def MainTheorem.Eq30.firstThirdJointFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstGammaBar thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (delta : MainTheorem.Eq30.StaticDelta data V ×
      MainTheorem.Eq30.StaticDelta data V)
    (source : MainTheorem.Eq30.SourceTuple data V) : ℝ := by
  classical
  exact deltaFiberValue
    (fun frequencies : (Fin idx.1 → V) × (Fin idx.1 → V) =>
      MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 0
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            firstGammaBar 0 delta.1 0) frequencies.1 *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            thirdGammaBar 0 0 delta.2) frequencies.2)
    (fun frequencies : (Fin idx.1 → V) × (Fin idx.1 → V) =>
      (MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 0 frequencies.1,
        MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 2 frequencies.2))
    (dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1.1,
      dualFrequencyAction
        (Basis26.ThirdRow.k3Map data) source.1.2.2.1)

/-- The canonical M1/M3 square weight on one physical four-source tuple. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.firstThirdConstraintWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstGammaBar thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (source : MainTheorem.Eq30.SourceTuple data V) : ℝ :=
  Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperRowSourceFiber data B F
          (data.paperRows hnormal) 0
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            firstGammaBar 0 delta 0)
          (dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1.1) ^ 2) *
    Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperRowSourceFiber data B F
          (data.paperRows hnormal) 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            thirdGammaBar 0 0 delta)
          (dualFrequencyAction
            (Basis26.ThirdRow.k3Map data) source.1.2.2.1) ^ 2)

/-- The pre-shear M1/M3 weight is the product of the actual fixed-static live
Fourier coefficient squares.  Both source targets remain fixed. -/
theorem MainTheorem.Eq30.firstThirdConstraintWeight_eq_fourierCoeffSquares
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstGammaBar thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (source : MainTheorem.Eq30.SourceTuple data V) :
    MainTheorem.Eq30.firstThirdConstraintWeight data hnormal B F outer
        firstGammaBar thirdGammaBar source =
      Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 0
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                firstGammaBar 0 delta 0)
              (dualFrequencyAction
                (Basis26.FirstRow.k1Map data) source.1.1) ^ 2) *
        Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 2
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                thirdGammaBar 0 0 delta)
              (dualFrequencyAction
                (Basis26.ThirdRow.k3Map data) source.1.2.2.1) ^ 2) := by
  unfold MainTheorem.Eq30.firstThirdConstraintWeight
  apply congrArg₂ (fun first third : ℝ => first * third)
  · apply congrArg Probability.avg
    funext delta
    rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 0]
  · apply congrArg Probability.avg
    funext delta
    rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 2]

/-- The product of the independent M1 and M3 squares is exactly the square of
their joint transported fiber. -/
theorem MainTheorem.Eq30.firstThirdConstraintWeight_eq_jointFiberAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstGammaBar thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (source : MainTheorem.Eq30.SourceTuple data V) :
    MainTheorem.Eq30.firstThirdConstraintWeight data hnormal B F outer
        firstGammaBar thirdGammaBar source =
      Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V ×
        MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.firstThirdJointFiber data hnormal B F outer
            firstGammaBar thirdGammaBar delta source ^ 2) := by
  classical
  unfold MainTheorem.Eq30.firstThirdConstraintWeight
  rw [MainTheorem.Eq30.avg_mul_avg_eq_independentPairProductAvg]
  unfold MainTheorem.Eq30.independentPairProductAvg
  apply Probability.avg_eq_of_const
  intro delta
  unfold MainTheorem.Eq30.firstThirdJointFiber
  unfold MainTheorem.Eq30.paperRowSourceFiber
  rw [← mul_pow]
  rw [deltaFiberValue_mul_eq_productFiber]
  congr 2

/-- The pre-shear physical constrained mass corresponding to the first/third
factor in Lemma 7.2. -/
noncomputable def MainTheorem.Eq30.firstThirdConstraintMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun firstGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
        data.source.physicalConstraintSum A hnormal data.hUsup
          (MainTheorem.Eq30.firstThirdConstraintWeight
            data hnormal B F outer firstGammaBar thirdGammaBar))))

/-- The corrected first/third constraint mass is nonnegative.  This is the
square-root side condition used when Lemma 7.2 is inserted into equation (30). -/
theorem MainTheorem.Eq30.firstThirdConstraintMass_nonneg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    0 ≤ MainTheorem.Eq30.firstThirdConstraintMass data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.firstThirdConstraintMass
  apply Probability.avg_nonneg
  intro outer
  apply Probability.avg_nonneg
  intro firstGammaBar
  apply Probability.avg_nonneg
  intro thirdGammaBar
  unfold Basis26.Source.physicalConstraintSum
  apply Finset.sum_nonneg
  intro frequency _
  apply mul_nonneg
  · unfold MainTheorem.Eq30.firstThirdConstraintWeight
    exact mul_nonneg
      (Probability.avg_nonneg fun _ => sq_nonneg _)
      (Probability.avg_nonneg fun _ => sq_nonneg _)
  · split_ifs <;> norm_num

/-- Independent `GammaBar` averages of the first and third source squares are
the double average of their joint constraint weight.  This is the finite
Fubini step used pointwise in the complete-source reindex. -/
theorem MainTheorem.Eq30.avg_firstThirdSourceSquares_eq_constraintWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (source : MainTheorem.Eq30.SourceTuple data V) :
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        (MainTheorem.Eq30.sourceSquareMasses data hnormal B F
          rows outer gammaBarValues source).first) *
      Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        (MainTheorem.Eq30.sourceSquareMasses data hnormal B F
          rows outer gammaBarValues source).third) =
      Probability.avg (fun firstGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
          MainTheorem.Eq30.firstThirdConstraintWeight data hnormal B F outer
            firstGammaBar thirdGammaBar source)) := by
  unfold MainTheorem.Eq30.firstThirdConstraintWeight
  rw [avg_avg_mul_separable]
  unfold MainTheorem.Eq30.sourceSquareMasses
  apply congrArg₂ (fun first third : ℝ => first * third)
  · apply congrArg Probability.avg
    funext gammaBarValues
    exact MainTheorem.Eq30.firstSquareMass_eq_paperRow
      data hnormal B F hBasis rows (hrows 0) hfirst outer gammaBarValues
        source.1.1
  · apply congrArg Probability.avg
    funext gammaBarValues
    exact MainTheorem.Eq30.thirdSquareMass_eq_paperRow
      data hnormal B F hBasis rows (hrows 2) hthird outer gammaBarValues
        source.1.2.2.1

/-- The complete-source constraint reindex is exactly the translated M1/M3
mass.  This is the true endpoint of the source-expanded calculation; it is not
an identification with the clean paper Term1 mass. -/
theorem MainTheorem.Eq30.translatedFirstThirdBatchMass_eq_constraintMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal)) :
    MainTheorem.Eq30.translatedFirstThirdBatchMass data hnormal B F
        rows =
      MainTheorem.Eq30.firstThirdConstraintMass data hnormal B F := by
  classical
  rw [MainTheorem.Eq30.translatedFirstThirdBatchMass,
    MainTheorem.Eq30.firstThirdConstraintMass]
  apply congrArg Probability.avg
  funext outer
  simp_rw [data.source.physicalFourSourceConstraint_reindex
    A hnormal data.hUsup B hB]
  unfold Basis26.Source.paperReindexedConstraintSum
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro static _
  apply Finset.sum_congr rfl
  intro paper _
  let source := MainTheorem.Eq30.translatedSource data hnormal static paper
  change _ = Probability.avg (fun firstGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
    Probability.avg (fun thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
      MainTheorem.Eq30.firstThirdConstraintWeight data hnormal B F outer
        firstGammaBar thirdGammaBar source))
  exact MainTheorem.Eq30.avg_firstThirdSourceSquares_eq_constraintWeight
    data hnormal B F hBasis rows hrows hfirst hthird outer source

end Grassmann.Pseudorandom
