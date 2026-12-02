import Grassmann.Pseudorandom.Eq30.FirstThird.ConditionedMass

/-!
# Static row squares in equation (30)

This file expands the physical M1 and M3 source fibers as partial Fourier sums in the form-(18)
static coordinates. Character orthogonality is applied only after these signed sums have been
squared.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- A paper-row source fiber is its partial static Fourier expansion in the
form-(18) coordinates. -/
theorem MainTheorem.Eq30.paperRowSourceFiber_eq_form18FiberSum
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
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperRowSourceFiber data B F (data.paperRows hnormal)
        s static liveFrequency =
      ∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
        fourierCoeff B
            (CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) s)
            (dualFrequencyAction
              (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
              (Sum.elim staticFrequency liveFrequency)) *
          hCharacter B staticFrequency static := by
  rw [← MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F (data.paperRows hnormal)]
  exact MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_form18FiberSum
    data hnormal B hB F s static liveFrequency

/-- The translated first-row square before static character orthogonality. -/
noncomputable def MainTheorem.Eq30.translatedFirstSquare
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) : ℝ :=
  MainTheorem.Eq30.doubleAverageSquare (fun gammaBar delta =>
    MainTheorem.Eq30.paperRowSourceFiber data B F (data.paperRows hnormal) 0
      (MainTheorem.Eq30.firstTranslatedStaticAssignment data outer gammaBar delta)
      (MainTheorem.Eq30.firstTranslatedLiveFrequency data hnormal
        fourthStatic roles))

/-- The translated third-row square before static character orthogonality. -/
noncomputable def MainTheorem.Eq30.translatedThirdSquare
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) : ℝ :=
  MainTheorem.Eq30.doubleAverageSquare (fun gammaBar delta =>
    MainTheorem.Eq30.paperRowSourceFiber data B F (data.paperRows hnormal) 2
      (MainTheorem.Eq30.thirdTranslatedStaticAssignment data outer gammaBar delta)
      (MainTheorem.Eq30.thirdTranslatedLiveFrequency data hnormal
        fourthStatic roles))

/-- The translated M1 square after partial Fourier expansion. -/
noncomputable abbrev MainTheorem.Eq30.firstForm18StaticSquare
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) : ℝ :=
  MainTheorem.Eq30.doubleAverageSquare (fun gammaBar delta =>
    ∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
      MainTheorem.Eq30.firstShiftedCoefficient data hnormal B F
          fourthStatic roles staticFrequency *
        hCharacter B staticFrequency
          (MainTheorem.Eq30.firstTranslatedStaticAssignment
            data outer gammaBar delta))

/-- The translated M3 square after partial Fourier expansion. -/
noncomputable abbrev MainTheorem.Eq30.thirdForm18StaticSquare
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) : ℝ :=
  MainTheorem.Eq30.doubleAverageSquare (fun gammaBar delta =>
    ∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
      MainTheorem.Eq30.thirdShiftedCoefficient data hnormal B F
          fourthStatic roles staticFrequency *
        hCharacter B staticFrequency
          (MainTheorem.Eq30.thirdTranslatedStaticAssignment
            data outer gammaBar delta))

/-- The translated M1 source fiber is its partial Fourier sum with the shifted
coefficient held opaque. -/
theorem MainTheorem.Eq30.firstSourceFiberFourierExpansion
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (delta : MainTheorem.Eq30.StaticDelta data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.paperRowSourceFiber data B F (data.paperRows hnormal) 0
        (MainTheorem.Eq30.firstTranslatedStaticAssignment
          data outer gammaBar delta)
        (MainTheorem.Eq30.firstTranslatedLiveFrequency data hnormal
          fourthStatic roles) =
      ∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
        MainTheorem.Eq30.firstShiftedCoefficient data hnormal B F
            fourthStatic roles staticFrequency *
          hCharacter B staticFrequency
            (MainTheorem.Eq30.firstTranslatedStaticAssignment
              data outer gammaBar delta) := by
  rw [MainTheorem.Eq30.paperRowSourceFiber_eq_form18FiberSum
    data hnormal B hB F 0
      (MainTheorem.Eq30.firstTranslatedStaticAssignment
        data outer gammaBar delta)
      (MainTheorem.Eq30.firstTranslatedLiveFrequency data hnormal
        fourthStatic roles)]
  apply Finset.sum_congr rfl
  intro staticFrequency _
  unfold MainTheorem.Eq30.firstShiftedCoefficient
  rfl

/-- The translated M3 source fiber is its partial Fourier sum with the shifted
coefficient held opaque. -/
theorem MainTheorem.Eq30.thirdSourceFiberFourierExpansion
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (delta : MainTheorem.Eq30.StaticDelta data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.paperRowSourceFiber data B F (data.paperRows hnormal) 2
        (MainTheorem.Eq30.thirdTranslatedStaticAssignment
          data outer gammaBar delta)
        (MainTheorem.Eq30.thirdTranslatedLiveFrequency data hnormal
          fourthStatic roles) =
      ∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
        MainTheorem.Eq30.thirdShiftedCoefficient data hnormal B F
            fourthStatic roles staticFrequency *
          hCharacter B staticFrequency
            (MainTheorem.Eq30.thirdTranslatedStaticAssignment
              data outer gammaBar delta) := by
  rw [MainTheorem.Eq30.paperRowSourceFiber_eq_form18FiberSum
    data hnormal B hB F 2
      (MainTheorem.Eq30.thirdTranslatedStaticAssignment
        data outer gammaBar delta)
      (MainTheorem.Eq30.thirdTranslatedLiveFrequency data hnormal
        fourthStatic roles)]
  apply Finset.sum_congr rfl
  intro staticFrequency _
  unfold MainTheorem.Eq30.thirdShiftedCoefficient
  rfl

end Grassmann.Pseudorandom
