import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.BasisCoordinates
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperSource
import Grassmann.Pseudorandom.Section7.PullbackDiagonal

/-!
# Equation (30) full source kernel diagnostic

The simultaneous basis-(26) correlation is the signed four-source Fourier
diagonal cut out by the full row-frequency constraint.  This gives an exact
comparison boundary for the direct partial-Fourier route; it is not the
analytic input to equation (30), because its four factors are still expanded
over their complete row sources.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open scoped BigOperators

universe v

/-- The simultaneous-static part of the four transported row frequencies. -/
noncomputable def MainTheorem.Eq30.paperSourceStaticSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (fourth third second first : Fin idx.1 → V) :
    data.source.simultaneousStaticIndex A → V :=
  MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 3 fourth +
      MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 third +
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 1 second +
  MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 0 first

/-- The simultaneous-live part of the four transported row frequencies. -/
noncomputable def MainTheorem.Eq30.paperSourceLiveSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (fourth third second first : Fin idx.1 → V) :
    data.source.simultaneousLiveIndex → V :=
  MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3 fourth +
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2 third +
    MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1 second +
  MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 0 first

/-- The four original zoom frequencies whose transported row frequencies sum
to zero separately in the simultaneous-static and simultaneous-live paper
coordinates. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.sourceKernelDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  let coefficient := fourierCoeff B (theorem213ZoomLevelTable F idx)
  ∑ fourth : Fin idx.1 → V, ∑ first : Fin idx.1 → V,
    ∑ second : Fin idx.1 → V, ∑ third : Fin idx.1 → V,
      coefficient fourth * coefficient third *
          coefficient second * coefficient first *
        if
          MainTheorem.Eq30.paperSourceStaticSum
              data (data.paperRows hnormal) fourth third second first = 0 ∧
            MainTheorem.Eq30.paperSourceLiveSum
              data (data.paperRows hnormal) fourth third second first = 0
        then 1 else 0

/-- The full paper-coordinate zero-frequency constraint is exactly the
conjunction of its simultaneous-static and simultaneous-live constraints.

This split records how the full-source diagnostic relates to the primal
static/live decomposition.  The equation-(29) proof itself must stay at the
partial-Fourier boundary where the fourth factor is a genuine K4
coefficient. -/
theorem MainTheorem.Eq30.paperSourceFrequencySum_eq_zero_iff_static_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth third second first : Fin idx.1 → V) :
    (dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap
              (data.paperRows hnormal) 3) fourth +
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap
              (data.paperRows hnormal) 2) third +
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap
            (data.paperRows hnormal) 1) second +
      dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap
          (data.paperRows hnormal) 0) first = 0) ↔
      MainTheorem.Eq30.paperSourceStaticSum
          data (data.paperRows hnormal) fourth third second first = 0 ∧
        MainTheorem.Eq30.paperSourceLiveSum
          data (data.paperRows hnormal) fourth third second first = 0 := by
  unfold MainTheorem.Eq30.paperSourceStaticSum
    MainTheorem.Eq30.paperSourceLiveSum
  constructor
  · intro hzero
    constructor
    · funext static
      exact congrFun hzero (data.paperSplit.symm (Sum.inl static))
    · funext live
      exact congrFun hzero (data.paperSplit.symm (Sum.inr live))
  · rintro ⟨hstatic, hlive⟩
    funext coordinate
    rcases hsplit : data.paperSplit coordinate with static | live
    · have hcoordinate :
          coordinate = data.paperSplit.symm (Sum.inl static) := by
        calc
          coordinate = data.paperSplit.symm (data.paperSplit coordinate) :=
            (data.paperSplit.symm_apply_apply coordinate).symm
          _ = data.paperSplit.symm (Sum.inl static) := congrArg _ hsplit
      rw [hcoordinate]
      exact congrFun hstatic static
    · have hcoordinate :
          coordinate = data.paperSplit.symm (Sum.inr live) := by
        calc
          coordinate = data.paperSplit.symm (data.paperSplit coordinate) :=
            (data.paperSplit.symm_apply_apply coordinate).symm
          _ = data.paperSplit.symm (Sum.inr live) := congrArg _ hsplit
      rw [hcoordinate]
      exact congrFun hlive live

/-- Fourier inversion of the static half of the joint source constraint
recovers the fixed-static full-source diagonal.  This exact identity is useful
for comparison, but the equation-(30) estimate must not expand its genuine K4
coefficient through this complete-source representation. -/
theorem MainTheorem.Eq30.sourceKernelDiagonal_eq_avg_fixedStaticSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.sourceKernelDiagonal data hnormal B F =
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperFixedStaticSourceDiagonal
          data B F (data.paperRows hnormal) static) := by
  classical
  unfold MainTheorem.Eq30.sourceKernelDiagonal
    MainTheorem.Eq30.paperFixedStaticSourceDiagonal
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro fourth _
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro third _
  let rows := data.paperRows hnormal
  let coefficient := fourierCoeff B (theorem213ZoomLevelTable F idx)
  let static4 :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 3 fourth
  let static3 :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 third
  let static2 :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 1 second
  let static1 :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 0 first
  let liveZero : Prop :=
    MainTheorem.Eq30.paperSourceLiveSum
      data rows fourth third second first = 0
  let staticZero : Prop :=
    MainTheorem.Eq30.paperSourceStaticSum
      data rows fourth third second first = 0
  let product :=
    coefficient fourth * coefficient third *
      coefficient second * coefficient first
  have hstaticZero :
      staticZero ↔ ∀ i, static4 i + static3 i + static2 i + static1 i = 0 := by
    unfold staticZero MainTheorem.Eq30.paperSourceStaticSum
      static4 static3 static2 static1
    constructor
    · intro h i
      exact congrFun h i
    · intro h
      funext i
      exact h i
  have haverage :
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperRowSourceAmplitude
                data B F rows 3 static fourth *
              MainTheorem.Eq30.paperRowSourceAmplitude
                data B F rows 2 static third *
            MainTheorem.Eq30.paperRowSourceAmplitude
              data B F rows 1 static second *
          MainTheorem.Eq30.paperRowSourceAmplitude
            data B F rows 0 static first) =
        product * if staticZero then 1 else 0 := by
    calc
      _ = Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          product *
            (hCharacter B static4 static * hCharacter B static3 static *
              hCharacter B static2 static * hCharacter B static1 static)) := by
        apply Probability.avg_eq_of_const
        intro static
        unfold MainTheorem.Eq30.paperRowSourceAmplitude product coefficient
          static4 static3 static2 static1
        ring
      _ = product *
          if (∀ i, static4 i + static3 i + static2 i + static1 i = 0)
          then 1 else 0 :=
        avg_const_mul_hCharacter_four_mul_eq_if_sum_eq_zero
          B hB product static4 static3 static2 static1
      _ = product * if staticZero then 1 else 0 := by
        rw [if_congr hstaticZero.symm rfl rfl]
  change
    product * (if staticZero ∧ liveZero then 1 else 0) =
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperRowSourceAmplitude
                data B F rows 3 static fourth *
              MainTheorem.Eq30.paperRowSourceAmplitude
                data B F rows 2 static third *
            MainTheorem.Eq30.paperRowSourceAmplitude
              data B F rows 1 static second *
          MainTheorem.Eq30.paperRowSourceAmplitude
              data B F rows 0 static first *
            (if liveZero then 1 else 0))
  by_cases hlive : liveZero
  · simp only [hlive, and_true, ite_true, mul_one]
    exact haverage.symm
  · simp only [hlive, and_false, ite_false, mul_zero]
    unfold Probability.avg
    simp

/-- Exact full-source Fourier expansion of the simultaneous basis-(26)
correlation.  No absolute value, source-fiber majorant, or pair square is
introduced. -/
theorem MainTheorem.Eq30.basis26Correlation_eq_sourceKernelDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.basis26Correlation data hnormal F =
      MainTheorem.Eq30.sourceKernelDiagonal data hnormal B F := by
  classical
  let rows := data.paperRows hnormal
  let factor : Fin 4 → HVertex (Fin data.paperDimension) V → ℝ :=
    fun row assignment => theorem213ZoomLevelTable F idx
      (tupleLinearMapAction
        (MainTheorem.Boundary.commonAmbientCoeffMap rows row) assignment)
  unfold MainTheorem.Eq30.basis26Correlation
  change Probability.avg (fun assignment => ∏ row : Fin 4, factor row assignment) = _
  rw [show (fun assignment => ∏ row : Fin 4, factor row assignment) =
      fun assignment => factor 0 assignment * factor 1 assignment *
        factor 2 assignment * factor 3 assignment by
    funext assignment
    rw [Fin.prod_univ_four]]
  rw [avg_fourierExpansion_product_four B hB]
  unfold MainTheorem.Eq30.sourceKernelDiagonal
  change _ =
    ∑ fourth : Fin idx.1 → V, ∑ first : Fin idx.1 → V,
      ∑ second : Fin idx.1 → V, ∑ third : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) fourth *
            fourierCoeff B (theorem213ZoomLevelTable F idx) third *
          fourierCoeff B (theorem213ZoomLevelTable F idx) second *
            fourierCoeff B (theorem213ZoomLevelTable F idx) first *
          (if
              MainTheorem.Eq30.paperSourceStaticSum
                    data rows fourth third second first = 0 ∧
                MainTheorem.Eq30.paperSourceLiveSum
                    data rows fourth third second first = 0
            then 1 else 0)
  calc
    _ = ∑ fourth : Fin data.paperDimension → V,
        ∑ third : Fin data.paperDimension → V,
          ∑ second : Fin data.paperDimension → V,
            ∑ first : Fin data.paperDimension → V,
              fourierCoeff B (fun assignment => factor 3 assignment) fourth *
                  fourierCoeff B (fun assignment => factor 2 assignment) third *
                fourierCoeff B (fun assignment => factor 1 assignment) second *
                  fourierCoeff B (fun assignment => factor 0 assignment) first *
                (if fourth + third + second + first = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
      by_cases hzero : ∀ coordinate,
          first coordinate + second coordinate + third coordinate +
            fourth coordinate = 0
      · have hzero' : fourth + third + second + first = 0 := by
          funext coordinate
          simp only [Pi.add_apply, Pi.zero_apply]
          calc
            fourth coordinate + third coordinate + second coordinate +
                first coordinate =
              first coordinate + second coordinate + third coordinate +
                fourth coordinate := by abel
            _ = 0 := hzero coordinate
        rw [ite_eq_left hzero, ite_eq_left hzero']
        ring
      · have hzero' : fourth + third + second + first ≠ 0 := by
          intro h
          apply hzero
          intro coordinate
          have hcoordinate := congrFun h coordinate
          simp only [Pi.add_apply, Pi.zero_apply] at hcoordinate
          calc
            first coordinate + second coordinate + third coordinate +
                fourth coordinate =
              fourth coordinate + third coordinate + second coordinate +
                first coordinate := by abel
            _ = 0 := hcoordinate
        rw [ite_eq_right hzero, ite_eq_right hzero']
        ring
    _ = ∑ fourth : Fin idx.1 → V, ∑ first : Fin idx.1 → V,
        ∑ second : Fin idx.1 → V, ∑ third : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) fourth *
              fourierCoeff B (theorem213ZoomLevelTable F idx) third *
            fourierCoeff B (theorem213ZoomLevelTable F idx) second *
              fourierCoeff B (theorem213ZoomLevelTable F idx) first *
            (if dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap rows 3) fourth +
                  dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap rows 2) third +
                dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap rows 1) second +
              dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap rows 0) first = 0
              then 1 else 0) :=
      fourierDiagonal_tupleLinearMapAction B hB
        (MainTheorem.Boundary.commonAmbientCoeffMap rows 3)
        (MainTheorem.Boundary.commonAmbientCoeffMap rows 2)
        (MainTheorem.Boundary.commonAmbientCoeffMap rows 1)
        (MainTheorem.Boundary.commonAmbientCoeffMap rows 0)
        (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)
        (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro third _
      rw [if_congr
        (MainTheorem.Eq30.paperSourceFrequencySum_eq_zero_iff_static_live
          data hnormal fourth third second first) rfl rfl]

end Grassmann.Pseudorandom
