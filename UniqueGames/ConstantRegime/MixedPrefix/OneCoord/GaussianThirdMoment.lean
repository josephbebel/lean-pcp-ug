import UniqueGames.ConstantRegime.MixedPrefix.OneCoord.ThirdMoment
import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Simplifications
import Gaussian.Linear.Moment
import Gaussian.Hermite.Multi.Index

/-!
# UniqueGames.ConstantRegime.MixedPrefix.OneCoord.GaussianThirdMoment

Gaussian cubic bounds in the one-coordinate support regime.

Under one-coordinate low-degree Fourier support, each active last-support Gaussian block is a
degree-`1` linear Gaussian functional. This lets us bound its cubic moment by the exact
coefficient `L²` mass, hence by the corresponding low-degree influence.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

lemma hermiteNormalizedMulti_mooSingleCoord_one
    {n : ℕ} (k : Fin n) (z : Fin n → ℝ) :
    hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k 1) z = z k := by
  have hEq : mooSingleCoordMultiIndex n k 1 = unitMultiIndex k := by
    funext j
    by_cases hj : j = k
    · subst hj
      simp [mooSingleCoordMultiIndex, unitMultiIndex]
    · simp [mooSingleCoordMultiIndex, unitMultiIndex, hj, Ne.symm hj]
  have hden :
      ∏ i : Fin n, Real.sqrt (((unitMultiIndex k) i).factorial : ℝ) = 1 := by
    have hsqrt :
        ∀ i : Fin n, Real.sqrt (((unitMultiIndex k) i).factorial : ℝ) = 1 := by
      intro i
      by_cases hik : i = k
      · subst hik
        simp [unitMultiIndex]
      · simp [unitMultiIndex, Ne.symm hik]
    simp [hsqrt]
  rw [hermiteNormalizedMulti, hEq, hermiteMulti_unitMultiIndex, hden]
  simp

lemma longCodeCanonicalGaussianCoeffWithConst_some_ne_zero_imp
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R)
    (v : longCodeCanonicalGaussianIndex (q := q) (R := R) d)
    (hcoeff :
      longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) ≠ 0) :
    longCodeFourierCoeffReal (q := q) (R := R) h v.1.1 ≠ 0 := by
  classical
  have hcases : (v.2 : ℕ) = 0 ∨ (v.2 : ℕ) = 1 := by
    omega
  rcases hcases with hv | hv
  · have hv' : v.2 = 0 := Fin.ext hv
    simp [longCodeCanonicalGaussianCoeffWithConst, longCodeCanonicalGaussianCoeff, hv'] at hcoeff ⊢
    intro hzero
    apply hcoeff
    simp [hzero]
  · have hv' : v.2 = 1 := Fin.ext hv
    simp [longCodeCanonicalGaussianCoeffWithConst, longCodeCanonicalGaussianCoeff, hv'] at hcoeff ⊢
    intro hzero
    apply hcoeff
    simp [hzero]

def longCodeCanonicalGaussianLastCoordLinearCoeff
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ :=
  fun j =>
    let v := (longCodeCanonicalGaussianEquiv (q := q) (R := R) d).symm j
    if longCodeLastCoordBlockPred (q := q) d i v.1.1 then
      longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
    else
      0

lemma sum_sq_longCodeCanonicalGaussianLastCoordLinearCoeff_eq_lastCoordMass
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    ∑ j : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d),
      (longCodeCanonicalGaussianLastCoordLinearCoeff (q := q) (R := R) d i h j) ^ 2
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  let e := longCodeCanonicalGaussianEquiv (q := q) (R := R) d
  calc
    ∑ j : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d),
      (longCodeCanonicalGaussianLastCoordLinearCoeff (q := q) (R := R) d i h j) ^ 2
        =
      ∑ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        (if longCodeLastCoordBlockPred (q := q) d i v.1.1 then
          longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
        else
          0) ^ 2 := by
            exact Fintype.sum_equiv e.symm
              (fun j =>
                (longCodeCanonicalGaussianLastCoordLinearCoeff (q := q) (R := R) d i h j) ^ 2)
              (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
                (if longCodeLastCoordBlockPred (q := q) d i v.1.1 then
                  longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
                else
                  0) ^ 2)
              (by
                intro j
                simp [longCodeCanonicalGaussianLastCoordLinearCoeff, e])
    _ =
      ∑ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        if longCodeLastCoordBlockPred (q := q) d i v.1.1 then
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2
        else
          0 := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            by_cases hpred : longCodeLastCoordBlockPred (q := q) d i v.1.1 <;>
              simp [hpred]
    _ =
      Finset.sum
        (Finset.univ.filter
          (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
            longCodeLastCoordBlockPred (q := q) d i v.1.1))
        (fun v =>
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2) := by
            rw [Finset.sum_filter]
    _ =
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
            exact sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq
              (q := q) (R := R) d i h

/-- With one-coordinate Fourier support, only the linear Hermite term survives
at each active frequency index. -/
theorem longCodeCanonicalGaussianLastCoordBlock_eq_linearFunctional_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R, β i ≠ 0 → i ≠ j → β j = 0) :
    longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h =
      Gaussian.linearFunctional
        (longCodeCanonicalGaussianLastCoordLinearCoeff (q := q) (R := R) d i h) := by
  classical
  let e := longCodeCanonicalGaussianEquiv (q := q) (R := R) d
  let c := longCodeCanonicalGaussianLastCoordLinearCoeff (q := q) (R := R) d i h
  funext z
  change longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z = ∑ j, c j * z j
  rw [longCodeCanonicalGaussianLastCoordBlock_eq_sum]
  calc
    _ = ∑ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d, c (e v) * z (e v) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hc : c (e v) =
          if longCodeLastCoordBlockPred (q := q) d i v.1.1 then
            longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
          else 0 := by
        unfold c longCodeCanonicalGaussianLastCoordLinearCoeff
        rw [Equiv.symm_apply_apply]
      rw [hc]
      by_cases hv : longCodeLastCoordBlockPred (q := q) d i v.1.1
      · rw [ite_eq_left hv, ite_eq_left hv]
        by_cases hzero :
            longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) = 0
        · rw [hzero, zero_mul, zero_mul]
        · have hfourier := longCodeCanonicalGaussianCoeffWithConst_some_ne_zero_imp
            (q := q) (R := R) d h v hzero
          have hdeg : longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R) = 1 :=
            longCodeDegree_eq_one_of_lowDegreeOneCoordSupport
              (q := q) (R := R) d i h hsupp hfourier hv.1 hv.2.1
          rw [hdeg, hermiteNormalizedMulti_mooSingleCoord_one]
      · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]
    _ = ∑ j, c j * z j := e.sum_comp (fun j => c j * z j)

/-- The Gaussian block's absolute third moment is bounded by its low-degree influence. -/
theorem gaussianMean_abs_longCodeCanonicalGaussianLastCoordBlock_pow_three_le_two_mul_influence_rpow_threeHalves
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R, β i ≠ 0 → i ≠ j → β j = 0) :
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z => |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z| ^ (3 : ℕ))
      ≤ 2 * (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
  let a := longCodeCanonicalGaussianLastCoordLinearCoeff (q := q) (R := R) d i h
  have hblock : longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h =
      Gaussian.linearFunctional a :=
    longCodeCanonicalGaussianLastCoordBlock_eq_linearFunctional_of_lowDegreeOneCoordSupport
      (q := q) (R := R) d i h hsupp
  have hsq : (∑ j, (a j) ^ (2 : ℕ)) = longCodeLowDegreeInfluence (q := q) (R := R) d h i :=
    (sum_sq_longCodeCanonicalGaussianLastCoordLinearCoeff_eq_lastCoordMass
      (q := q) (R := R) d i h).trans
      (longCodeLowDegreeInfluence_eq_lastCoordMass_of_lowDegreeOneCoordSupport
        (q := q) (R := R) d i h hsupp).symm
  rw [hblock, ← hsq]
  exact Gaussian.gaussianMean_abs_linearFunctional_pow_three_le_two_mul a

end

end UniqueGames.ConstantRegime
