import UniqueGames.LongCodeMOO.GaussianLastBlock.Fiber
import UniqueGames.LongCodeMOO.GaussianCoordinate.BlockMean

/-!
# Orthogonality of the Gaussian last-support block

The Gaussian last-support block at `i` has Gaussian mean zero against every measurable
coefficient that is invariant under updates of the Gaussian coordinates of its frequencies.
This is the last-support analogue of `UniqueGames.LongCodeMOO.GaussianCoordinate.BlockMean`.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators
open MeasureTheory

noncomputable section

theorem longCodeCanonicalGaussianLastCoordBlock_eq_sum
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
      =
    Finset.sum
      (Finset.univ.filter
        (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
          longCodeLastCoordBlockPred (q := q) d i v.1.1))
      (fun v =>
      longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
        hermiteNormalizedMulti
          (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (mooSingleCoordMultiIndex
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
            (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z) := by
  classical
  unfold longCodeCanonicalGaussianLastCoordBlock longCodeCanonicalGaussianMultiIndex
  simp [Finset.sum_filter, Fintype.sum_option]

/-- If `A` is measurable and unchanged by updating the Gaussian coordinate of any frequency in
the last-support block at `i`, and each product of `A` with the corresponding Hermite term is
integrable, then `A` times the Gaussian last-support block at `i` has Gaussian mean zero. -/
theorem gaussianMean_mul_longCodeCanonicalGaussianLastCoordBlock_eq_zero_of_update_invariant
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (A : (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hAupd :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        longCodeLastCoordBlockPred (q := q) d i v.1.1 →
        ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ, ∀ t : ℝ,
          A (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t) = A z)
    (hprod_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        longCodeLastCoordBlockPred (q := q) d i v.1.1 →
        Integrable
          (fun z =>
            A z *
                hermiteNormalizedMulti
                  (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (mooSingleCoordMultiIndex
                    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                    (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                    (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z => A z * longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z) = 0 := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  simp_rw [longCodeCanonicalGaussianLastCoordBlock_eq_sum (q := q) (R := R) d i h]
  simp_rw [Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum]
  refine Finset.sum_eq_zero ?_
  intro v hv
  have hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1 := by
    exact (Finset.mem_filter.mp hv).2
  have hvdeg : 0 < longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R) := by
    have hvne : (v.1.1.1 : LongCodePoint q R) ≠ 0 := by
      intro hzero
      exact hvi.1 (by simp [hzero])
    exact longCodeDegree_pos_of_ne_zero (q := q) hvne
  have hzero :=
    gaussianMean_mul_singleCoordHermite_eq_zero_of_update_invariant
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (k := longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
      hvdeg
      A
      hA_meas
      (hAupd v hvi)
      (hprod_int v hvi)
  have hconst :
      ∫ z,
        A z *
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
            hermiteNormalizedMulti
              (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (mooSingleCoordMultiIndex
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z)
        ∂(Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1))
      =
      longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
        ∫ z,
          A z *
            hermiteNormalizedMulti
              (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (mooSingleCoordMultiIndex
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z
          ∂(Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1)) := by
    have hmul :
        (fun z =>
          A z *
            (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
              hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z))
        =
        (fun z =>
          longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
            (A z *
              hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z)) := by
      funext z
      ring
    rw [hmul]
    rw [MeasureTheory.integral_const_mul]
  have hzero' :
      ∫ z,
        A z *
          hermiteNormalizedMulti
            (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (mooSingleCoordMultiIndex
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
              (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z
        ∂(Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)) = 0 := by
    exact hzero
  rw [hconst, hzero']
  ring
  · intro v hv
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hprod_int v ((Finset.mem_filter.mp hv).2)).const_mul
        (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v))

end

end
end UniqueGames
