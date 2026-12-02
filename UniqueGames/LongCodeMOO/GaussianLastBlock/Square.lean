import UniqueGames.LongCodeMOO.GaussianCoordinate.Square
import UniqueGames.LongCodeMOO.GaussianLastBlock.CoeffMass
import UniqueGames.LongCodeMOO.GaussianLastBlock.Mean

/-!
# Quadratic factorization of the Gaussian last-support block

Against a coefficient `A` invariant under updates of the block's Gaussian coordinates, the square
of the Gaussian last-support block at `i` factors: `E[A · B_i²] = E[A] · ∑ |ĥ(α)|²`, the sum over
the frequencies `α` of the block. Diagonal terms use the Hermite square lemma and cross terms the
orthogonality of Hermites in distinct coordinates, both from
`UniqueGames.LongCodeMOO.GaussianCoordinate.Square`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory

noncomputable section

/-- If `A` is measurable and invariant under updates of the Gaussian coordinates of the
last-support block at `i`, and the relevant products are integrable, then
`E[A · B_i²] = E[A] · ∑_α |ĥ(α)|²`, where `B_i` is the Gaussian last-support block and `α`
ranges over the frequencies with `longCodeLastCoordBlockPred d i α`. -/
theorem gaussianMean_mul_sq_longCodeCanonicalGaussianLastCoordBlock_eq_gaussianMean_mul_lastCoordMass
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (A : (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hAupd :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        longCodeLastCoordBlockPred (q := q) d i v.1.1 →
        ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ, ∀ t : ℝ,
          A (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t) = A z)
    (hdiag_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        longCodeLastCoordBlockPred (q := q) d i v.1.1 →
        Integrable
          (fun z =>
            A z *
              (Gaussian.hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z) ^ 2)
          (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)))
    (hoff_int :
      ∀ v w : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        longCodeLastCoordBlockPred (q := q) d i v.1.1 →
        longCodeLastCoordBlockPred (q := q) d i w.1.1 →
        v ≠ w →
        Integrable
          (fun z =>
            A z *
              (Gaussian.hermiteNormalizedMulti
                  (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (mooSingleCoordMultiIndex
                    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                    (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                    (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z *
                Gaussian.hermiteNormalizedMulti
                  (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (mooSingleCoordMultiIndex
                    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                    (longCodeCanonicalGaussianEquiv (q := q) (R := R) d w)
                    (longCodeDegree (q := q) (R := R) (w.1.1.1 : LongCodePoint q R))) z))
          (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z => A z * (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z) ^ 2)
      =
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d) A *
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  classical
  let s : Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
    Finset.univ.filter
      (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
        longCodeLastCoordBlockPred (q := q) d i v.1.1)
  let coeff :
      longCodeCanonicalGaussianIndex (q := q) (R := R) d → ℝ :=
    fun v => longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
  let basis :
      longCodeCanonicalGaussianIndex (q := q) (R := R) d →
        (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ :=
    fun v z =>
      Gaussian.hermiteNormalizedMulti
        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (mooSingleCoordMultiIndex
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
          (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z
  simp_rw [longCodeCanonicalGaussianLastCoordBlock_eq_sum (q := q) (R := R) d i h]
  unfold Gaussian.gaussianMean _root_.gaussianMean
  have h_expand :
      (fun z => A z * (Finset.sum s (fun v => coeff v * basis v z)) ^ 2)
        =
      (fun z => Finset.sum s (fun v => Finset.sum s (fun w =>
        A z * ((coeff v * basis v z) * (coeff w * basis w z))))) := by
    funext z
    calc
      A z * (Finset.sum s (fun v => coeff v * basis v z)) ^ 2
          = A z * ((Finset.sum s (fun v => coeff v * basis v z)) *
              (Finset.sum s (fun v => coeff v * basis v z))) := by rw [pow_two]
      _ = A z * Finset.sum s (fun w =>
            (Finset.sum s (fun v => coeff v * basis v z)) * (coeff w * basis w z)) := by
            rw [Finset.mul_sum]
      _ = Finset.sum s (fun w =>
            A z * ((Finset.sum s (fun v => coeff v * basis v z)) * (coeff w * basis w z))) := by
            rw [Finset.mul_sum]
      _ = Finset.sum s (fun w =>
            Finset.sum s (fun v => A z * ((coeff v * basis v z) * (coeff w * basis w z)))) := by
            refine Finset.sum_congr rfl ?_
            intro w hw
            calc
              A z * ((Finset.sum s (fun v => coeff v * basis v z)) * (coeff w * basis w z))
                  = A z * Finset.sum s (fun v =>
                      (coeff v * basis v z) * (coeff w * basis w z)) := by
                        rw [Finset.sum_mul]
              _ = Finset.sum s (fun v =>
                    A z * ((coeff v * basis v z) * (coeff w * basis w z))) := by
                      rw [Finset.mul_sum]
      _ = Finset.sum s (fun v =>
            Finset.sum s (fun w => A z * ((coeff v * basis v z) * (coeff w * basis w z)))) := by
            rw [Finset.sum_comm]
  rw [h_expand]
  rw [MeasureTheory.integral_finsetSum]
  · calc
      Finset.sum s (fun v =>
        ∫ z, Finset.sum s (fun w => A z * ((coeff v * basis v z) * (coeff w * basis w z)))
          ∂Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d))
        =
      Finset.sum s (fun v =>
        (coeff v) ^ 2 *
          ∫ z, A z ∂Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)) := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          rw [MeasureTheory.integral_finsetSum]
          rw [Finset.sum_eq_single_of_mem v hv]
          · have hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1 := (Finset.mem_filter.mp hv).2
            have hdiag :=
              gaussianMean_mul_singleCoordHermite_sq_eq_gaussianMean_of_update_invariant
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (k := longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                (m := longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))
                A hA_meas (hAupd v hvi) (hdiag_int v hvi)
            have hdiag' :
                ∫ z,
                    A z * (basis v z) ^ 2
                  ∂Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  =
                ∫ z, A z ∂Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d) := by
              simpa [Gaussian.gaussianMean, gaussianMean, basis] using hdiag
            rw [show (fun z =>
                A z * ((coeff v * basis v z) * (coeff v * basis v z)))
                =
              (fun z => (coeff v) ^ 2 * (A z * (basis v z) ^ 2)) by
                funext z
                dsimp [coeff, basis]
                ring]
            rw [MeasureTheory.integral_const_mul, hdiag']
          · intro w hw hwv
            have hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1 := (Finset.mem_filter.mp hv).2
            have hwi : longCodeLastCoordBlockPred (q := q) d i w.1.1 := (Finset.mem_filter.mp hw).2
            have hvdeg : 0 < longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R) := by
              have hvne : (v.1.1.1 : LongCodePoint q R) ≠ 0 := by
                intro hzero
                exact hvi.1 (by simp [hzero])
              exact longCodeDegree_pos_of_ne_zero (q := q) hvne
            have hcoord :
                longCodeCanonicalGaussianEquiv (q := q) (R := R) d v
                  ≠ longCodeCanonicalGaussianEquiv (q := q) (R := R) d w := by
              exact fun hEq =>
                hwv ((longCodeCanonicalGaussianEquiv (q := q) (R := R) d).injective hEq).symm
            have hoff :=
              gaussianMean_mul_two_singleCoordHermites_eq_zero_of_update_invariant
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (k := longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                (l := longCodeCanonicalGaussianEquiv (q := q) (R := R) d w)
                hcoord hvdeg
                (r := longCodeDegree (q := q) (R := R) (w.1.1.1 : LongCodePoint q R))
                A hA_meas (hAupd v hvi)
                (by
                  simpa [basis, mul_assoc, mul_left_comm, mul_comm] using
                    hoff_int v w hvi hwi (by simpa using hwv.symm))
            have hoff' :
                ∫ z,
                    A z * (basis v z * basis w z)
                  ∂Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  = 0 := by
              simpa [Gaussian.gaussianMean, gaussianMean, basis, mul_assoc, mul_left_comm, mul_comm]
                using hoff
            rw [show (fun z =>
                A z * ((coeff v * basis v z) * (coeff w * basis w z)))
                =
              (fun z =>
                (coeff v * coeff w) * (A z * (basis v z * basis w z))) by
                  funext z
                  dsimp [coeff, basis]
                  ring]
            rw [MeasureTheory.integral_const_mul, hoff']
            simp
          · intro w hw
            by_cases hwv : w = v
            · subst w
              have hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1 :=
                (Finset.mem_filter.mp hv).2
              have hint :
                  Integrable
                    (fun z =>
                      (coeff v) ^ 2 * (A z * (basis v z) ^ 2))
                    (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)) :=
                (hdiag_int v hvi).const_mul ((coeff v) ^ 2)
              simpa [coeff, basis, pow_two, mul_assoc, mul_left_comm, mul_comm] using hint
            · have hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1 :=
                (Finset.mem_filter.mp hv).2
              have hwi : longCodeLastCoordBlockPred (q := q) d i w.1.1 :=
                (Finset.mem_filter.mp hw).2
              have hint :
                  Integrable
                    (fun z =>
                      (coeff v * coeff w) * (A z * (basis v z * basis w z)))
                    (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)) :=
                (hoff_int v w hvi hwi (by simpa [eq_comm] using hwv)).const_mul (coeff v * coeff w)
              simpa [coeff, basis, mul_assoc, mul_left_comm, mul_comm] using hint
      _ = Finset.sum s (fun v =>
            (∫ z, A z ∂Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)) *
              (coeff v) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            ring
      _ = (∫ z, A z ∂Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)) *
            Finset.sum s (fun v => (coeff v) ^ 2) := by
            rw [Finset.mul_sum]
      _ = Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d) A *
            Finset.sum
              (Finset.univ.filter
                (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
              (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
            rw [sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq (q := q) (R := R) d i h]
  · intro v hv
    refine MeasureTheory.integrable_finsetSum _ ?_
    intro w hw
    by_cases hwv : w = v
    · subst w
      have hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1 := (Finset.mem_filter.mp hv).2
      have hint :
          Integrable
            (fun z =>
              (coeff v) ^ 2 * (A z * (basis v z) ^ 2))
            (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)) :=
        (hdiag_int v hvi).const_mul ((coeff v) ^ 2)
      simpa [coeff, basis, pow_two, mul_assoc, mul_left_comm, mul_comm] using hint
    · have hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1 := (Finset.mem_filter.mp hv).2
      have hwi : longCodeLastCoordBlockPred (q := q) d i w.1.1 := (Finset.mem_filter.mp hw).2
      simpa [coeff, basis, mul_assoc, mul_left_comm, mul_comm] using
        ((hoff_int v w hvi hwi (by simpa [eq_comm] using hwv)).const_mul (coeff v * coeff w))

end

end
end UniqueGames
