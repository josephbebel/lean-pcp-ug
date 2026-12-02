import UniqueGames.LongCodeMOO.GaussianCoordinate.Square
import UniqueGames.LongCodeMOO.GaussianCoordinate.BlockMean

/-!
# The canonical Gaussian block square and its influence
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators
open MeasureTheory

noncomputable section

lemma sum_sq_longCodeCanonicalGaussianCoordBlockCoeff_eq_influence
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    ∑ v ∈ Finset.univ.filter
      (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
        ((v.1.1.1 : LongCodePoint q R) i) ≠ 0),
      (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2
      =
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  simpa [longCodeLowDegreeWeightedInfluence, longCodeLowDegreeInfluence] using
    (sum_weighted_sq_longCodeCanonicalGaussianCoordBlockCoeff_eq_influence
      (q := q) (R := R) (ρ := 1) d i h)

theorem gaussianMean_mul_sq_longCodeCanonicalGaussianCoordBlock_eq_gaussianMean_mul_influence
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (A : (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hA_int :
      Integrable
        A
        (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)))
    (hAupd :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        ((v.1.1.1 : LongCodePoint q R) i) ≠ 0 →
        ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ, ∀ t : ℝ,
          A (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t) = A z)
    (hdiag_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        ((v.1.1.1 : LongCodePoint q R) i) ≠ 0 →
        Integrable
          (fun z =>
            A z *
              (hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R)
                    (v.1.1.1 : LongCodePoint q R))) z) ^ 2)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1)))
    (hoff_int :
      ∀ v w : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        ((v.1.1.1 : LongCodePoint q R) i) ≠ 0 →
        ((w.1.1.1 : LongCodePoint q R) i) ≠ 0 →
        v ≠ w →
        Integrable
          (fun z =>
            A z *
              hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R)
                    (v.1.1.1 : LongCodePoint q R))) z *
              hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d w)
                  (longCodeDegree (q := q) (R := R)
                    (w.1.1.1 : LongCodePoint q R))) z)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z => A z * (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h z) ^ 2)
      =
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d) A *
      longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  classical
  let N := longCodeCanonicalGaussianDim (q := q) (R := R) d
  let V := longCodeCanonicalGaussianIndex (q := q) (R := R) d
  let e := longCodeCanonicalGaussianEquiv (q := q) (R := R) d
  let deg (v : V) := longCodeDegree (v.1.1.1 : LongCodePoint q R)
  let S : Finset V := Finset.univ.filter fun v => (v.1.1.1 : LongCodePoint q R) i ≠ 0
  let c (v : V) := longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
  let H (v : V) := hermiteNormalizedMulti (n := N) (mooSingleCoordMultiIndex N (e v) (deg v))
  let μ := Measure.pi (fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)
  let term (v w : V) (z : Fin N → ℝ) := (c v * c w) * (A z * H v z * H w z)
  have hsupport {v : V} (hv : v ∈ S) : (v.1.1.1 : LongCodePoint q R) i ≠ 0 :=
    (Finset.mem_filter.mp hv).2
  have hterm {v w : V} (hv : v ∈ S) (hw : w ∈ S) : Integrable (term v w) μ := by
    apply Integrable.const_mul
    by_cases h : v = w
    · subst w
      simpa only [pow_two, mul_assoc] using hdiag_int v (hsupport hv)
    · exact hoff_int v w (hsupport hv) (hsupport hw) h
  have hdiag {v : V} (hv : v ∈ S) : (∫ z, term v v z ∂μ) =
      (c v) ^ 2 * Gaussian.gaussianMean N A := by
    change (∫ z, (c v * c v) * (A z * H v z * H v z) ∂μ) = _
    rw [integral_const_mul, ← pow_two]
    congr 1
    have h := gaussianMean_mul_singleCoordHermite_sq_eq_gaussianMean_of_update_invariant
      (e v) (deg v) A hA_meas (hAupd v (hsupport hv)) (hdiag_int v (hsupport hv))
    simpa only [Gaussian.gaussianMean, pow_two, mul_assoc] using h
  have hoff {v w : V} (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w) :
      (∫ z, term v w z ∂μ) = 0 := by
    change (∫ z, (c v * c w) * (A z * H v z * H w z) ∂μ) = 0
    rw [integral_const_mul]
    have hdeg : 0 < deg v := longCodeDegree_pos_of_ne_zero fun hzero =>
      hsupport hv (congrFun hzero i)
    have h : Gaussian.gaussianMean N (fun z => A z * H v z * H w z) = 0 :=
      gaussianMean_mul_two_singleCoordHermites_eq_zero_of_update_invariant
        (fun he => hne (e.injective he)) hdeg (deg w) A hA_meas
        (hAupd v (hsupport hv)) (hoff_int v w (hsupport hv) (hsupport hw) hne)
    change (∫ z, A z * H v z * H w z ∂μ) = 0 at h
    rw [h, mul_zero]
  simp_rw [longCodeCanonicalGaussianCoordBlock_eq_sum (q := q) (R := R) d i h]
  change (∫ z, A z * (∑ v ∈ S, c v * H v z) ^ 2 ∂μ) = _
  have hsum (z : Fin N → ℝ) :
      A z * (∑ v ∈ S, c v * H v z) ^ 2 = ∑ v ∈ S, ∑ w ∈ S, term v w z := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp [term]
    ring
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun v hv => integrable_finsetSum _ fun w hw => hterm hv hw)]
  calc
    ∑ v ∈ S, ∫ z, ∑ w ∈ S, term v w z ∂μ
        = ∑ v ∈ S, (c v) ^ 2 * Gaussian.gaussianMean N A := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [integral_finsetSum _ (fun w hw => hterm hv hw)]
      rw [Finset.sum_eq_single_of_mem v hv (fun w hw hne => hoff hv hw hne.symm), hdiag hv]
    _ = Gaussian.gaussianMean N A * longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
      rw [← Finset.sum_mul, mul_comm (Gaussian.gaussianMean N A)]
      rw [show ∑ v ∈ S, (c v) ^ 2 = longCodeLowDegreeInfluence (q := q) (R := R) d h i from
        sum_sq_longCodeCanonicalGaussianCoordBlockCoeff_eq_influence d i h]
end

end UniqueGames.ConstantRegime
