import UniqueGames.LongCodeMOO.GaussianCoordinate.Resample
import Gaussian.Hermite.Normalized

/-!
# Quadratic Gaussian resampling of single-coordinate Hermite terms

The canonical Gaussian witness uses one Gaussian coordinate per nonconstant Fourier atom. For
the quadratic step of the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance argument this file
proves:

* a normalized single-coordinate Hermite square has mean `1` in its own coordinate;
* against a coefficient invariant under updates of that coordinate, the Hermite square drops out
  of the Gaussian mean;
* a product of two single-coordinate Hermites in distinct coordinates `k ≠ l`, the first of
  positive degree, has Gaussian mean `0` against any coefficient invariant under updates of
  coordinate `k`.
-/

namespace UniqueGames
section
open Gaussian

open MeasureTheory

noncomputable section

theorem integral_update_singleCoordHermite_sq_eq_one
    {n : ℕ} (k : Fin n) (m : ℕ) (z : Fin n → ℝ) :
    ∫ t,
        (hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
          (Function.update z k t)) ^ 2
      ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  rw [show (fun t =>
      (hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
        (Function.update z k t)) ^ 2)
      =
    (fun t => hermiteNormalized m t * hermiteNormalized m t) by
      funext t
      rw [hermiteNormalizedMulti_mooSingleCoord_update]
      simp [hermiteNormalized, pow_two, div_eq_mul_inv, mul_left_comm, mul_comm]]
  simpa [pow_two] using
    (integral_hermiteNormalized_mul_hermiteNormalized m m)

/-- Against a measurable coefficient `A` invariant under updates of coordinate `k`, the square
of a normalized single-coordinate Hermite polynomial in coordinate `k` integrates out:
`E[A · H²] = E[A]`. -/
theorem gaussianMean_mul_singleCoordHermite_sq_eq_gaussianMean_of_update_invariant
    {n : ℕ} (k : Fin n) (m : ℕ)
    (A : (Fin n → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hAupd : ∀ z : Fin n → ℝ, ∀ t : ℝ, A (Function.update z k t) = A z)
    (hprod_int :
      Integrable
        (fun z =>
          A z *
            (hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m) z) ^ 2)
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean n
      (fun z =>
        A z *
          (hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m) z) ^ 2)
      =
    Gaussian.gaussianMean n A := by
  let H : (Fin n → ℝ) → ℝ :=
    hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
  let F : (Fin n → ℝ) → ℝ := fun z => A z * (H z) ^ 2
  have hF_meas : Measurable F := by
    exact hA_meas.mul
      ((measurable_hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)).pow_const 2)
  have hF_sec :
      ∀ z, Integrable (fun t => F (Function.update z k t)) (ProbabilityTheory.gaussianReal 0 1) := by
    intro z
    rw [show (fun t => F (Function.update z k t))
        =
      (fun t =>
        A z * (hermiteNormalized m t) ^ 2) by
        funext t
        dsimp [F, H]
        rw [hAupd z t, hermiteNormalizedMulti_mooSingleCoord_update]
        simp [hermiteNormalized]]
    have hEqInt :
        (fun t => A z * (hermiteNormalized m t) ^ 2) =
          (fun t =>
            (A z / ((Real.sqrt (m.factorial : ℝ)) ^ 2)) *
              ((Polynomial.aeval t (Polynomial.hermite m)) *
                (Polynomial.aeval t (Polynomial.hermite m)))) := by
      funext t
      rw [hermiteNormalized]
      ring_nf
    rw [hEqInt]
    exact const_mul_hermite_mul_hermite_integrable_gaussianReal
      (A z / ((Real.sqrt (m.factorial : ℝ)) ^ 2)) m m
  have hresample :=
    integral_gaussianPi_resample k F hF_meas hprod_int hF_sec
  have hsec :
      (fun z : Fin n → ℝ => ∫ t, F (Function.update z k t) ∂ProbabilityTheory.gaussianReal 0 1) = A := by
    funext z
    have hEq :
        (fun t => F (Function.update z k t)) = fun t => A z * (hermiteNormalized m t) ^ 2 := by
      funext t
      dsimp [F, H]
      rw [hAupd z t, hermiteNormalizedMulti_mooSingleCoord_update]
      simp [hermiteNormalized]
    rw [hEq]
    rw [MeasureTheory.integral_const_mul]
    have hsq :
        ∫ t, (hermiteNormalized m t) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
      simpa [pow_two] using integral_hermiteNormalized_mul_hermiteNormalized m m
    rw [hsq]
    ring
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [hresample, hsec]

/-- For distinct coordinates `k ≠ l` and `0 < m`, the product of `A`, the degree-`m` Hermite in
coordinate `k` and the degree-`r` Hermite in coordinate `l` has Gaussian mean zero whenever `A`
is measurable and invariant under updates of coordinate `k`. -/
theorem gaussianMean_mul_two_singleCoordHermites_eq_zero_of_update_invariant
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) {m : ℕ} (hm : 0 < m) (r : ℕ)
    (A : (Fin n → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hAupd : ∀ z : Fin n → ℝ, ∀ t : ℝ, A (Function.update z k t) = A z)
    (hprod_int :
      Integrable
        (fun z =>
          A z *
            hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m) z *
            hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n l r) z)
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean n
      (fun z =>
        A z *
          hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m) z *
          hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n l r) z)
      = 0 := by
  let A' : (Fin n → ℝ) → ℝ := fun z =>
    A z * hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n l r) z
  have hA'_meas : Measurable A' := by
    exact hA_meas.mul
      (measurable_hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n l r))
  have hA'_upd : ∀ z : Fin n → ℝ, ∀ t : ℝ, A' (Function.update z k t) = A' z := by
    intro z t
    dsimp [A']
    rw [hAupd z t]
    have hfix :
        hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n l r)
          (Function.update z k t) =
        hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n l r) z := by
      have h1 :=
        hermiteNormalizedMulti_mooSingleCoord_update_eq_zeroBase
          (n := n) (k := l) (m := r) (z := Function.update z k t) ((Function.update z k t) l)
      have h2 :=
        hermiteNormalizedMulti_mooSingleCoord_update_eq_zeroBase
          (n := n) (k := l) (m := r) (z := z) (z l)
      have hu :
          Function.update (Function.update z k t) l ((Function.update z k t) l) =
            Function.update z k t := by
        funext j
        by_cases hj : j = l
        · subst hj
          simp
        · simp [Function.update_of_ne hj]
      have hz :
          Function.update z l (z l) = z := by
        funext j
        by_cases hj : j = l
        · subst hj
          simp
        · simp [Function.update_of_ne hj]
      have htl : (Function.update z k t) l = z l := by
        exact Function.update_of_ne hkl.symm t z
      rw [hu] at h1
      rw [htl] at h1
      rw [hz] at h2
      exact h1.trans h2.symm
    rw [hfix]
  have hA'_int :
      Integrable
        (fun z => A' z * hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m) z)
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [A', mul_assoc, mul_left_comm, mul_comm] using hprod_int
  simpa [A', mul_assoc, mul_left_comm, mul_comm] using
    gaussianMean_mul_singleCoordHermite_eq_zero_of_update_invariant
      (n := n) (k := k) hm A' hA'_meas hA'_upd hA'_int

end

end
end UniqueGames
