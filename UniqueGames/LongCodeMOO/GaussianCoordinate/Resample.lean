import UniqueGames.LongCodeMOO.Gaussian.Witness
import Gaussian.Hermite.Normalized
import Gaussian.Linear.Resample
import Gaussian.Bivariate.Moments

/-!
# Gaussian resampling of single-coordinate Hermite terms

Gaussian analogues of the cube fiber lemmas used in the Mossel–O'Donnell–Oleszkiewicz (MOO)
invariance argument. A normalized Hermite polynomial of positive degree `m` in coordinate `k`
has mean `0` when coordinate `k` is resampled from the standard Gaussian, so it is orthogonal
to every measurable coefficient `A` invariant under `Function.update z k t`
(`gaussianMean_mul_singleCoordHermite_eq_zero_of_update_invariant`).
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory
open Gaussian

noncomputable section

theorem hermiteNormalizedMulti_mooSingleCoord_update
    {n : ℕ} (k : Fin n) (m : ℕ) (z : Fin n → ℝ) (t : ℝ) :
    hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
      (Function.update z k t)
      =
    Polynomial.aeval t (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ) := by
  unfold hermiteNormalizedMulti hermiteMulti mooSingleCoordMultiIndex
  rw [Finset.prod_eq_single k]
  · rw [Finset.prod_eq_single k]
    · simp [Function.update]
    · intro j _ hj
      simp [hj]
    · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem hermiteNormalizedMulti_mooSingleCoord_update_eq_zeroBase
    {n : ℕ} (k : Fin n) (m : ℕ) (z : Fin n → ℝ) (t : ℝ) :
    hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
      (Function.update z k t)
      =
    hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
      (Function.update (0 : Fin n → ℝ) k t) := by
  rw [hermiteNormalizedMulti_mooSingleCoord_update]
  rw [hermiteNormalizedMulti_mooSingleCoord_update]

theorem integral_update_singleCoordHermite_eq_zero
    {n : ℕ} (k : Fin n) {m : ℕ} (hm : 0 < m) (z : Fin n → ℝ) :
    ∫ t, hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
      (Function.update z k t) ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
  have hEq :
      (fun t =>
        hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
          (Function.update z k t))
        =
      fun t => hermiteNormalized m t := by
    funext t
    rw [hermiteNormalizedMulti_mooSingleCoord_update]
    rfl
  rw [hEq]
  have hzero :
      ∫ t, hermiteNormalized m t ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
    simpa [hermiteNormalized, hm.ne'] using
      (integral_hermiteNormalized_mul_hermiteNormalized m 0)
  exact hzero

/-- If `A` is measurable, invariant under updating coordinate `k`, and `A` times the degree-`m`
normalized Hermite polynomial in coordinate `k` is integrable, then for `0 < m` that product has
Gaussian mean zero. -/
theorem gaussianMean_mul_singleCoordHermite_eq_zero_of_update_invariant
    {n : ℕ} (k : Fin n) {m : ℕ} (hm : 0 < m)
    (A : (Fin n → ℝ) → ℝ)
    (hA_meas : Measurable A)
    (hAupd : ∀ z : Fin n → ℝ, ∀ t : ℝ, A (Function.update z k t) = A z)
    (hprod_int :
      Integrable
        (fun z =>
          A z *
            hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m) z)
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean n
      (fun z =>
        A z *
          hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m) z) = 0 := by
  let H : (Fin n → ℝ) → ℝ :=
    hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m)
  let F : (Fin n → ℝ) → ℝ := fun z => A z * H z
  have hF_meas : Measurable F := by
    exact hA_meas.mul (measurable_hermiteNormalizedMulti (n := n) (mooSingleCoordMultiIndex n k m))
  have hF_sec :
      ∀ z, Integrable (fun t => F (Function.update z k t)) (ProbabilityTheory.gaussianReal 0 1) := by
    intro z
    have hEq :
        (fun t => F (Function.update z k t)) =
      (fun t => A z * hermiteNormalized m t) := by
      funext t
      dsimp [F, H]
      rw [hAupd z t, hermiteNormalizedMulti_mooSingleCoord_update]
      rfl
    rw [hEq]
    simpa [hermiteNormalized, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (const_mul_hermite_integrable_gaussianReal (A z / Real.sqrt (m.factorial : ℝ)) m)
  have hresample := integral_gaussianPi_resample k F hF_meas hprod_int hF_sec
  have hzero :
      (fun z : Fin n → ℝ => ∫ t, F (Function.update z k t) ∂(ProbabilityTheory.gaussianReal 0 1))
        =
      fun _ => 0 := by
    funext z
    rw [show (∫ t, F (Function.update z k t) ∂(ProbabilityTheory.gaussianReal 0 1))
        =
      ∫ t, A z * H (Function.update z k t) ∂(ProbabilityTheory.gaussianReal 0 1) by
          congr with t
          simp [F, hAupd]]
    rw [MeasureTheory.integral_const_mul]
    rw [integral_update_singleCoordHermite_eq_zero (n := n) k hm z]
    ring
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [hresample, hzero]
  simp
