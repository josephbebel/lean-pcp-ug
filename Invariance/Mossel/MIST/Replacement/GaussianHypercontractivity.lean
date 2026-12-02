import Invariance.Mossel.MIST.Replacement.Coordinate
import Invariance.Mossel.Multilinear.DegreeSupport
import UniqueGames.LongCodeMOO.Gaussian.FiniteHermiteConcrete
import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.NoiseReduction
import Gaussian.Hermite.Multi.Index

/-!
# Gaussian coefficient hypercontractivity for MIST

This file supplies the target-side Gaussian `L^3/L^2` estimate needed in the proof of
Theorem 6.3 (Majority is Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of
functions*. The Gaussian coefficient monomials used by `Invariance.Mossel.MIST.Target.Coefficient`
are exactly normalized Hermite monomials for square-free multi-indices, so the finite-Hermite
Ornstein-Uhlenbeck hypercontractivity theorem applies directly to low-degree Gaussian coefficient
targets.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory
open UniqueGames

noncomputable section

namespace GaussianCoordinateReplacement
open Gaussian

/-- Normalized Hermite monomial for a square-free support set is the ordinary Gaussian monomial. -/
theorem hermiteNormalizedMulti_setIndex_eq_prod
    {N : ℕ} (S : Finset (Fin N)) (z : Fin N → ℝ) :
    hermiteNormalizedMulti (n := N) (setIndex (n := N) S) z =
      ∏ i ∈ S, z i := by
  have hden :
      (∏ i : Fin N, Real.sqrt (((setIndex (n := N) S) i).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one ?_
    intro i _hi
    by_cases hiS : i ∈ S <;> simp [setIndex, hiS]
  rw [hermiteNormalizedMulti, hermiteMulti_setIndex, hden]
  simp

/-- The Hermite multi-index attached to a Gaussian coefficient monomial. -/
def gaussianHermiteIndexOfMultiIndex {n m : ℕ} (σ : MultiIndex n m) :
    Fin (gaussianCoeffTargetDim n m) → ℕ :=
  setIndex (n := gaussianCoeffTargetDim n m) (gaussianMultiIndexSupport σ)

theorem gaussianHermiteIndexOfMultiIndex_inj
    {n m : ℕ} :
    Function.Injective
      (gaussianHermiteIndexOfMultiIndex (n := n) (m := m)) := by
  intro σ τ h
  have hsupport :
      gaussianMultiIndexSupport σ = gaussianMultiIndexSupport τ := by
    exact (Gaussian.Multilinear.setIndex_inj
      (n := gaussianCoeffTargetDim n m)).mp h
  exact (gaussianMultiIndexSupport_eq_iff σ τ).mp hsupport

theorem multiDegree_gaussianHermiteIndexOfMultiIndex
    {n m : ℕ} (σ : MultiIndex n m) :
    multiDegree (n := gaussianCoeffTargetDim n m)
        (gaussianHermiteIndexOfMultiIndex σ)
      =
    (gaussianMultiIndexSupport σ).card := by
  classical
  unfold gaussianHermiteIndexOfMultiIndex multiDegree
  simp_rw [setIndex]
  rw [Finset.sum_boole]
  simp

theorem multiDegree_gaussianHermiteIndexOfMultiIndex_eq_degree
    {n m : ℕ} (Q : MultilinearCoefficientModel n m) (σ : MultiIndex n m) :
    multiDegree (n := gaussianCoeffTargetDim n m)
        (gaussianHermiteIndexOfMultiIndex σ)
      =
    Q.degree σ := by
  rw [multiDegree_gaussianHermiteIndexOfMultiIndex]
  unfold MultilinearCoefficientModel.degree MultilinearCoefficientModel.support
    gaussianMultiIndexSupport
  rw [Finset.card_map]

theorem hermiteNormalizedMulti_gaussianHermiteIndexOfMultiIndex
    {n m : ℕ} (σ : MultiIndex n m)
    (z : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    hermiteNormalizedMulti
        (n := gaussianCoeffTargetDim n m)
        (gaussianHermiteIndexOfMultiIndex σ) z
      =
    gaussianMonomialEval σ z := by
  rw [gaussianHermiteIndexOfMultiIndex,
    hermiteNormalizedMulti_setIndex_eq_prod]
  exact (gaussianMonomialEval_eq_supportProd σ z).symm

end GaussianCoordinateReplacement

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- Gaussian coefficient targets are finite normalized-Hermite sums. -/
theorem gaussianTargetEval_eq_mooFiniteHermiteSum
    (z : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianTargetEval z =
      mooFiniteHermiteSum
        (n := gaussianCoeffTargetDim n m)
        (Finset.univ : Finset (MultiIndex n m))
        GaussianCoordinateReplacement.gaussianHermiteIndexOfMultiIndex
        Q.coeff z := by
  classical
  unfold gaussianTargetEval mooFiniteHermiteSum
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  rw [GaussianCoordinateReplacement.hermiteNormalizedMulti_gaussianHermiteIndexOfMultiIndex]

/--
Concrete Gaussian `L^3/L^2` estimate for a coefficient target with degree
support at most `d`.

This is the target-side analogue of the finite-source hypercontractive
coordinate estimate used in the proof of Theorem 4.1 of Mossel's paper.
-/
theorem gaussianMean_abs_gaussianTargetEval_pow_three_le_of_supportedDegreeLE
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |Q.gaussianTargetEval z| ^ (3 : ℕ))
      ≤
    (2 * Real.sqrt 2) ^ d *
      (gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianTargetEval z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  classical
  let N := gaussianCoeffTargetDim n m
  let s : Finset (MultiIndex n m) :=
    (Finset.univ : Finset (MultiIndex n m)).filter fun σ => Q.coeff σ ≠ 0
  let α : MultiIndex n m → Fin N → ℕ :=
    GaussianCoordinateReplacement.gaussianHermiteIndexOfMultiIndex
  let c : MultiIndex n m → ℝ := Q.coeff
  have hdeg : ∀ σ ∈ s, Gaussian.multiDegree (n := N) (α σ) ≤ d := by
    intro σ hσ
    have hcoeff : Q.coeff σ ≠ 0 := by
      simpa [s] using hσ
    have hnot_lt : ¬ d < Q.degree σ := by
      intro hlt
      exact hcoeff (hsupp σ hlt)
    have hle : Q.degree σ ≤ d := Nat.le_of_not_gt hnot_lt
    rw [GaussianCoordinateReplacement.multiDegree_gaussianHermiteIndexOfMultiIndex_eq_degree
      Q σ]
    exact hle
  have hinj : Set.InjOn α (↑s : Set (MultiIndex n m)) := by
    intro σ _hσ τ _hτ hστ
    exact GaussianCoordinateReplacement.gaussianHermiteIndexOfMultiIndex_inj hστ
  have hNoise :
      ∀ c' : MultiIndex n m → ℝ,
        gaussianMean N
            (fun z : Fin N → ℝ =>
              |mooFiniteHermiteSum (n := N) s α
                (fun σ =>
                  ((1 / Real.sqrt 2 : ℝ) ^ Gaussian.multiDegree (n := N) (α σ)) *
                    c' σ) z| ^ (3 : ℕ))
          ≤
        (gaussianMean N
          (fun z : Fin N → ℝ =>
            (mooFiniteHermiteSum (n := N) s α c' z) ^ (2 : ℕ))) ^
          (3 / 2 : ℝ) := by
    intro c'
    have hρ :
        0 ≤ (1 / Real.sqrt 2 : ℝ) ∧ (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
      constructor
      · positivity
      · have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 :=
          (Real.one_le_sqrt).2 (by norm_num)
        field_simp [hsqrt2_pos.ne']
        exact hsqrt2_ge_one
    have hmain :=
      mooGaussianOUHypercontractiveSqrtTwo_mooFiniteHermiteSum
        (n := N) (s := s) (α := α) (c := c')
    have hleft :
        gaussianMean N
            (fun z : Fin N → ℝ =>
              |Gaussian.gaussianNoiseOp N (1 / Real.sqrt 2)
                (mooFiniteHermiteSum (n := N) s α c') z| ^ (3 : ℕ))
          =
        gaussianMean N
            (fun z : Fin N → ℝ =>
              |mooFiniteHermiteSum (n := N) s α
                (fun σ =>
                  ((1 / Real.sqrt 2 : ℝ) ^ Gaussian.multiDegree (n := N) (α σ)) *
                    c' σ) z| ^ (3 : ℕ)) := by
      congr 1
      funext z
      rw [← noiseOp_eq_gaussianNoiseOp
        (n := N) (ρ := (1 / Real.sqrt 2 : ℝ))
        (f := mooFiniteHermiteSum (n := N) s α c')]
      rw [noiseOp_mooFiniteHermiteSum
        (n := N) (ι := MultiIndex n m)
        (ρ := (1 / Real.sqrt 2 : ℝ)) hρ s α c' z]
    have hmainRoot :
        (gaussianMean N
            (fun z : Fin N → ℝ =>
              |Gaussian.gaussianNoiseOp N (1 / Real.sqrt 2)
                (mooFiniteHermiteSum (n := N) s α c') z| ^ (3 : ℕ)))
          ≤
        (gaussianMean N
          (fun z : Fin N → ℝ =>
            (mooFiniteHermiteSum (n := N) s α c' z) ^ (2 : ℕ))) ^
          (3 / 2 : ℝ) := by
      simpa [Gaussian.gaussianMean] using hmain
    rw [hleft] at hmainRoot
    exact hmainRoot
  have hmain :=
    gaussianMean_abs_mooFiniteHermiteSum_pow_three_le_paperBound_of_noiseSqrtTwo
      (n := N) (ι := MultiIndex n m) d s α c hdeg hinj hNoise
  have htarget :
      (fun z : Fin N → ℝ => Q.gaussianTargetEval z)
        =
      fun z : Fin N → ℝ => mooFiniteHermiteSum (n := N) s α c z := by
    funext z
    rw [Q.gaussianTargetEval_eq_mooFiniteHermiteSum z]
    unfold mooFiniteHermiteSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    by_cases hcoeff : Q.coeff σ ≠ 0
    · simp [hcoeff, c, α]
    · simp [not_not.mp hcoeff]
  simpa [N, s, α, c, htarget] using hmain

/-- Low-degree Gaussian coefficient targets satisfy the concrete Gaussian `L^3/L^2` estimate. -/
theorem gaussianMean_abs_gaussianTargetEval_lowDegreePart_pow_three_le
    (d : ℕ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |(Q.lowDegreePart d).gaussianTargetEval z| ^ (3 : ℕ))
      ≤
    (2 * Real.sqrt 2) ^ d *
      (gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          ((Q.lowDegreePart d).gaussianTargetEval z) ^ (2 : ℕ))) ^
        (3 / 2 : ℝ) := by
  exact (Q.lowDegreePart d).gaussianMean_abs_gaussianTargetEval_pow_three_le_of_supportedDegreeLE
    (Q.lowDegreePart_supportedDegreeLE d)

/--
Coordinate-active Gaussian increments inherit the finite-Hermite
hypercontractive cubic bound from the coefficient target.
-/
theorem gaussianMean_abs_gaussianTargetEval_coordinateActivePart_pow_three_le
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) (i : Fin n) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |(Q.coordinateActivePart i).gaussianTargetEval z| ^ (3 : ℕ))
      ≤
    (2 * Real.sqrt 2) ^ d * (Q.influence i) ^ (3 / 2 : ℝ) := by
  have hsuppActive : (Q.coordinateActivePart i).supportedDegreeLE d :=
    Q.coordinateActivePart_supportedDegreeLE i hsupp
  have hmain :=
    (Q.coordinateActivePart i).gaussianMean_abs_gaussianTargetEval_pow_three_le_of_supportedDegreeLE
      hsuppActive
  rwa [Q.gaussianMean_gaussianTargetEval_coordinateActivePart_sq_eq_influence i] at hmain

/--
Low-degree coordinate-active Gaussian increments have cubic moment controlled
by the low-degree influence.
-/
theorem gaussianMean_abs_gaussianTargetEval_lowDegreePart_coordinateActivePart_pow_three_le
    (d : ℕ) (i : Fin n) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |((Q.lowDegreePart d).coordinateActivePart i).gaussianTargetEval z| ^ (3 : ℕ))
      ≤
    (2 * Real.sqrt 2) ^ d * (Q.lowDegreeInfluence d i) ^ (3 / 2 : ℝ) := by
  have hmain :=
    (Q.lowDegreePart d).gaussianMean_abs_gaussianTargetEval_coordinateActivePart_pow_three_le
      (Q.lowDegreePart_supportedDegreeLE d) i
  rwa [Q.influence_lowDegreePart_eq d i] at hmain

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/--
Componentwise low-degree Gaussian coordinate-active increments satisfy the
degree-sensitive cubic bound in terms of the component low-degree influence.
-/
theorem gaussianMean_abs_gaussianCoordinateActiveIncrement_lowDegreePart_pow_three_le_coord_lowDegreeInfluence
    (d : ℕ) (i : Fin n) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |(Q.lowDegreePart d).gaussianCoordinateActiveIncrement i j z| ^ (3 : ℕ))
      ≤
    (2 * Real.sqrt 2) ^ d *
      ((Q.coord j).lowDegreeInfluence d i) ^ (3 / 2 : ℝ) := by
  simpa [gaussianCoordinateActiveIncrement] using
    (Q.coord j).gaussianMean_abs_gaussianTargetEval_lowDegreePart_coordinateActivePart_pow_three_le
      d i

/--
Componentwise low-degree Gaussian coordinate-active increments satisfy the
same cubic bound with the vector low-degree influence budget.
-/
theorem gaussianMean_abs_gaussianCoordinateActiveIncrement_lowDegreePart_pow_three_le_lowDegreeInfluence
    (d : ℕ) (i : Fin n) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |(Q.lowDegreePart d).gaussianCoordinateActiveIncrement i j z| ^ (3 : ℕ))
      ≤
    (2 * Real.sqrt 2) ^ d *
      (Q.lowDegreeInfluence d i) ^ (3 / 2 : ℝ) := by
  have hmain :=
    Q.gaussianMean_abs_gaussianCoordinateActiveIncrement_lowDegreePart_pow_three_le_coord_lowDegreeInfluence
      d i j
  have hcoord :
      (Q.coord j).lowDegreeInfluence d i ≤ Q.lowDegreeInfluence d i :=
    Q.coord_lowDegreeInfluence_le_lowDegreeInfluence j d i
  have hcoord_nonneg : 0 ≤ (Q.coord j).lowDegreeInfluence d i :=
    (Q.coord j).lowDegreeInfluence_nonneg d i
  have hpow :
      ((Q.coord j).lowDegreeInfluence d i) ^ (3 / 2 : ℝ)
        ≤
      (Q.lowDegreeInfluence d i) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hcoord_nonneg hcoord (by positivity)
  exact hmain.trans
    (mul_le_mul_of_nonneg_left hpow
      (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) d))

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
