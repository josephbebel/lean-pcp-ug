import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.StandardReduction
import UniqueGames.LongCodeMOO.Gaussian.Witness
import Gaussian.NoiseStability.Lemmas
import Gaussian.NoiseStability.One

/-!
# Gaussian `L²` mass of finite Hermite sums

This file reduces the coefficient-mass form of the finite-Hermite cubic bound to an `L² → L³`
hypercontractive inequality whose right-hand side is the Gaussian `L²` norm of the polynomial.

For a finite sum over distinct normalized Hermite monomials, the Gaussian second moment equals
the sum of the squared coefficients (`gaussianMean_sq_mooFiniteHermiteSum`). Substituting this
identity turns the `L² → L³` inequality into the coefficient-mass bound.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory Gaussian

noncomputable section

/-- The Gaussian `L² → L³` hypercontractive inequality for the finite-Hermite last-coordinate
block, asserted uniformly over all `R`, `d`, `i` and `h`: `E|P|³ ≤ (2√2)^d (E P²)^{3/2}`, where
`P = longCodeCanonicalGaussianLastCoordFiniteHermiteSum d i h`. -/
def MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive
    (q : ℕ) [NeZero q] : Prop :=
  ∀ {R : ℕ} [NeZero R], ∀ d : ℕ, ∀ i : Fin R, ∀ h : LongCodeRealFunc q R,
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ 3)
      ≤
    (2 * Real.sqrt 2) ^ d *
      (Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          (longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z) ^ 2))
        ^ (3 / 2 : ℝ)

/-- Gaussian noise stability at correlation `1` is the second moment. -/
lemma gaussianNoiseStability_one_eq_gaussianMean_sq
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_sq_int :
      MeasureTheory.Integrable
        (fun x => (f x) ^ (2 : ℕ))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    gaussianNoiseStability n 1 f =
      Gaussian.gaussianMean n (fun x => (f x) ^ (2 : ℕ)) := by
  let μ := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hprod_int_sq :
      MeasureTheory.Integrable
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (f p.1) ^ (2 : ℕ))
        (μ.prod μ) := by
    simpa [μ] using (MeasureTheory.Integrable.comp_fst (ν := μ) hf_sq_int)
  have hprod_int :
      MeasureTheory.Integrable
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          f p.1 * f (fun i => (1 : ℝ) * p.1 i + Real.sqrt (1 - 1 ^ 2) * p.2 i))
        (μ.prod μ) := by
    refine hprod_int_sq.congr ?_
    filter_upwards with p
    simp [pow_two]
  calc
    gaussianNoiseStability n 1 f
      = Gaussian.gaussianMean n (fun x => f x * gaussianNoiseOp n 1 f x) := by
          exact Gaussian.gaussianNoiseStability_eq_mean_times_noiseOp'
            n 1 f hf_meas hprod_int
    _ = Gaussian.gaussianMean n (fun x => f x * f x) := by
          congr 1
          funext x
          rw [gaussianNoiseOp_one]
    _ = Gaussian.gaussianMean n (fun x => (f x) ^ (2 : ℕ)) := by
          congr 1
          funext x
          rw [pow_two]

/-- Parseval for finite Hermite sums: if the multi-indices `α` are injective on `s`, the
Gaussian second moment of `∑_{i ∈ s} c_i H_{α_i}` is `∑_{i ∈ s} c_i²`. -/
lemma gaussianMean_sq_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ)
    (hinj : Set.InjOn α (↑s : Set ι)) :
    Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))
      =
    Finset.sum s (fun i => (c i) ^ (2 : ℕ)) := by
  have hmeas : Measurable (mooFiniteHermiteSum (n := n) s α c) :=
    measurable_mooFiniteHermiteSum (n := n) s α c
  have hsq_int :
      MeasureTheory.Integrable
        (fun x => (mooFiniteHermiteSum (n := n) s α c x) ^ (2 : ℕ))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_sq_mooFiniteHermiteSum (n := n) s α c
  calc
    Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))
      = gaussianNoiseStability n 1 (mooFiniteHermiteSum (n := n) s α c) := by
          symm
          exact gaussianNoiseStability_one_eq_gaussianMean_sq
            (f := mooFiniteHermiteSum (n := n) s α c) hmeas hsq_int
    _ = Finset.sum s (fun i => (1 : ℝ) ^ multiDegree (n := n) (α i) * (c i) ^ 2) := by
          exact gaussianNoiseStability_mooFiniteHermiteSum
            (n := n) (ι := ι) 1 ⟨by norm_num, by norm_num⟩ s α c hinj
    _ = Finset.sum s (fun i => (c i) ^ (2 : ℕ)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp

/-- The `L² → L³` inequality implies the coefficient-mass form with constant `(2√2)^d`. -/
theorem mooUniformQaryGaussianLastCoordFiniteHermiteStandardHypercontractive_of_L2
    {q : ℕ} [NeZero q]
    (hL2 : MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive q) :
    MooUniformQaryGaussianLastCoordFiniteHermiteStandardHypercontractive q := by
  intro R _ d i h
  let n := longCodeCanonicalGaussianDim (q := q) (R := R) d
  let s := longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i
  let α := longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d
  let c := longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h
  have hmain :
      Gaussian.gaussianMean n
        (fun z =>
          |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ (3 : ℕ))
        ≤
      (2 * Real.sqrt 2) ^ d *
        (Gaussian.gaussianMean n
          (fun z =>
            (longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z) ^ (2 : ℕ)))
          ^ (3 / 2 : ℝ) := by
    simpa [n] using hL2 d i h
  have hinj : Set.InjOn α (↑s : Set _) := by
    exact longCodeCanonicalGaussianLastCoordBlock_multiIndex_injOn
      (q := q) (R := R) d i
  have hmass :
      Gaussian.gaussianMean n
        (fun z =>
          (longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z) ^ (2 : ℕ))
        =
      longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h := by
    rw [longCodeCanonicalGaussianLastCoordFiniteHermiteSum_eq_mooFiniteHermiteSum
      (q := q) (R := R) d i h]
    rw [gaussianMean_sq_mooFiniteHermiteSum (n := n) s α c hinj]
    exact sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq_mass
      (q := q) (R := R) d i h
  calc
    Gaussian.gaussianMean n
      (fun z =>
        |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ (3 : ℕ))
      ≤
      (2 * Real.sqrt 2) ^ d *
        (Gaussian.gaussianMean n
          (fun z =>
            (longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z) ^ (2 : ℕ)))
          ^ (3 / 2 : ℝ) := by
      exact hmain
    _ =
      (2 * Real.sqrt 2) ^ d *
        (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ) := by
      rw [hmass]

/-- The `L² → L³` inequality implies the finite-Hermite cubic bound with constant `(8√q)^d`. -/
theorem mooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive_of_L2
    {q : ℕ} [NeZero q]
    (hL2 : MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive q) :
    MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive q := by
  exact
    mooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive_of_standard
      (q := q) (mooUniformQaryGaussianLastCoordFiniteHermiteStandardHypercontractive_of_L2
        (q := q) hL2)

end

end
end UniqueGames
