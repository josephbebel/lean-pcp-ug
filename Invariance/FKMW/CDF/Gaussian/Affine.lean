import Gaussian.Anticoncentration.AffineIntervalMass
import Slice.Harmonic.Gaussian.Measure
import Invariance.FKMW.CDF.Gaussian.IntervalMass
open Finset

/-!
# Affine comparison for the Gaussian CDF corollary

If the scaled harmonic extension `z ↦ F(√(p(1-p)) z)` of `f` is `L²`-close to an affine function
`⟨v, z⟩ + c` with `‖v‖ = 1`, the Gaussian interval mass of `harmonicExtension f` is bounded through
that affine function, and the Gaussian-endpoint CDF bound follows
(`cor_cdf_distance_gaussian_explicit_of_scaled_l2_close_affine`). This covers functions close to
degree `1`; the general degree-`d` case uses the Carbery–Wright inequality instead
(`cor_cdf_distance_gaussian_explicit_of_carberyWright`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Gaussian Slice Probability

/-- The standard Gaussian mean of the indicator of `u ∈ (σ, σ + η]` is the Gaussian measure of
that preimage. -/
lemma gaussianMean_intervalIndicator_eq_real_preimage_Ioc
    {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (σ η : ℝ) :
    Gaussian.gaussianMean n (fun z => intervalIndicator σ η (u z)) =
      (Gaussian.gaussianPi n).real {z | σ < u z ∧ u z ≤ σ + η} := by
  have hInd :
      (fun z : Fin n → ℝ => intervalIndicator σ η (u z)) =
        Set.indicator {z : Fin n → ℝ | σ < u z ∧ u z ≤ σ + η} (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : σ < u z ∧ u z ≤ σ + η
    · simp [intervalIndicator, Set.indicator, hz]
    · simp [intervalIndicator, Set.indicator, hz]
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [hInd, MeasureTheory.integral_indicator]
  · simp [Gaussian.gaussianPi, _root_.gaussianPi, MeasureTheory.Measure.real]
  · exact (hu_meas measurableSet_Ioi).inter (hu_meas measurableSet_Iic)

/-- Interval mass through an affine approximation: with `F` the harmonic extension of `f`, `‖v‖ = 1`
and `t > 0`, the `𝒢_p`-probability that `F ∈ (σ, σ + η]` is at most
`(η + 2t)/√(2π) + ‖F(√(p(1-p)) ·) - (⟨v, ·⟩ + c)‖²_{L²(γⁿ)} / t²`. -/
lemma gaussianMeanP_intervalIndicator_harmonicExtension_le_of_l2_close_affine_scaled
    {n r : ℕ}
    (f : Slice n r → ℝ) (p : ℝ)
    (v : Fin n → ℝ) (hv : ∑ i, (v i) ^ 2 = 1)
    (c σ η t : ℝ)
    (hη_nonneg : 0 ≤ η) (ht : 0 < t)
    (hL2 : MeasureTheory.Integrable
      (fun z : Fin n → ℝ =>
        (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i) -
          (linearFunctional v z + c)) ^ 2)
      (Gaussian.gaussianPi n)) :
    gaussianMeanP n p
      (fun x => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x))
      ≤
      (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
        (gaussianL2Distance' n
          (fun z : Fin n → ℝ =>
            harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))
          (fun z => linearFunctional v z + c)) ^ 2 / t ^ 2 := by
  have hcont :
      Continuous (fun z : Fin n → ℝ =>
        harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) := by
    have hHE := MultilinearPoly.harmonicExtension_continuous (f := f)
    have hscale : Continuous (fun z : Fin n → ℝ => fun i => Real.sqrt (p * (1 - p)) * z i) := by
      fun_prop
    exact hHE.comp hscale
  have hmean_eq :
      gaussianMeanP n p
        (fun x => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x))
        =
      Gaussian.gaussianMean n
        (fun z =>
          intervalIndicator σ η
            (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))) := by
    simpa using
      (gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled
        (n := n) (r := r) f p (intervalIndicator σ η))
  have hreal_eq :
      Gaussian.gaussianMean n
        (fun z =>
          intervalIndicator σ η
            (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)))
        =
      (Gaussian.gaussianPi n).real
        {z : Fin n → ℝ |
          σ <
              harmonicExtension (n := n) (r := r) f
                (fun i => Real.sqrt (p * (1 - p)) * z i) ∧
            harmonicExtension (n := n) (r := r) f
                (fun i => Real.sqrt (p * (1 - p)) * z i) ≤ σ + η} := by
    simpa using
      (gaussianMean_intervalIndicator_eq_real_preimage_Ioc
        (n := n)
        (u := fun z : Fin n → ℝ =>
          harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))
        (hu_meas := hcont.measurable) (σ := σ) (η := η))
  rw [hmean_eq, hreal_eq]
  exact Gaussian.gaussianPi_real_interval_le_of_l2_close_affine
    (n := n)
    (u := fun z : Fin n → ℝ =>
      harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))
    (v := v) (hv := hv) (c := c) (σ := σ) (η := η) (t := t)
    hη_nonneg ht hL2

/-- Gaussian-endpoint CDF bound for `f` whose scaled harmonic extension is close to an affine
function. Under the hypotheses of the Lévy-distance corollary with accuracy `η`, for `‖v‖ = 1`,
`t > 0` and every `σ`, the CDFs of `f` under the slice measure and under `𝒢_p` differ at `σ` by at
most `(η + 2t)/√(2π) + D² / t² + η`, where `D` is the Gaussian `L²` distance from
`F(√(p(1-p)) ·)` to `⟨v, ·⟩ + c`. -/
theorem cor_cdf_distance_gaussian_explicit_of_scaled_l2_close_affine
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τslice : ℝ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt_half : η < 1 / 2)
    (hτ : τslice ≤ (levyXp p) ^ (-(d : ℝ)) * η ^ (240 : ℝ))
    (hn : (levyXp p) ^ (d : ℝ) / η ^ (240 : ℝ) ≤ (n : ℝ))
    (v : Fin n → ℝ) (hv : ∑ i, (v i) ^ 2 = 1)
    (c t : ℝ) (ht : 0 < t)
    (hL2 : MeasureTheory.Integrable
      (fun z : Fin n → ℝ =>
        (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i) -
          (linearFunctional v z + c)) ^ 2)
      (Gaussian.gaussianPi n)) :
    ∀ σ : ℝ,
      |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ)| ≤
        (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
          (gaussianL2Distance' n
            (fun z : Fin n → ℝ =>
              harmonicExtension (n := n) (r := r) f
                (fun i => Real.sqrt (p * (1 - p)) * z i))
            (fun z => linearFunctional v z + c)) ^ 2 / t ^ 2 + η := by
  let A : ℝ :=
    (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
      (gaussianL2Distance' n
        (fun z : Fin n → ℝ =>
          harmonicExtension (n := n) (r := r) f
            (fun i => Real.sqrt (p * (1 - p)) * z i))
        (fun z => linearFunctional v z + c)) ^ 2 / t ^ 2
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  refine cor_cdf_distance_gaussian_explicit_of_interval_bound
    (n := n) (r := r)
    (hrn := hrn) (hn_pos := hn_pos)
    (f := f)
    (d := d) (hd := hd) (hdeg := hdeg)
    (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
    (τslice := τslice)
    (hVar := hVar) (h_low_influence := h_low_influence)
    (η := η) (hη_pos := hη_pos) (hη_lt_half := hη_lt_half)
    (hτ := hτ) (hn := hn)
    (A := A) (hA_nonneg := hA_nonneg) ?_
  intro σ
  dsimp [A]
  exact gaussianMeanP_intervalIndicator_harmonicExtension_le_of_l2_close_affine_scaled
    (n := n) (r := r) (f := f) (p := p)
    (v := v) (hv := hv) (c := c) (σ := σ) (η := η) (t := t)
    (le_of_lt hη_pos) ht hL2

end

end

end

end Invariance.FKMW
