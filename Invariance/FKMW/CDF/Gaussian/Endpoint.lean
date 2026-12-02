import Gaussian.Anticoncentration.CarberyWright.IntervalVariance
import Invariance.FKMW.CDF.Gaussian.IntervalMass
import Invariance.FKMW.CDF.Gaussian.Affine
import Invariance.FKMW.CDF.Gaussian.Polynomial
open Finset

/-!
# CDF-distance corollary at the Gaussian endpoint

This file proves Corollary 5.11 (CDF distance) of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice* (CCC 2016) at the Gaussian endpoint `𝒢_p`, with explicit
constants, under the additional hypothesis that the scaled harmonic extension has positive
Gaussian variance. The analytic input is the Carbery–Wright interval bound
`Gaussian.CarberyWright.gaussianPi_real_interval_eval_le_of_variance_pos`, which rests on
`exists_gaussian_secondMoment_smallBall_constant` (module
`Gaussian.Anticoncentration.CarberyWright.Moment`), proved with the Kannan–Lovász–Simonovits
localization lemma (module `Gaussian.Anticoncentration.KLS.Localization`).

The interval bound holds for every positive Gaussian variance `v` (by rescaling the polynomial).
The variance hypothesis follows from the assumptions of Corollary 5.11 by
`gaussianVar_scaledHarmonicPoly_ge_half`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open Gaussian

/-- Corollary 5.11 at the Gaussian endpoint, with explicit constants and the extra hypothesis
`hvar_pos`. Let `p = r/n ∈ (0, 1)`, let `f` on the slice have degree at most `d ≥ 1`, variance at
most `1` and influences at most `τslice`, and let `0 < η < 1/2` with `τslice ≤ X_p^{-d} η^240` and
`n ≥ X_p^d / η^240`. If `scaledHarmonicPoly f p` has positive Gaussian variance `v`, then for every
`σ` the CDFs of `f` under the slice measure and under `𝒢_p` differ at `σ` by at most
`cwConst · d · ((η / √v) / 2)^{1/d} + η`. -/
theorem cor_cdf_distance_gaussian_explicit_of_carberyWright
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd_pos : 0 < d) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τslice : ℝ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt_half : η < 1 / 2)
    (hτ : τslice ≤ (levyXp p) ^ (-(d : ℝ)) * η ^ (240 : ℝ))
    (hn : (levyXp p) ^ (d : ℝ) / η ^ (240 : ℝ) ≤ (n : ℝ))
    (hvar_pos :
      0 <
        Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
          (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2) :
    ∀ σ : ℝ,
      |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ)| ≤
        (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
            (((η / Real.sqrt
                  (Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
                    (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2)) / 2)
                ^ (1 / (d : ℝ))) + η := by
  -- Apply `cor_cdf_distance_gaussian_explicit_of_interval_bound` with the Carbery–Wright bound
  -- `A = cwConst · d · ((η / √v) / 2)^{1/d}`.
  let v : ℝ :=
    Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
      (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2
  have hv_pos : 0 < v := by
    simpa [v] using hvar_pos
  let A : ℝ := (Gaussian.CarberyWright.cwConst) * (d : ℝ) * (((η / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    have hc : 0 ≤ Gaussian.CarberyWright.cwConst := by
      exact Gaussian.CarberyWright.cwConst_nonneg
    have hd0 : 0 ≤ (d : ℝ) := by
      exact_mod_cast (Nat.zero_le d)
    have hbase : 0 ≤ (η / Real.sqrt v) / 2 := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt v := le_of_lt (Real.sqrt_pos.2 hv_pos)
      have : 0 ≤ η / Real.sqrt v := by
        exact div_nonneg (le_of_lt hη_pos) hsqrt_nonneg
      nlinarith
    have hrpow : 0 ≤ ((η / Real.sqrt v) / 2) ^ (1 / (d : ℝ)) := by
      exact Real.rpow_nonneg hbase (1 / (d : ℝ))
    have hcd : 0 ≤ Gaussian.CarberyWright.cwConst * (d : ℝ) := by
      exact mul_nonneg hc hd0
    have hcdp :
        0 ≤ (Gaussian.CarberyWright.cwConst * (d : ℝ)) * (((η / Real.sqrt v) / 2) ^ (1 / (d : ℝ))) := by
      exact mul_nonneg hcd hrpow
    simpa [mul_assoc] using hcdp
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
  -- Reduce `gaussianMeanP` interval-mass to a standard Gaussian `gaussianPi` interval event.
  have hmean_eq :
      gaussianMeanP n p
          (fun x => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x))
        =
      Gaussian.gaussianMean n
          (fun z =>
            intervalIndicator σ η
              (harmonicExtension (n := n) (r := r) f
                (fun i => Real.sqrt (p * (1 - p)) * z i))) := by
    simpa using
      (gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled (n := n) (r := r) f p
        (intervalIndicator σ η))
  -- Rewrite the harmonic extension as the scaled polynomial evaluation.
  have hpoly :
      (fun z : Fin n → ℝ =>
          intervalIndicator σ η
            (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)))
        =
      (fun z : Fin n → ℝ =>
          intervalIndicator σ η ((scaledHarmonicPoly (n := n) (r := r) f p).eval z)) := by
    funext z
    simp [scaledHarmonicPoly_eval]
  rw [hmean_eq, hpoly]
  -- Convert the Gaussian mean of an indicator to a real measure of an interval preimage.
  have hmeas_q : Measurable fun z : Fin n → ℝ =>
      (scaledHarmonicPoly (n := n) (r := r) f p).eval z :=
    MultilinearPoly.measurable_eval (n := n) (scaledHarmonicPoly (n := n) (r := r) f p)
  rw [gaussianMean_intervalIndicator_eq_real_preimage_Ioc
    (n := n) (u := fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z) hmeas_q
    (σ := σ) (η := η)]
  -- Carbery–Wright interval-mass bound for the scaled polynomial.
  have hdeg_q :
      (scaledHarmonicPoly (n := n) (r := r) f p).hasDegreeAtMost d :=
    scaledHarmonicPoly_hasDegreeAtMost (n := n) (r := r) f d hd hdeg p
  have hcw :=
    Gaussian.CarberyWright.gaussianPi_real_interval_eval_le_of_variance_pos
      (q := scaledHarmonicPoly (n := n) (r := r) f p) (d := d) hd_pos hdeg_q
      (v := v) (by rfl) hv_pos σ η hη_pos
  simpa [A, v] using hcw

end

end

end

end Invariance.FKMW
