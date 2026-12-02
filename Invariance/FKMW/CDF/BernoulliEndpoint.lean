import Gaussian.Anticoncentration.CarberyWright.IntervalVariance
import Invariance.FKMW.CDF.Bridge
import Invariance.FKMW.CDF.Gaussian.IntervalMass
import Invariance.FKMW.CDF.Gaussian.Affine
import Invariance.FKMW.CDF.Gaussian.Polynomial
open Finset

/-!
# CDF-distance corollary at the Bernoulli endpoint

This file proves the `μ_p` endpoint version of Corollary 5.11 (CDF distance) of Filmus, Kindler,
Mossel and Wimmer, *Invariance principle on the slice* (CCC 2016), under the extra hypothesis
`hvar_pos` that the variance of `f`'s scaled harmonic extension under the standard Gaussian
measure is positive. `gaussianVar_scaledHarmonicPoly_ge_half` derives that hypothesis from the
paper's assumptions.

The proof:
1. use the Lévy-distance corollary (Corollary 5.9) twice, through the slice, to compare the
   distributions of `f` under `μ_p` and under `𝒢_p` in Lévy distance;
2. transfer Gaussian anti-concentration (the Carbery–Wright inequality) to an anti-concentration
   inequality for `f` under `μ_p`, with a slightly worse constant;
3. apply `cor_cdf_distance_endpoint_explicit_of_anticoncentration`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open Gaussian

/-- Carbery–Wright for the harmonic extension: if `f` has degree at most `d` (with
`0 < d ≤ harmonicExtensionDegree f`) and the scaled polynomial `scaledHarmonicPoly f p` has positive
Gaussian variance `v`, then under `𝒢_p` the harmonic extension of `f` lies in `(σ, σ + η]` with
probability at most `cwConst · d · ((η / √v) / 2)^{1/d}`. -/
theorem gaussianMeanP_intervalIndicator_harmonicExtension_le_carberyWright
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (d : ℕ) (hd_pos : 0 < d) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ)
    (σ η : ℝ) (hη_pos : 0 < η)
    (hvar_pos :
      0 <
        Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
          (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2) :
    gaussianMeanP n p
        (fun x => intervalIndicator σ η (harmonicExtension (n := n) (r := r) f x))
      ≤ (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
          (((η /
                    Real.sqrt
                      (Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
                        (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2)) / 2) ^
              (1 / (d : ℝ))) := by
  let v : ℝ :=
    Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
      (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2
  have hv_pos : 0 < v := by
    simpa [v] using hvar_pos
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
  -- Rewrite the harmonic extension as the evaluation of the scaled polynomial.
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
  -- Apply the Carbery–Wright interval-mass bound to the scaled polynomial.
  have hdeg_q :
      (scaledHarmonicPoly (n := n) (r := r) f p).hasDegreeAtMost d :=
    scaledHarmonicPoly_hasDegreeAtMost (n := n) (r := r) f d hd hdeg p
  have hcw :=
    Gaussian.CarberyWright.gaussianPi_real_interval_eval_le_of_variance_pos
      (q := scaledHarmonicPoly (n := n) (r := r) f p) (d := d) hd_pos hdeg_q
      (v := v) (hvar := rfl) hv_pos σ η hη_pos
  simpa [v] using hcw

/-- Corollary 5.11 at the Bernoulli endpoint, with explicit constants and the extra hypothesis
`hvar_pos`. Let `p = r/n ∈ (0, 1)`, let `f` on the slice have degree at most `d`, variance at most
`1` and influences at most `τslice`, and let `0 < η < 1/2` with `τslice ≤ X_p^{-d} η^240` and
`n ≥ X_p^d / η^240`. If the scaled polynomial `scaledHarmonicPoly f p` has positive Gaussian
variance `v`, then for every `σ` the CDFs of `f` under the slice measure and under `μ_p` differ at
`σ` by at most `cwConst · d · ((5η / √v) / 2)^{1/d} + 5η`. -/
theorem cor_cdf_distance_bernoulli_explicit_of_carberyWright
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
          endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ)| ≤
        (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
              ((((5 * η) /
                            Real.sqrt
                              (Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
                                (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2)) / 2) ^
                  (1 / (d : ℝ))) +
            5 * η := by
  classical
  -- Lévy distance from the slice to `μ_p` and to `𝒢_p`.
  have hlevy_ber :=
    cor_levy_distance_explicit
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τslice := τslice)
      (hVar := hVar) (h_low_influence := h_low_influence)
      (ε := η) (hε_pos := hη_pos) (hε_lt_half := hη_lt_half)
      (hτ := hτ) (hn := hn) Endpoint.cube
  have hlevy_gauss :=
    cor_levy_distance_explicit
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τslice := τslice)
      (hVar := hVar) (h_low_influence := h_low_influence)
      (ε := η) (hε_pos := hη_pos) (hε_lt_half := hη_lt_half)
      (hτ := hτ) (hn := hn) Endpoint.gaussian
  -- Compare Bernoulli CDF to Gaussian CDF with a `2η` shift.
  have hber_le_gauss_shift :
      ∀ t : ℝ,
        endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator t) ≤
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (t + 2 * η)) + 2 * η := by
    intro t
    have h1 := (hlevy_ber t).2
    have h2 := (hlevy_gauss (t + 2 * η)).1
    -- `slice(t+η) ≤ gauss(t+2η) + η`.
    have hs :
        avg (fun S : Slice n r => cdfIndicator (t + η) (f S)) ≤
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (t + 2 * η)) + η := by
      have hshift : (t + 2 * η) - η = t + η := by ring
      have := add_le_add_right h2 η
      simpa [hshift, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    calc
      endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator t)
          ≤ avg (fun S : Slice n r => cdfIndicator (t + η) (f S)) + η := h1
      _ ≤ (endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (t + 2 * η)) + η) + η := by
            gcongr
      _ = endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (t + 2 * η)) + 2 * η := by ring
  have hber_ge_gauss_shift :
      ∀ t : ℝ,
        endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (t - 2 * η)) - 2 * η ≤
          endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator t) := by
    intro t
    have h1 := (hlevy_ber t).1
    have h2 := (hlevy_gauss (t - 2 * η)).2
    -- `gauss(t-2η) ≤ slice(t-η) + η`.
    have hs :
        endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (t - 2 * η)) ≤
          avg (fun S : Slice n r => cdfIndicator (t - η) (f S)) + η := by
      have hshift : η + (t + -(2 * η)) = t + -η := by ring
      simpa [hshift, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h2
    have hs' :
        endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (t - 2 * η)) - 2 * η
          ≤ avg (fun S : Slice n r => cdfIndicator (t - η) (f S)) - η := by
      have := sub_le_sub_right hs (2 * η)
      have hR :
          (avg (fun S : Slice n r => cdfIndicator (t - η) (f S)) + η) - 2 * η =
            avg (fun S : Slice n r => cdfIndicator (t - η) (f S)) - η := by
        ring
      simpa [hR] using this
    exact le_trans hs' h1
  let v : ℝ :=
    Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
      (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2
  have hv_pos : 0 < v := by
    simpa [v] using hvar_pos
  -- Anti-concentration for `μ_p`, transferred from the Gaussian via Lévy distance and
  -- Carbery–Wright.
  let A : ℝ :=
    (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
        ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ))) + 4 * η
  have hA_nonneg : 0 ≤ A := by
    have hη_nonneg : 0 ≤ η := le_of_lt hη_pos
    have hc : 0 ≤ Gaussian.CarberyWright.cwConst := Gaussian.CarberyWright.cwConst_nonneg
    have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
    have hsqrt_nonneg : 0 ≤ Real.sqrt v := le_of_lt (Real.sqrt_pos.2 hv_pos)
    have hbase : 0 ≤ ((5 * η) / Real.sqrt v) / 2 := by
      have hnum_nonneg : 0 ≤ 5 * η := by positivity
      have : 0 ≤ (5 * η) / Real.sqrt v := by
        exact div_nonneg hnum_nonneg hsqrt_nonneg
      exact div_nonneg this (by positivity)
    have hrpow : 0 ≤ (((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)) :=
      Real.rpow_nonneg hbase _
    have hcd : 0 ≤ Gaussian.CarberyWright.cwConst * (d : ℝ) := mul_nonneg hc hd0
    have hprod :
        0 ≤ (Gaussian.CarberyWright.cwConst * (d : ℝ)) * ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ))) :=
      mul_nonneg hcd hrpow
    dsimp [A]
    exact add_nonneg hprod (by positivity)
  have hanti :
      ∀ σ : ℝ,
        endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator (σ + η))
          ≤ endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ) + A := by
    intro σ
    have hη_nonneg : 0 ≤ η := le_of_lt hη_pos
    -- Step 1: compare Bernoulli CDF to Gaussian CDF.
    have hupper :
        endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator (σ + η))
          ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ + 3 * η)) + 2 * η := by
      have hsum : η + (σ + 2 * η) = σ + 3 * η := by ring
      simpa [hsum, add_assoc, add_left_comm, add_comm] using hber_le_gauss_shift (t := σ + η)
    have hlower :
        endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ - 2 * η))
          ≤ endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ) + 2 * η := by
      have h := hber_ge_gauss_shift (t := σ)
      have := add_le_add_right h (2 * η)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    -- Step 2: bound the Gaussian CDF increment by the corresponding interval probability.
    have hgap :
        endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ + 3 * η))
          ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ - 2 * η)) +
              gaussianMeanP n p
                (fun x => intervalIndicator (σ - 2 * η) (5 * η)
                  (harmonicExtension (n := n) (r := r) f x)) := by
      have hsum : (σ - 2 * η) + 5 * η = σ + 3 * η := by ring
      have hmean0 :=
        gaussian_endpoint_cdf_gap_le_intervalIndicatorMean (f := f) (p := p)
          (σ := σ - 2 * η) (η := 5 * η) (by positivity)
      simpa [hsum] using hmean0
    -- Step 3: apply Carbery–Wright to the interval probability.
    have hcw_interval :
        gaussianMeanP n p
            (fun x =>
              intervalIndicator (σ - 2 * η) (5 * η)
                (harmonicExtension (n := n) (r := r) f x))
          ≤ (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
              ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ))) := by
      have h5η_pos : 0 < 5 * η := by positivity
      simpa using
        gaussianMeanP_intervalIndicator_harmonicExtension_le_carberyWright
          (n := n) (r := r)
          (f := f)
          (d := d) (hd_pos := hd_pos) (hd := hd) (hdeg := hdeg)
          (p := p)
          (σ := σ - 2 * η) (η := 5 * η) h5η_pos (by simpa [v] using hv_pos)
    have hgap' :
        endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ + 3 * η))
          ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ - 2 * η)) +
              ((Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))) := by
      have hcw_add :
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ - 2 * η)) +
              gaussianMeanP n p
                (fun x => intervalIndicator (σ - 2 * η) (5 * η)
                  (harmonicExtension (n := n) (r := r) f x))
            ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ - 2 * η)) +
                ((Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                  ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))) := by
        exact add_le_add_right hcw_interval _
      exact le_trans hgap hcw_add
    have hstep :
        endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator (σ + η))
          ≤ endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ) +
              (2 * η +
                ((Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                  ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))) +
                2 * η) := by
      have hgap_plus :
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ + 3 * η)) +
              2 * η
            ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ - 2 * η)) +
                ((Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                  ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))) +
                2 * η := by
        have := add_le_add_left hgap' (2 * η)
        simpa [add_assoc, add_left_comm, add_comm] using this
      have hlower_plus :
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ - 2 * η)) +
                ((Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                  ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))) +
                2 * η
            ≤ endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ) +
                (2 * η +
                  ((Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                    ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))) +
                  2 * η) := by
        have := add_le_add_left hlower
          (((Gaussian.CarberyWright.cwConst) * (d : ℝ) *
            ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))) + 2 * η)
        simpa [add_assoc, add_left_comm, add_comm] using this
      exact le_trans hupper (le_trans hgap_plus hlower_plus)
    have hrew :
        endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ) +
              (2 * η +
                ((Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                  ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ)))) +
                2 * η) =
          endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ) + A := by
      dsimp [A]
      ring_nf
    rw [hrew] at hstep
    exact hstep
  intro σ
  have hmain :=
    cor_cdf_distance_endpoint_explicit_of_anticoncentration
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τslice := τslice)
      (hVar := hVar) (h_low_influence := h_low_influence)
      (η := η) (hη_pos := hη_pos) (hη_lt_half := hη_lt_half)
      (hτ := hτ) (hn := hn)
      (e := Endpoint.cube)
      (A := A) (hA_nonneg := hA_nonneg) hanti σ
  have hsum :
      A + η =
        (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
              ((((5 * η) / Real.sqrt v) / 2) ^ (1 / (d : ℝ))) + 5 * η := by
    dsimp [A]
    ring
  simpa [hsum, add_assoc, add_left_comm, add_comm] using hmain

end

end

end

end Invariance.FKMW
