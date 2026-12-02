import Invariance.FKMW.CDF.Gaussian.Endpoint
import Invariance.FKMW.CDF.BernoulliEndpoint
open Finset

/-!
# CDF-distance corollary for both endpoints

This file states one CDF-distance bound, Corollary 5.11 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice* (CCC 2016), with explicit constants, covering both endpoints
`π ∈ {𝒢_p, μ_p}`.

It relies on the Carbery–Wright interval-mass bound (Gaussian small ball,
`Gaussian.CarberyWright.exists_gaussian_secondMoment_smallBall_constant`). The statement carries
the extra hypothesis `hvar_pos` (the scaled harmonic extension has positive Gaussian variance),
which the paper does not assume; `gaussianVar_scaledHarmonicPoly_ge_half` derives it, and
`cor_cdf_distance` is the statement without it.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- Corollary 5.11 with explicit constants, for both endpoints, under the extra hypothesis
`hvar_pos`. Let `p = r/n ∈ (0, 1)`, let `f` on the slice have degree at most `d`, variance at most
`1` and influences at most `τslice`, and let `0 < η < 1/2` with `τslice ≤ X_p^{-d} η^240` and
`n ≥ X_p^d / η^240`. If `scaledHarmonicPoly f p` has positive Gaussian variance `v`, then for each
endpoint `π ∈ {𝒢_p, μ_p}` and every `σ`, the CDFs of `f` under the slice measure and under `π`
differ at `σ` by at most `cwConst · d · ((5η / √v) / 2)^{1/d} + 5η`. -/
theorem cor_cdf_distance_explicit_of_carberyWright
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
      ∀ ep : Endpoint, ∀ σ : ℝ,
        |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
            endpointMean (n := n) (r := r) ep p f (cdfIndicator σ)| ≤
          (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
              ((((5 * η) /
                          Real.sqrt
                            (Gaussian.gaussianMean n (fun z =>
                                  ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
                                (Gaussian.gaussianMean n (fun z =>
                                      (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2)) /
                        2) ^ (1 / (d : ℝ))) +
            5 * η := by
  classical
  intro ep σ
  cases ep with
  | gaussian =>
      have hgauss :=
        cor_cdf_distance_gaussian_explicit_of_carberyWright
          (n := n) (r := r)
          (hrn := hrn) (hn_pos := hn_pos)
          (f := f)
          (d := d) (hd_pos := hd_pos) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
          (τslice := τslice)
          (hVar := hVar) (h_low_influence := h_low_influence)
          (η := η) (hη_pos := hη_pos) (hη_lt_half := hη_lt_half)
          (hτ := hτ) (hn := hn) hvar_pos σ
      -- Relax from `η` to `5η`.
      let v : ℝ :=
        Gaussian.gaussianMean n (fun z => ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
          (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2
      have hv_pos : 0 < v := by
        simpa [v] using hvar_pos
      have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.2 hv_pos
      have hη_nonneg : 0 ≤ η := le_of_lt hη_pos
      have hbase_le : η / Real.sqrt v / (2 : ℝ) ≤ (5 * η) / Real.sqrt v / (2 : ℝ) := by
        have hsqrt_nonneg : 0 ≤ Real.sqrt v := le_of_lt hsqrt_pos
        have hη_le_fiveη : η ≤ 5 * η := by
          have hfourη_nonneg : 0 ≤ 4 * η := by positivity
          calc
            η ≤ η + 4 * η := le_add_of_nonneg_right hfourη_nonneg
            _ = 5 * η := by ring
        have hdiv : η / Real.sqrt v ≤ (5 * η) / Real.sqrt v := by
          exact div_le_div_of_nonneg_right hη_le_fiveη hsqrt_nonneg
        exact div_le_div_of_nonneg_right hdiv (by norm_num)
      have hrpow_le :
          (η / Real.sqrt v / (2 : ℝ)) ^ (1 / (d : ℝ)) ≤
            ((5 * η) / Real.sqrt v / (2 : ℝ)) ^ (1 / (d : ℝ)) := by
        have hbase_nonneg : 0 ≤ η / Real.sqrt v / (2 : ℝ) := by
          have hsqrt_nonneg : 0 ≤ Real.sqrt v := le_of_lt hsqrt_pos
          have : 0 ≤ η / Real.sqrt v := div_nonneg hη_nonneg hsqrt_nonneg
          exact div_nonneg this (by norm_num)
        have hexp_nonneg : 0 ≤ (1 / (d : ℝ)) := by
          have : 0 < (1 / (d : ℝ)) := by
            have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd_pos
            positivity
          exact le_of_lt this
        exact Real.rpow_le_rpow hbase_nonneg hbase_le hexp_nonneg
      have hη_le : η ≤ 5 * η := by
        have hfourη_nonneg : 0 ≤ 4 * η := by positivity
        calc
          η ≤ η + 4 * η := le_add_of_nonneg_right hfourη_nonneg
          _ = 5 * η := by ring
      have hrelax :
          (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                ((η / Real.sqrt v / (2 : ℝ)) ^ (1 / (d : ℝ))) + η
            ≤
            (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                (((5 * η) / Real.sqrt v / (2 : ℝ)) ^ (1 / (d : ℝ))) + 5 * η := by
        have hc : 0 ≤ Gaussian.CarberyWright.cwConst := Gaussian.CarberyWright.cwConst_nonneg
        have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
        have hmul :
            (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                  ((η / Real.sqrt v / (2 : ℝ)) ^ (1 / (d : ℝ)))
              ≤
              (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
                  (((5 * η) / Real.sqrt v / (2 : ℝ)) ^ (1 / (d : ℝ))) := by
          have hcd : 0 ≤ Gaussian.CarberyWright.cwConst * (d : ℝ) := mul_nonneg hc hd0
          exact mul_le_mul_of_nonneg_left hrpow_le hcd
        exact add_le_add hmul hη_le
      have : |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
            endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ)| ≤
          (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
              ((η / Real.sqrt v / (2 : ℝ)) ^ (1 / (d : ℝ))) + η := by
        simpa [v, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hgauss
      have : |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
            endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ)| ≤
          (Gaussian.CarberyWright.cwConst) * (d : ℝ) *
              (((5 * η) / Real.sqrt v / (2 : ℝ)) ^ (1 / (d : ℝ))) + 5 * η := by
        exact le_trans this hrelax
      simpa [v, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  | cube =>
      simpa using
        cor_cdf_distance_bernoulli_explicit_of_carberyWright
          (n := n) (r := r)
          (hrn := hrn) (hn_pos := hn_pos)
          (f := f)
          (d := d) (hd_pos := hd_pos) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
          (τslice := τslice)
          (hVar := hVar) (h_low_influence := h_low_influence)
          (η := η) (hη_pos := hη_pos) (hη_lt_half := hη_lt_half)
          (hτ := hτ) (hn := hn) hvar_pos σ

end

end

end

end Invariance.FKMW
