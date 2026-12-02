import Invariance.FKMW.Applications.SmallBall.CdfUniform
import Invariance.FKMW.CDF.BernoulliEndpoint
import Invariance.FKMW.CDF.Gaussian.IntervalMass

/-!
# Small-ball estimate on the slice

For a degree-`≤ k` slice function `f` of variance exactly `1` with all influences `≤ τ₁`, on
slices of density in `[p₀, 1-p₀]` and `n ≥ N₁`, every interval `(a, a+η]` has `ν`-mass at most
`cwConst · k · η^{1/k} + 1/8` (`interval_mass_le`).  The slice CDF is within `1/16` of the
Gaussian CDF (`cor_cdf_distance_uniform`), and the Carbery–Wright inequality bounds the Gaussian
mass of the interval.
-/

open Invariance.FKMW Invariance.FKMW Set

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

noncomputable section

lemma interval_eq_cdf_sub (a η x : ℝ) (hη : 0 ≤ η) :
    (if a < x ∧ x ≤ a + η then (1 : ℝ) else 0) = cdfIndicator (a + η) x - cdfIndicator a x := by
  unfold cdfIndicator
  by_cases h1 : x ≤ a
  · have h2 : x ≤ a + η := by linarith
    simp [h1, h2, not_lt.2 h1]
  · have h1' : a < x := not_le.1 h1
    by_cases h2 : x ≤ a + η
    · simp [h1, h2, h1']
    · simp [h1, h2, h1']

/-- **Small-ball bound on the slice.**  For `0 < p₀ ≤ 1/2` and `k ≥ 1` there are `τ₁ > 0` and
`N₁` such that, on every slice of density `r/n ∈ [p₀, 1-p₀]` with `n ≥ N₁`, every `f` of degree
`≤ k` with variance `1` and all influences `≤ τ₁` satisfies
`Pr_ν[a < f ≤ a + η] ≤ cwConst · k · η^{1/k} + 1/8` for all `a` and `η > 0`. -/
theorem interval_mass_le {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ τ₁ N₁ : ℝ, 0 < τ₁ ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p₀ ≤ (r : ℝ) / n → (r : ℝ) / n ≤ 1 - p₀ →
      N₁ ≤ (n : ℝ) → ∀ f : Slice n r → ℝ, (∀ s : ℕ, k < s → degreeProj s f = 0) →
      avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 = 1 →
      (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ₁) → ∀ a η : ℝ, 0 < η →
      avg (fun S : Slice n r => if a < f S ∧ f S ≤ a + η then (1 : ℝ) else 0) ≤
        Gaussian.CarberyWright.cwConst * k * η ^ (1 / (k : ℝ)) + 1 / 8 := by
  classical
  obtain ⟨Yp, Y, hYp, hY, H⟩ := cor_cdf_distance_uniform hp₀ hp₀2
  have hq₀ : 0 < p₀ * (1 - p₀) := mul_pos hp₀ (by linarith)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(Yp * (k : ℝ) ^ Y) ^ (-(k : ℝ)) * (1 / 16 : ℝ) ^ (Y * (k : ℝ)),
    max ((Yp * (k : ℝ) ^ Y) ^ (k : ℝ) / (1 / 16 : ℝ) ^ (Y * (k : ℝ)))
      (max (8 * (k : ℝ) ^ 2 / (p₀ * (1 - p₀))) ((k : ℝ) / p₀)),
    by positivity, ?_⟩
  intro n r hrn hn hlo hhi hN f hdeg hVar hinf a η hη
  set p : ℝ := (r : ℝ) / n with hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hlo
  have hp_lt_one : p < 1 := by linarith
  have hN1 := (le_max_left _ _).trans hN
  have hN2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hrp : (r : ℝ) = p * n := by rw [hp]; field_simp
  have hkr : k ≤ r := by
    have : (k : ℝ) ≤ r := by
      rw [hrp]; rw [div_le_iff₀ hp₀] at hN3; nlinarith
    exact_mod_cast this
  have hknr : k ≤ n - r := by
    have h1 : (k : ℝ) ≤ n - r := by
      rw [hrp]
      have : (k : ℝ) ≤ p₀ * n := by rw [div_le_iff₀ hp₀] at hN3; linarith
      nlinarith
    have : ((k : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by rw [Nat.cast_sub hrn]; exact h1
    exact_mod_cast this
  have hkd : k ≤ harmonicExtensionDegree f := by
    unfold harmonicExtensionDegree; exact le_min hkr hknr
  have hε1 : (0 : ℝ) < 1 / 16 := by norm_num
  have hε2 : (1 / 16 : ℝ) < 1 / 2 := by norm_num
  have hnbig : (Yp * (k : ℝ) ^ Y) ^ (k : ℝ) / (1 / 16 : ℝ) ^ (Y * (k : ℝ)) ≤ (n : ℝ) := hN1
  have hcdf := H hrn hn f k hkd hdeg hlo hhi _ hVar hinf (1 / 16) hε1 hε2 le_rfl hnbig
  -- Gaussian variance lower bound
  have hYp8 : 8 * (k : ℝ) ^ 2 / (p * (1 - p)) ≤ (n : ℝ) := by
    have hmono : p₀ * (1 - p₀) ≤ p * (1 - p) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hlo) (by linarith : (0 : ℝ) ≤ 1 - p - p₀)]
    have hq : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
    refine le_trans ?_ hN2
    exact div_le_div_of_nonneg_left (by positivity) hq₀ hmono
  have hvar := gaussianVar_scaledHarmonicPoly_ge_half hn f k hkd hdeg p hp hp_pos hp_lt_one
    hYp8 hVar.ge
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (Gaussian.gaussianMean n (fun z =>
      ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
        (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hCW := gaussianMeanP_intervalIndicator_harmonicExtension_le_carberyWright (n := n) (r := r)
    f k (by omega) hkd hdeg p a η hη (lt_of_lt_of_le (by norm_num) hvar)
  have hbase : (η / Real.sqrt (Gaussian.gaussianMean n (fun z =>
      ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
        (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2)) / 2
      ≤ η := by
    have hs0 : (0 : ℝ) < Real.sqrt (Gaussian.gaussianMean n (fun z =>
      ((scaledHarmonicPoly (n := n) (r := r) f p).eval z) ^ 2) -
        (Gaussian.gaussianMean n (fun z => (scaledHarmonicPoly (n := n) (r := r) f p).eval z)) ^ 2) :=
      lt_of_lt_of_le (by norm_num) hsqrt
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hCW' : gaussianMeanP n p (fun x => intervalIndicator a η (harmonicExtension (n := n) (r := r) f x))
      ≤ Gaussian.CarberyWright.cwConst * k * η ^ (1 / (k : ℝ)) := by
    refine hCW.trans ?_
    have hc : 0 ≤ Gaussian.CarberyWright.cwConst * k := mul_nonneg Gaussian.CarberyWright.cwConst_nonneg hk0.le
    refine mul_le_mul_of_nonneg_left ?_ hc
    exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
  have hgap := gaussian_endpoint_cdf_gap_le_intervalIndicatorMean (n := n) (r := r) f p a η hη.le
  have h1 := hcdf Endpoint.gaussian (a + η)
  have h2 := hcdf Endpoint.gaussian a
  have hsub : avg (fun S : Slice n r => if a < f S ∧ f S ≤ a + η then (1 : ℝ) else 0) =
      avg (fun S : Slice n r => cdfIndicator (a + η) (f S)) -
        avg (fun S : Slice n r => cdfIndicator a (f S)) := by
    rw [← avg_sub]; congr 1; funext S; exact interval_eq_cdf_sub a η (f S) hη.le
  rw [hsub]
  have := abs_le.1 h1
  have := abs_le.1 h2
  linarith

end

end Applications

end

end Invariance.FKMW
