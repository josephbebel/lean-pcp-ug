import Invariance.FKMW.Cutoff.RatioBound
import Invariance.FKMW.Cutoff.GaussianFactorization
import Invariance.FKMW.Centering.AtZero
import Slice.Harmonic.Gaussian.Measure
open Finset

/-!
# Cutoff argument: factorization and the fixed-width inequality

Two lemmas for the cutoff step of the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer (FKMW): the Gaussian factorization of `𝔼[ψ(f) · φ(S)]` in the
`gaussianMeanP` (FKMW's `𝒢_p`) normalization, and the abstract inequality bounding the
slice-versus-Gaussian difference for a fixed cutoff width `σ`, with explicit error terms.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

open CutoffBump
open GaussianFactorization

variable {n r : ℕ}
-- No `DecidableEq (Fin n)` variable is introduced: statements use the canonical instance, so
-- they combine with results of other files without instance mismatches.

/-! ### Gaussian Factorization In FKMW’s `𝒢_p` Convention -/

/-- Gaussian factorization in FKMW's `𝒢_p` normalization: for a slice function `f`, the
Gaussian expectation of `ψ(f̃(√(p(1-p)) z)) · φ_σ(∑ zᵢ / √n)` (with `f̃` the harmonic extension)
splits as `gaussianMeanP n p (ψ ∘ f̃)` times the Gaussian expectation of the cutoff. -/
lemma gaussianMean_prod_triBump_sum_div_sqrt_eq_mul_gaussianMeanP_mul_gaussianMean
    (f : Slice n r → ℝ) (p : ℝ) (σ : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
          triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) =
      gaussianMeanP n p (fun x : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f x)) *
        Gaussian.gaussianMean n (fun z : Fin n → ℝ => triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) := by
  classical
  -- Factorization under the standard Gaussian product measure.
  have htri :
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) =
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))) *
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) := by
    -- `triBump` is continuous (Lipschitz), hence measurable.
    have hφ : Measurable (triBump σ) := by
      exact (CutoffBump.lipschitzWith_triBump σ).continuous.measurable
    -- Apply the core factorization lemma with `c = √(p(1-p))`.
    simpa using
      (GaussianFactorization.gaussianMean_mul_prod_eq_mul_gaussianMean_mul_of_harmonic
        (n := n) (r := r) (f := f) (c := Real.sqrt (p * (1 - p)))
        (ψ := ψ) (φ := triBump σ) hψ hφ)
  -- Rewrite the first factor to FKMW's `gaussianMeanP` convention.
  have hshift :
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))) =
        gaussianMeanP n p (fun x : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f x)) := by
    -- This is exactly "remove the mean-shift" for harmonic extensions.
    simpa using
      (_root_.Slice.gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled (n := n) (r := r)
        (f := f) (p := p) (ψ := ψ)).symm
  simpa [hshift] using htri

set_option maxHeartbeats 50000 in
/-- The cutoff inequality for a fixed width `0 < σ < 1`, with explicit error terms. Given a
lower bound `σ/32` on the cube denominator `𝔼_p[φ_σ(S)]`, a bound `En` on the cube-versus-Gaussian
difference of the numerators `𝔼[ψ(f) · φ_σ(S)]`, and a bound `Ed` on the difference of the
denominators, the slice average of `ψ ∘ f` differs from its `𝒢_p` Gaussian value by at most the
slice-mixture error (from `abs_cutoff_ratio_sub_sliceAvg_le_triBump_harmonicExtensionBool_noExtra`)
plus `(En + |gaussVal| · Ed) / (σ/32)`. The bound is explicit (no `O_p`); the choice of `σ` and
the discharge of the hypotheses are done separately. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1)
    -- cube-side denominator lower bound
    (hden_lb : (σ / 32 : ℝ) ≤ cubeMeanP n p (fun x => triBump σ (StandardizedWeight.SBool n r p x)))
    -- explicit cube-vs-Gaussian numerator bound
    (En : ℝ)
    (hnum :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (StandardizedWeight.SBool n r p x))|
        ≤ En)
    -- explicit cube-vs-Gaussian denominator bound
    (Ed : ℝ)
    (hden :
      |cubeMeanP n p (fun x => triBump σ (StandardizedWeight.SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ Ed) :
    let sliceVal : ℝ :=
      sliceAvgBool n r (fun x : Fin n → Bool => ψ (harmonicExtensionBool (n := n) (r := r) f x))
    let gaussVal : ℝ :=
      gaussianMeanP n p (fun x : Fin n → ℝ => ψ (harmonicExtension (n := n) (r := r) f x))
    -- final explicit bound (mixing + numerator + denominator errors)
    |gaussVal - sliceVal| ≤
        (σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))))) +
          (En + |gaussVal| * Ed) / (σ / 32) := by
  intro sliceVal gaussVal
  classical
  let cubeNum : ℝ :=
    cubeMeanP n p (fun x : Fin n → Bool =>
      ψ (harmonicExtensionBool (n := n) (r := r) f x) *
        triBump σ (StandardizedWeight.SBool n r p x))
  let cubeDen : ℝ :=
    cubeMeanP n p (fun x : Fin n → Bool => triBump σ (StandardizedWeight.SBool n r p x))
  -- denominator is positive, hence nonzero
  have hden_pos : 0 < cubeDen := lt_of_lt_of_le (by positivity : (0 : ℝ) < σ / 32) hden_lb
  have hden_ne : cubeDen ≠ 0 := ne_of_gt hden_pos

  -- 1) slice vs cube ratio (similar-slices cutoff-mixture ratio bound)
  have hratio :
      |(cubeNum / cubeDen) - sliceVal| ≤
        σ * StandardizedWeight.s n p *
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
    -- This is the cutoff ratio bound of `Invariance.FKMW.Cutoff.RatioBound`.
    simpa [cubeNum, cubeDen, sliceVal] using
      (Invariance.FKMW.abs_cutoff_ratio_sub_sliceAvg_le_triBump_harmonicExtensionBool_noExtra
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ_lip)
        (hVar := hVar)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one))

  -- 2) cube ratio vs Gaussian value: use factorization + numerator/denominator errors
  let gaussDen : ℝ := Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
  let gaussNum : ℝ := Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
          triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))

  have hfact : gaussNum = gaussVal * gaussDen := by
    -- from the earlier factorization lemma in `gaussianMeanP` convention
    simpa [gaussNum, gaussDen, gaussVal, mul_assoc] using
      (gaussianMean_prod_triBump_sum_div_sqrt_eq_mul_gaussianMeanP_mul_gaussianMean
        (n := n) (r := r) (f := f) (p := p) (σ := σ) (ψ := ψ)
        (hψ := hψ_lip.continuous.measurable))

  have hcubeNum_gaussNum : |gaussNum - cubeNum| ≤ En := by
    -- `hnum` is already stated in terms of the same two expectations.
    simpa [gaussNum, cubeNum] using hnum

  have hcubeDen_gaussDen : |cubeDen - gaussDen| ≤ Ed := by
    simpa [gaussDen, cubeDen] using hden

  have hratio_gauss :
      |(cubeNum / cubeDen) - gaussVal| ≤ (En + |gaussVal| * Ed) / (σ / 32) := by
    -- Control `|cubeNum - gaussVal*cubeDen|` by splitting through `gaussNum` and `gaussDen`.
    have hmul :
        |cubeNum - gaussVal * cubeDen| ≤ En + |gaussVal| * Ed := by
      have hcubeNum_gaussNum' : |cubeNum - gaussNum| ≤ En := by
        simpa [abs_sub_comm] using hcubeNum_gaussNum
      calc
        |cubeNum - gaussVal * cubeDen|
            = |(cubeNum - gaussNum) + (gaussNum - gaussVal * cubeDen)| := by ring_nf
        _ ≤ |cubeNum - gaussNum| + |gaussNum - gaussVal * cubeDen| := abs_add_le _ _
        _ ≤ En + |gaussNum - gaussVal * cubeDen| := by
              exact add_le_add hcubeNum_gaussNum' le_rfl
        _ = En + |gaussVal * gaussDen - gaussVal * cubeDen| := by
              simp [hfact, gaussNum, sub_eq_add_neg, add_comm]
        _ = En + |gaussVal| * |gaussDen - cubeDen| := by
              have habs :
                  |gaussVal * gaussDen - gaussVal * cubeDen| = |gaussVal| * |gaussDen - cubeDen| := by
                calc
                  |gaussVal * gaussDen - gaussVal * cubeDen|
                      = |gaussVal * (gaussDen - cubeDen)| := by
                            congr 1
                            ring
                  _ = |gaussVal| * |gaussDen - cubeDen| := by simp [abs_mul]
              simp [habs]
        _ ≤ En + |gaussVal| * Ed := by
              gcongr
              simpa [abs_sub_comm] using hcubeDen_gaussDen
    -- Divide by the positive denominator lower bound.
    have hden_lb' : (σ / 32 : ℝ) ≤ cubeDen := by simpa [cubeDen] using hden_lb
    have hpos : 0 < (σ / 32 : ℝ) := by positivity
    have hdiv : |cubeNum / cubeDen - gaussVal| ≤ (En + |gaussVal| * Ed) / cubeDen := by
      -- rewrite `cubeNum / cubeDen - gaussVal = (cubeNum - gaussVal * cubeDen) / cubeDen`
      have : cubeNum / cubeDen - gaussVal = (cubeNum - gaussVal * cubeDen) / cubeDen := by
        field_simp [hden_ne]
      -- bound using `|x / b| = |x| / |b|` and `cubeDen ≥ σ/32`
      have hbabs : |cubeDen| = cubeDen := abs_of_pos hden_pos
      calc
        |cubeNum / cubeDen - gaussVal|
            = |(cubeNum - gaussVal * cubeDen) / cubeDen| := by simp [this]
        _ = |cubeNum - gaussVal * cubeDen| / |cubeDen| := by simp [abs_div]
        _ = |cubeNum - gaussVal * cubeDen| / cubeDen := by simp [hbabs]
        _ ≤ (En + |gaussVal| * Ed) / cubeDen := by
              gcongr
    have hdiv' : (En + |gaussVal| * Ed) / cubeDen ≤ (En + |gaussVal| * Ed) / (σ / 32) := by
      have hnonneg : 0 ≤ En + |gaussVal| * Ed := by
        have hEn : 0 ≤ En := le_trans (abs_nonneg _) hcubeNum_gaussNum
        have hEd_nonneg : 0 ≤ Ed := le_trans (abs_nonneg _) hcubeDen_gaussDen
        exact add_nonneg hEn (mul_nonneg (abs_nonneg _) hEd_nonneg)
      exact div_le_div_of_nonneg_left hnonneg hpos hden_lb'
    exact le_trans hdiv (by simpa using hdiv')

  -- 3) Combine by triangle inequality.
  have htri :
      |gaussVal - sliceVal| ≤
        |gaussVal - (cubeNum / cubeDen)| + |(cubeNum / cubeDen) - sliceVal| := by
    simpa using (abs_sub_le gaussVal (cubeNum / cubeDen) sliceVal)
  have h1 : |gaussVal - (cubeNum / cubeDen)| ≤ (En + |gaussVal| * Ed) / (σ / 32) := by
    simpa [abs_sub_comm] using hratio_gauss
  have h2 : |(cubeNum / cubeDen) - sliceVal| ≤
        σ * StandardizedWeight.s n p *
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := hratio
  refine le_trans htri ?_
  simpa [add_assoc, add_left_comm, add_comm] using add_le_add h1 h2
