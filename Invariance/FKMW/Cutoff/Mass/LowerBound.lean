import Invariance.FKMW.Cutoff.Bump
import Gaussian.CDF.LinearBound
import Gaussian.Measure.Basic
import Gaussian.Measure.Mean
import Gaussian.Isoperimetry.Euclidean.LinearFunctional
open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory

/-!
# Gaussian lower bound for the cutoff mass

A lower bound on the Gaussian cutoff mass `E[φσ(S)]` used in the cutoff argument of the proof of
the invariance theorem of Filmus–Kindler–Mossel–Wimmer.

For the triangular bump `φσ = CutoffBump.triBump σ` with `0 < σ ≤ 1`, the expectation under the
standard Gaussian is at least `σ/16` (`integral_triBump_ge_sigma_div_sixteen`), and the same holds
for the standardized sum of `n` independent standard Gaussians
(`gaussianMean_triBump_sum_div_sqrt_ge_sigma_div_sixteen`). The main input is the linear bound on
the Gaussian CDF near the origin from `Gaussian.CDF.LinearBound`. The bound is used to justify
dividing by `E[φσ(S)]`.
-/

section
open Gaussian

open CutoffBump

lemma triBump_ge_half_of_abs_le_half_sigma {σ t : ℝ} (hσ_pos : 0 < σ) (ht : |t| ≤ σ / 2) :
    (1 / 2 : ℝ) ≤ triBump σ t := by
  -- On `|t| ≤ σ/2`, we have `1 - |t|/σ ≥ 1/2`, and `triBump` is `max 0` of that quantity.
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have hmain : (1 / 2 : ℝ) ≤ 1 - |t| / σ := by
    have hdiv : |t| / σ ≤ (σ / 2) / σ := by
      exact div_le_div_of_nonneg_right ht (le_of_lt hσ_pos)
    have : (σ / 2) / σ = (1 / 2 : ℝ) := by field_simp [hσ_ne]
    have hdiv' : |t| / σ ≤ (1 / 2 : ℝ) := by simpa [this] using hdiv
    have hmain' : 1 - (1 / 2 : ℝ) ≤ 1 - |t| / σ := sub_le_sub_left hdiv' 1
    norm_num at hmain' ⊢
    exact hmain'
  -- `max 0 (1 - |t|/σ) ≥ 1/2` since the second term is ≥ 1/2.
  have : (1 / 2 : ℝ) ≤ max (0 : ℝ) (1 - |t| / σ) := by
    exact le_trans hmain (le_max_right _ _)
  simpa [triBump, hσ_ne] using this

lemma gaussianReal_real_Ioc_neg_pos_ge (a : ℝ) (ha : 0 ≤ a) (ha_le_one : a ≤ 1) :
    (a / 4 : ℝ) ≤ (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (-a) a) := by
  have hIoc :
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (-a) a) =
        stdNormalCDF a - stdNormalCDF (-a) := by
    simpa using stdNormalCDF_Ioc (-a) a (by simpa using neg_le_self ha)
  -- `stdNormalCDF a - stdNormalCDF (-a) = 2 * (1/2 - stdNormalCDF (-a))`.
  have hsymm : stdNormalCDF a = 1 - stdNormalCDF (-a) := by
    simpa using (stdNormalCDF_neg (-a))
  have hdiff :
      stdNormalCDF a - stdNormalCDF (-a) = 2 * (1 / 2 - stdNormalCDF (-a)) := by
    rw [hsymm]
    ring
  have hgap : (a / 8 : ℝ) ≤ (1 / 2 - stdNormalCDF (-a)) := by
    -- Use the explicit linear CDF gap bound with constant 1/8 on `[0,1]`.
    have := stdNormalCDF_gap_ge_min_div_eight a ha
    have hmin : min a 1 = a := by
      simp [min_eq_left ha_le_one]
    simpa [hmin, div_eq_mul_inv] using this
  -- `μ(Ioc (-a) a) = 2 * gap ≥ 2 * (a/8) = a/4`.
  calc
    (a / 4 : ℝ)
        = 2 * (a / 8) := by ring
    _ ≤ 2 * (1 / 2 - stdNormalCDF (-a)) := by
        gcongr
    _ = stdNormalCDF a - stdNormalCDF (-a) := by
        symm
        exact hdiff
    _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (-a) a) := by
        simp [hIoc]

/-- Explicit Gaussian lower bound: for `0 < σ ≤ 1`,
`E_{N(0,1)}[triBump σ] ≥ σ/16`. -/
lemma integral_triBump_ge_sigma_div_sixteen (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (σ / 16 : ℝ) ≤ ∫ t : ℝ, triBump σ t ∂(ProbabilityTheory.gaussianReal 0 1) := by
  -- Restrict to `|t| ≤ σ/2`, where `triBump σ t ≥ 1/2`.
  set A : Set ℝ := Set.Ioc (-(σ / 2)) (σ / 2)
  have hA_meas : MeasurableSet A := by
    simp [A]
  have hμA_finite : (ProbabilityTheory.gaussianReal 0 1) A ≠ ⊤ := by
    exact measure_ne_top _ _
  have h_int : Integrable (fun t : ℝ => triBump σ t) (ProbabilityTheory.gaussianReal 0 1) := by
    -- Bound by the integrable constant function `1`.
    have h1 : Integrable (fun _t : ℝ => (1 : ℝ)) (ProbabilityTheory.gaussianReal 0 1) := by
      simp
    refine Integrable.mono' h1 ?_ ?_
    · -- measurability
      exact (CutoffBump.lipschitzWith_triBump σ).continuous.aestronglyMeasurable
    · -- bound
      refine (Filter.Eventually.of_forall ?_)
      intro t
      simpa [Real.norm_eq_abs] using (CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos t)
  have h_intA : IntegrableOn (fun t : ℝ => triBump σ t) A (ProbabilityTheory.gaussianReal 0 1) :=
    h_int.integrableOn
  have h_set :
      (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal 0 1).real A
        ≤ ∫ t in A, triBump σ t ∂(ProbabilityTheory.gaussianReal 0 1) := by
    -- `triBump σ t ≥ 1/2` on `A`.
    have hpoint : ∀ t ∈ A, (1 / 2 : ℝ) ≤ triBump σ t := by
      intro t ht
      have ht_abs : |t| ≤ σ / 2 := by
        have ht1 : -(σ / 2) < t := ht.1
        have ht2 : t ≤ σ / 2 := ht.2
        exact abs_le.2 ⟨by simpa using le_of_lt ht1, ht2⟩
      exact triBump_ge_half_of_abs_le_half_sigma (σ := σ) hσ_pos ht_abs
    have := MeasureTheory.setIntegral_ge_of_const_le_real
      (μ := ProbabilityTheory.gaussianReal 0 1) (s := A) (f := fun t : ℝ => triBump σ t)
      (c := (1 / 2 : ℝ)) hA_meas hμA_finite hpoint h_intA
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hnonneg : 0 ≤ᵐ[(ProbabilityTheory.gaussianReal 0 1)] fun t : ℝ => triBump σ t := by
    refine (Filter.Eventually.of_forall ?_)
    intro t
    exact CutoffBump.triBump_nonneg σ t
  -- `∫_A triBump ≤ ∫ triBump` by monotonicity in the measure (restrict ≤ original).
  have hmono :
      (∫ t in A, triBump σ t ∂(ProbabilityTheory.gaussianReal 0 1))
        ≤ ∫ t : ℝ, triBump σ t ∂(ProbabilityTheory.gaussianReal 0 1) := by
    -- `μ.restrict A ≤ μ`, and `triBump` is nonnegative.
    -- Note: `integral_mono_measure` expects the `ae`-nonneg hypothesis w.r.t. the *larger* measure.
    simpa using
      (MeasureTheory.integral_mono_measure (μ := (ProbabilityTheory.gaussianReal 0 1).restrict A)
        (ν := ProbabilityTheory.gaussianReal 0 1) (hle := Measure.restrict_le_self)
        (hf := hnonneg) (hfi := h_int))
  -- Lower bound the interval mass `μ.real A` linearly in `σ`.
  have hmass :
      (σ / 8 : ℝ) ≤ (ProbabilityTheory.gaussianReal 0 1).real A := by
    -- Apply the explicit bound with `a = σ/2 ≤ 1`.
    have ha_nonneg : 0 ≤ σ / 2 := by positivity
    have ha_le_one : σ / 2 ≤ 1 := by
      have hhalf : σ / 2 ≤ (1 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hσ_le_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      exact le_trans hhalf (by norm_num)
    have := gaussianReal_real_Ioc_neg_pos_ge (a := σ / 2) ha_nonneg ha_le_one
    have hscale : (σ / 2) / 4 = (σ / 8 : ℝ) := by ring
    simpa [A, hscale] using this
  -- Combine: `E[triBump] ≥ (1/2) * μ(A) ≥ (1/2) * (σ/8) = σ/16`.
  have :
      (σ / 16 : ℝ)
        ≤ (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal 0 1).real A := by
    have hmul :=
      mul_le_mul_of_nonneg_left hmass (by positivity : (0 : ℝ) ≤ 1 / 2)
    calc
      (σ / 16 : ℝ) = (1 / 2 : ℝ) * (σ / 8) := by ring
      _ ≤ (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal 0 1).real A := hmul
  exact le_trans (le_trans this h_set) (le_trans hmono (le_rfl))

/-- The `n`-dimensional form of `integral_triBump_ge_sigma_div_sixteen`: for `0 < σ ≤ 1`, the
Gaussian expectation of `triBump σ ((∑ i, z i)/√n)` is at least `σ/16`, since
`(1/√n) ∑ᵢ Zᵢ` is exactly `N(0,1)` for i.i.d. standard Gaussians `Zᵢ`. -/
lemma gaussianMean_triBump_sum_div_sqrt_ge_sigma_div_sixteen (n : ℕ) (hn_pos : 0 < n)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (σ / 16 : ℝ) ≤ Gaussian.gaussianMean n (fun z : Fin n → ℝ => triBump σ ((∑ i, z i) / Real.sqrt n)) := by
  classical
  -- Work with the pushforward of `γⁿ` along the unit linear functional `v = (1/√n, ..., 1/√n)`.
  let v : Fin n → ℝ := fun _i => (Real.sqrt (n : ℝ))⁻¹
  let μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hv : (∑ i : Fin n, (v i) ^ 2) = 1 := by
    -- `∑ (1/√n)^2 = n * (1/(√n)^2) = 1`.
    simp [v, pow_two, Finset.card_univ]
    field_simp
    simp [pow_two]
  have hpush : Measure.map (linearFunctional (n := n) v) μn = ProbabilityTheory.gaussianReal 0 1 :=
    (gaussianPi_map_linearFunctional (n := n) v hv)
  have hmeasL : Measurable (linearFunctional (n := n) v) :=
    linearFunctional_measurable (n := n) v
  have hmeasφ : AEStronglyMeasurable (fun t : ℝ => triBump σ t) (Measure.map (linearFunctional (n := n) v) μn) :=
    (CutoffBump.lipschitzWith_triBump σ).continuous.aestronglyMeasurable
  -- Change variables along the linear functional to reduce to the 1D integral.
  have hchange :
      (∫ z : Fin n → ℝ, triBump σ ((∑ i, z i) / Real.sqrt n) ∂μn)
        = ∫ t : ℝ, triBump σ t ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have hL :
        (fun z : Fin n → ℝ => (∑ i : Fin n, z i) / Real.sqrt n)
          = fun z => linearFunctional (n := n) v z := by
      funext z
      calc
        (∑ i : Fin n, z i) / Real.sqrt n
            = (∑ i : Fin n, z i) * (Real.sqrt (n : ℝ))⁻¹ := by
                simp [div_eq_mul_inv]
        _ = (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin n, z i) := by
                ring
        _ = ∑ i : Fin n, (Real.sqrt (n : ℝ))⁻¹ * z i := by
                simpa using (Finset.mul_sum (a := (Real.sqrt (n : ℝ))⁻¹) (s := Finset.univ)
                  (f := fun i : Fin n => z i))
        _ = ∑ i : Fin n, v i * z i := by
                simp [v, mul_comm]
        _ = linearFunctional (n := n) v z := by
                simp [linearFunctional]
    have hLfun :
        (fun z : Fin n → ℝ => triBump σ ((∑ i, z i) / Real.sqrt n))
          = fun z => triBump σ (linearFunctional (n := n) v z) := by
      funext z
      simpa using congrArg (fun f => triBump σ (f z)) hL
    -- `∫ triBump d(gaussianReal) = ∫ triBump ∘ L dμn`
    have := (MeasureTheory.integral_map hmeasL.aemeasurable hmeasφ).symm
    simpa [hpush, hLfun] using this
  have h1d := integral_triBump_ge_sigma_div_sixteen σ hσ_pos hσ_le_one
  have hnd :
      (σ / 16 : ℝ) ≤ ∫ z : Fin n → ℝ, triBump σ ((∑ i, z i) / Real.sqrt n) ∂μn := by
    simpa [hchange] using h1d
  simpa [Gaussian.gaussianMean, μn] using hnd

end

end Invariance.FKMW
