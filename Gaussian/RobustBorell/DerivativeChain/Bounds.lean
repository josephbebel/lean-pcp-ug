import Gaussian.Perimeter.Coarea.LayerCake
import Gaussian.RobustBorell.Base.Constants
import Gaussian.RobustBorell.Base.ScaleSplitFacts
import Gaussian.RobustBorell.Poincare.ToSmoothedHalfspace
import Gaussian.RobustBorell.NearOpt.SmoothedHalfspace
import Gaussian.RobustBorell.NearOpt.PerLevel
import Gaussian.RobustBorell.NearOpt.Genuine
import Gaussian.RobustBorell.NearOpt.GMT
import Gaussian.RobustBorell.NearOpt.Endpoints
import Gaussian.RobustBorell.Slope.Statements
import Gaussian.RobustBorell.Base.SymmDiffBound
import Gaussian.RobustBorell.Base.L1Triangle

/-!
# Robust Borell for one function: analytic assembly

This file connects regularization, time synchronization, and the Poincare/Hermite
estimates to Gaussian `L¹` approximation by affine-CDF models.

The end-to-end theorem uses the Route 2 epigraph development in
`Gaussian/Borell/RobustOneFunc/EpigraphRoute/`. The separate Route 1 Section 6
assembly is incomplete; its missing analytic steps are tracked in `borelltodo.md`.
-/

namespace Gaussian

open RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-!
## Section 6 decomposition (borell.tex)

The estimates below bound the errors introduced by regularization, affine approximation,
and slope normalization before combining them by the Gaussian `L¹` triangle inequality.
-/

/-! ## Basic `L¹` bookkeeping -/

/-- Triangle inequality for `gaussianL1Distance'` for bounded `[0,1]`-valued functions. -/
lemma gaussianL1Distance'_triangle_of_range01_chain
    (n : ℕ) (f g h : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    gaussianL1Distance' n f h ≤ gaussianL1Distance' n f g + gaussianL1Distance' n g h := by
  exact gaussianL1Distance'_triangle_of_range01 (n := n) f g h hf_meas hg_meas hh_meas hf hg hh

/-! ## Step 1: Correlation reduction (`prop:change-rho`) -/

/--
**Correlation reduction interface** (`prop:change-rho`, borell.tex line ~2464).

The current lemma supplies only the existential witness `θ = ρ`, `δ' = δ`.  It therefore
establishes the stated near-optimality conclusion without a strict correlation reduction.  The
paper's genuine `θ = ρ^k` or `θ = cos(k * arccos ρ)` step and its deficit subadditivity remain
outside this lemma.
-/
lemma change_rho_subadditivity
    (f : (Fin n → ℝ) → ℝ)
    (_hf_meas : Measurable f)
    (_hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (μ : ℝ) (_hμ : 0 < μ ∧ μ < 1)
    (_h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    ∃ (θ : ℝ) (δ' : ℝ),
      (0 < θ ∧ θ < 1) ∧
      δ' ≤ 10 * δ ∧
      gaussianNoiseStabilityJ' n θ f f ≥ borellJ μ μ θ - δ' := by
  -- The proof uses θ = ρ and δ' = δ; no strict reduction or deficit subadditivity is proved here.
  use ρ, δ
  refine ⟨hρ, ?_, h_near_opt⟩
  linarith

/-! ## Step 2: “Large t” / derivative lower bound step (`prop:1-func-holder`) -/

/--
**Derivative lower bound interface** (`prop:1-func-holder`, borell.tex line ~2153).

This is an interface lemma: assuming we have moved to a convenient correlation `θ` (Step 1),
and assuming `f` has the regularity hypotheses (uniform interior + `C³` + growth), we can
extract a time `t` and a quantitative estimate on the derivative of the stability path.

The conclusion is conditional on continuity and differentiability of the stability path, an upper
bound at time `1`, and the displayed derivative lower bound.  Under these assumptions,
`derivative_lower_bound_chain_section6` supplies an interior time and a small correlated
gradient-difference moment.
-/
lemma derivative_lower_bound_chain
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (μ : ℝ) (hμ : 0 < μ ∧ μ < 1)
    (θ : ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n θ f f ≥ borellJ μ μ θ - δ)
    -- Regularity hypotheses needed to apply the mean value theorem and the derivative lower bound.
    (h_cont01 : ContinuousOn (fun s => R_t s f f θ) (Set.Icc (0 : ℝ) 1))
    (h_diff01 : DifferentiableOn ℝ (fun s => R_t s f f θ) (Set.Ioo (0 : ℝ) 1))
    -- Upper bound at time `1` (from functional Borell / monotonicity + limit).
    (hR1_le : R_t 1 f f θ ≤ borellJ μ μ θ)
    -- A one-function derivative lower bound in the shape needed for the chain, with fixed `r` and `K`.
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (K : ℝ → ℝ)
    (hK_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < K t)
    (h_deriv_lower :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        K t *
            (gaussianExpectation (n := n) θ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
          deriv (fun s => R_t s f f θ) t) :
    ∃ (t : ℝ), 0 < t ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      -- Quantitative "energy" output intended to feed Step 3:
      -- a small correlated gradient-difference moment for `v_t = Φ⁻¹ ∘ P_t f`.
      ∃ C : ℝ, 0 < C ∧
        gaussianExpectation (n := n) θ (fun x y =>
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r) ≤
          C * δ := by
  -- This is the Section 6 "MVT + derivative-chain algebra" package.
  simpa using
    (Gaussian.RobustBorell.derivative_lower_bound_chain_section6 (n := n)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (μ := μ) (hμ := hμ)
      (ρ := θ) (δ := δ) (hδ := hδ)
      (h_cont01 := h_cont01) (h_diff01 := h_diff01) (hR1_le := hR1_le)
      (r := r) (hr0 := hr0) (hr1 := hr1) (K := K) (hK_pos := hK_pos) (h_deriv_lower := h_deriv_lower)
      (h_near_opt := h_near_opt))

/-! ## Step 3: Poincaré/Hermite → linear approximation -/

/--
**Poincaré/Hermite to linear approximation** (`lem:2-funcs-poincare` + Hermite Parseval).

Given an “energy” bound coming out of Step 2 (typically on `‖∇(Φ⁻¹∘P_t f) - a‖₂`), deduce that
`P_t f` is close in `L²` to a degree-1 Hermite polynomial (linear function of `x`), hence close
to an appropriate halfspace after pushing through `Φ`.

The theorem assumes the required `VtHermiteAffineData`, correlated gradient-energy bound, and
expected-gradient normalization.  It then applies the proved Poincaré/Hermite estimate to obtain
an `L²` approximation by a smoothed halfspace.
-/
lemma poincare_to_linearApprox
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvtData : VtHermiteAffineData n t f)
    (η : ℝ)
    (hgrad :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤ η)
    (hEG_norm : (∑ i : Fin n, (expectedGradient (n := n) (v_t t f) i) ^ 2) = (k_t t) ^ 2) :
    ∃ (a : Fin n → ℝ) (b : ℝ),
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
  simpa using
    (poincare_to_smoothedHalfspace_of_expectedGradient_norm (n := n) (f := f) (t := t) ht
      hPt_interior (ρ := ρ) hρ hvtData (η := η) hgrad
      hEG_norm)

/-!
### Poincaré/Hermite → affine/CDF approximation

This is the part of `poincare_to_linearApprox` that does **not** involve identifying the affine
parameterization with an OU-smoothed halfspace (which requires additional normalization input).

It is proved in `UST/Gaussian/Borell/RobustOneFunc/PoincareAffineApprox.lean` and exposed via
`Gaussian.Borell.RobustOneFunc.Base.Bridges`.
-/

/-! ## Step 4: From linear approximation to a halfspace -/

/--
**Linear approximation → halfspace**.

This turns a statement like “`P_t f` is close to a function of the form `Φ(⟨a,x⟩-b)`” into
an `L¹` bound to an actual halfspace indicator (or to `gaussianHalfspaceIndicator'`).

In the paper this is where one shows the best comparison object is a halfspace with the same
Gaussian mean, and one uses monotonicity of `Φ`/quantiles.

The present lemma uses the range and measurability hypotheses to apply the Gaussian
`L¹`-to-`L²` comparison.  It converts the supplied `L²` bound to the stated `L¹` bound for the
same halfspace; choosing a mean-matched threshold and identifying the OU-smoothed halfspace are
separate normalization steps.
-/
lemma linearApprox_to_halfspace
    (_t : ℝ) (_ht : 0 < _t)
    (a : Fin n → ℝ) (b : ℝ)
    (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (η : ℝ) (_hη : 0 ≤ η)
    (hclose : gaussianL2Distance' n g (gaussianHalfspaceIndicator' n a b) ≤ η) :
    gaussianL1Distance' n g (gaussianHalfspaceIndicator' n a b) ≤ η := by
  let h := gaussianHalfspaceIndicator' n a b
  suffices h_l1_le_l2 : gaussianL1Distance' n g h ≤ gaussianL2Distance' n g h by
    exact le_trans h_l1_le_l2 hclose
  have hh_range : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := by
    intro x
    by_cases hx : b ≤ ∑ i : Fin n, a i * x i <;> simp [gaussianHalfspaceIndicator', h, hx]
  have hh_meas : Measurable h := by
    have hsum : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i :=
      Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_const.mul (measurable_pi_apply i))
    have hset : MeasurableSet {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} := by
      simpa using (measurableSet_le measurable_const hsum)
    have h_ind :
        Measurable (Set.indicator {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}
          (fun _x : Fin n → ℝ => (1 : ℝ))) :=
      measurable_const.indicator hset
    exact h_ind
  exact gaussianL1Distance'_le_gaussianL2Distance'_of_range01
    (n := n) g h hg_range hh_range hg_meas hh_meas

/-! ## Step 5: Time reversal / synchronization transfer back to `f` -/

/--
**Time reversal wrapper**: once `P_t f` is close to a halfspace at the same time `t`,
transfer this to `f` itself using `prop:time-rev` and `prop:small-s`.

The conclusion is conditional on integrability of the symmetric-difference profile and its
pointwise bound on `Set.Ioc 0 1`.  Under these inputs, the imported time-reversal estimate
produces the stated `L¹` bound for `f` and the halfspace indicator.
-/
lemma time_reversal_finish
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : ℝ)
    (a : Fin n → ℝ) (b : ℝ)
    (η : ℝ)
    (h_integrable :
      MeasureTheory.IntegrableOn
        (fun u : ℝ =>
          gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) {x | ∑ i : Fin n, a i * x i ≥ b}))
        (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume)
    (h_symmDiff_bound :
      ∃ C0 : ℝ, 0 < C0 ∧
        ∀ u ∈ Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
            C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η)) :
    ∃ C : ℝ, 0 < C ∧
      gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
        C * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := h_symmDiff_bound
  refine ⟨C0, hC0_pos, ?_⟩

  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB_meas : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

  have h_ind_eq : gaussianHalfspaceIndicator' n a b = gaussianIndicator B := by
    funext x
    simp [gaussianHalfspaceIndicator', gaussianIndicator, setIndicator', B]

  -- Layer-cake identity reduces the goal to an integral over `u`.
  have h_layer :
      gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) =
        ∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) := by
    simpa [h_ind_eq, B] using
      (Gaussian.gaussianL1Distance'_eq_integral_superlevel_symmDiff_indicator (n := n)
        (f := f) (B := B) hf_meas hf_range hB_meas)

  -- Integrate the assumed uniform bound and use that `volume (Ioc 0 1) = 1`.
  have h_int :
      (∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) ≤
        C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
    have hle :
        (∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) ≤
          ∫ _u in Set.Ioc (0 : ℝ) 1,
            (C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) : ℝ) := by
      -- Apply monotonicity under set integrals (requires integrability on the set).
      have hg_int :
          MeasureTheory.IntegrableOn
            (fun _u : ℝ =>
              (C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) : ℝ))
            (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume := by
        simpa using
          (MeasureTheory.integrableOn_const (μ := MeasureTheory.volume) (s := Set.Ioc (0 : ℝ) 1)
            (C := (C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) : ℝ)) (by simp))
      refine MeasureTheory.setIntegral_mono_on
        (μ := MeasureTheory.volume) (s := Set.Ioc (0 : ℝ) 1)
        (f := fun u : ℝ => gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B))
        (g := fun _u : ℝ =>
          (C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) : ℝ))
        (hf := h_integrable) (hg := hg_int)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1)) ?_
      intro u hu
      simpa [B] using hC0 u hu
    -- Evaluate the RHS integral as the constant times the measure of the interval, which is `1`.
    have hconst :
        (∫ _u in Set.Ioc (0 : ℝ) 1,
          (C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η))) =
            C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
      simp
    exact le_trans hle (by simp)

  -- Finish.
  simpa [h_layer] using h_int

lemma time_reversal_finish_of_perlevel_l1Dist
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : ℝ) (ht : 0 < t)
    (a : Fin n → ℝ) (b : ℝ)
    (η : ℝ)
    (h_integrable :
      MeasureTheory.IntegrableOn
        (fun u : ℝ =>
          gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) {x | ∑ i : Fin n, a i * x i ≥ b}))
        (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume)
    (hδ :
      ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        l1Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
        C * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB : IsHalfspace B := by
    refine ⟨a, b, ?_⟩
    rfl
  have h_symmDiff_bound :=
    superlevel_symmDiff_bound_of_perlevel_l1Dist
      (f := f) (hf_meas := hf_meas) (B := B) hB (t := t) ht (η := η) hδ
  simpa [B] using
    (time_reversal_finish (n := n) (f := f) hf_meas hf_range t a b η h_integrable h_symmDiff_bound)

/-! ## Step 5 (integrated version): use `TimeReversalIntegrated.lean` -/

/-!
Constant-management lemmas (moved):

* `Gaussian.RobustBorell.max_eta_Dsqrt_le_mul_sqrt`
* `Gaussian.RobustBorell.sqrt_eta_le_of_deficit`

are now in `UST/Gaussian/Borell/RobustOneFunc/ChainConstants.lean`.
-/
/-! ## The main missing analytic link (Section 6, borell.tex) -/

/-!
**Analytic robust step for regular inputs** (Section 6 of `borell.tex`).

This is the “hard core” of `thm:1-func-robustness`: assume `f` already satisfies the
uniform-interior + `C³` + polynomial growth hypotheses required by the derivative machinery.
Then near-optimality for the `J`-functional implies `f` is `L¹`-close to a halfspace.

The complete regular-input chain remains conditional on the paper's correlation-reduction,
derivative, and integrated symmetric-difference estimates.  The genuine Section 6 theorem below
accepts the sharp symmetric-difference profile explicitly and then performs the remaining
time-reversal and exponent arithmetic.
-/
/-!
## Genuine Section 6 chain (paper-aligned, scaled-`D0`)

This lemma is the “same” final target as `robust_gaussian_stability_1_func_regular`, but it
consumes the full Section 6 regularity hypotheses and uses the genuine scaled-`D0` chain via
`regular_near_opt_to_time_reversal_input_genuine_sharp`.

Note: the proof uses the **sharp** Section 6 time-reversal input
`regular_near_opt_to_time_reversal_input_genuine_sharp`, which takes the paper-sharp integrated
symmetric-difference estimate as an explicit hypothesis (`hsymm_sharp`). Lemmas further down in
this file derive `hsymm_sharp` from progressively more concrete GMT/coarea inputs.
-/

/-- Shared sharp Section 6 symmetric-difference profile used by the genuine Route 1 chain. -/
def Section6SharpProfile
    (f : (Fin n → ℝ) → ℝ) (ρ δ r : ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) *
            ((δ / section6_K_paperMoment (n := n) ρ f t r) ^ r)))) ^ 2

/-- Convert an `η²`-bound into the sharp profile consumed by the genuine Section 6 theorem. -/
lemma section6SharpProfile_of_etaSqBound
    (f : (Fin n → ℝ) → ℝ) (ρ δ r : ℝ)
    (hbound :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (∫ u in Set.Ioc (0 : ℝ) 1,
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
          (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpProfile (n := n) f ρ δ r := by
  intro t ht a b
  simpa [Section6SharpProfile, section6Eta] using hbound t ht a b

lemma gaussianL1Distance'_quarter_of_max_bound
    (f g : (Fin n → ℝ) → ℝ)
    (C ρ δ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 < δ)
    (hs : δ / (1 - ρ).sqrt ≤ 1)
    (hmain :
      gaussianL1Distance' n f g ≤
        C * max ((δ / (1 - ρ).sqrt) ^ (1 / 2 : ℝ)) ((δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ))) :
    gaussianL1Distance' n f g ≤ C * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
  have hs0 : 0 ≤ δ / (1 - ρ).sqrt := by
    have h1mρ : 0 < 1 - ρ := by linarith [hρ.2]
    have hsqrt : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 h1mρ
    exact div_nonneg hδ.le hsqrt.le
  have hpow_le :
      (δ / (1 - ρ).sqrt) ^ ((2 : ℝ)⁻¹) ≤ (δ / (1 - ρ).sqrt) ^ ((4 : ℝ)⁻¹) := by
    have hz : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) := by norm_num
    have hzy : ((4 : ℝ)⁻¹) ≤ ((2 : ℝ)⁻¹) := by norm_num
    exact Real.rpow_le_rpow_of_exponent_ge' hs0 hs hz hzy
  have hmax_eq :
      max ((δ / (1 - ρ).sqrt) ^ ((2 : ℝ)⁻¹)) ((δ / (1 - ρ).sqrt) ^ ((4 : ℝ)⁻¹)) =
        (δ / (1 - ρ).sqrt) ^ ((4 : ℝ)⁻¹) := by
    simp [max_eq_right hpow_le]
  simpa [one_div] using (show
    gaussianL1Distance' n f g ≤
      C * (δ / (1 - ρ).sqrt) ^ ((4 : ℝ)⁻¹) from by
        simpa [hmax_eq] using hmain)

lemma robust_gaussian_stability_1_func_regular_genuine
    (S : Section6Context n)
    (hsymm_sharp : Section6SharpProfile (n := n) S.F.f S.ρ S.δ S.r) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * max ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 2 : ℝ)) ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  classical
  let F := S.F
  let ρ := S.ρ
  let δ := S.δ
  let r := S.r
  have hρ : 0 < ρ ∧ ρ < 1 := by simpa [ρ] using S.hρ
  have hδ : 0 < δ := by simpa [δ] using S.hδ
  -- Step A: genuine Section 6 time-reversal input.
  obtain ⟨t, a, b, η, ht, hη0, hη_deficit, hδ1_meas, hδ2_meas, hδ2_int⟩ :=
    regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
      (S := S)
      (hsymm_sharp := hsymm_sharp)

  -- Step B: time reversal (integrated).
  obtain ⟨C0, hC0, hclose⟩ :=
    time_reversal_finish_of_integral_perlevel_l2Dist (n := n)
      (f := F.f) F.measurable F.range01 a b t ht η hδ1_meas hδ2_meas hδ2_int

  -- Step C: exponent arithmetic using `η ≤ K * (δ / √(1-ρ))^(1/2)`.
  rcases hη_deficit with ⟨K, hK0, hη_le⟩

  set s : ℝ := δ / (1 - ρ).sqrt
  have hs0 : 0 ≤ s := by
    have h1mρ : 0 < 1 - ρ := by linarith [hρ.2]
    have hsqrt : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 h1mρ
    exact div_nonneg hδ.le hsqrt.le

  -- `sqrt η ≤ sqrt K * s^(1/4)`.
  have hsqrtη_le : Real.sqrt η ≤ Real.sqrt K * s ^ (1 / 4 : ℝ) := by
    have hη_le' : η ≤ K * s ^ ((2 : ℝ)⁻¹) := by
      simpa [s, one_div] using hη_le
    have hsqrt_le : Real.sqrt η ≤ Real.sqrt (K * s ^ ((2 : ℝ)⁻¹)) :=
      Real.sqrt_le_sqrt hη_le'
    -- Rewrite `sqrt (K * s^(1/2))` as `sqrt K * s^(1/4)`.
    have hs_pow : 0 ≤ s ^ ((2 : ℝ)⁻¹) := Real.rpow_nonneg hs0 _
    have hK : 0 ≤ K := hK0.le
    have hsqrt_mul :
        Real.sqrt (K * s ^ ((2 : ℝ)⁻¹)) = Real.sqrt K * s ^ ((4 : ℝ)⁻¹) := by
      have hsqrt_rpow : Real.sqrt (s ^ ((2 : ℝ)⁻¹)) = s ^ ((4 : ℝ)⁻¹) := by
        have hmul : (s ^ ((2 : ℝ)⁻¹)) ^ ((2 : ℝ)⁻¹) = s ^ ((4 : ℝ)⁻¹) := by
          have h := (Real.rpow_mul hs0 ((2 : ℝ)⁻¹) ((2 : ℝ)⁻¹)).symm
          have : (((2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹)) = ((4 : ℝ)⁻¹) := by norm_num
          simpa [this] using h
        simp [Real.sqrt_eq_rpow, hmul]
      calc
        Real.sqrt (K * s ^ ((2 : ℝ)⁻¹))
            = Real.sqrt K * Real.sqrt (s ^ ((2 : ℝ)⁻¹)) := by
                simpa [mul_assoc] using (Real.sqrt_mul hK (s ^ ((2 : ℝ)⁻¹)))
        _ = Real.sqrt K * s ^ ((4 : ℝ)⁻¹) := by rw [hsqrt_rpow]
    -- restore the original `1/4` formatting
    have hsqrt_le' : Real.sqrt η ≤ Real.sqrt K * s ^ ((4 : ℝ)⁻¹) := by
      simpa [hsqrt_mul] using hsqrt_le
    simpa [one_div] using hsqrt_le'

  set E : ℝ := (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4)
  have hE0 : 0 ≤ E := by
    have hExp : 0 ≤ Real.exp (2 * t) - 1 := by
      have : 1 ≤ Real.exp (2 * t) := by
        have : 0 ≤ 2 * t := by nlinarith [ht.le]
        simpa using (one_le_exp_iff.2 this)
      linarith
    exact Real.rpow_nonneg hExp _

  have hmaxη :
      max η (E * Real.sqrt η) ≤
        max (K * s ^ (1 / 2 : ℝ)) (E * (Real.sqrt K * s ^ (1 / 4 : ℝ))) := by
    refine max_le_max ?_ ?_
    · exact (by simpa [s] using hη_le)
    · exact mul_le_mul_of_nonneg_left hsqrtη_le hE0

  have hmaxη' :
      max (K * s ^ (1 / 2 : ℝ)) (E * (Real.sqrt K * s ^ (1 / 4 : ℝ))) ≤
        max K (E * Real.sqrt K) * max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) := by
    -- first component
    have h1 :
        K * s ^ (1 / 2 : ℝ) ≤
          max K (E * Real.sqrt K) * max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) := by
      have hK_le : K ≤ max K (E * Real.sqrt K) := le_max_left _ _
      have hs_le : s ^ (1 / 2 : ℝ) ≤ max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) := le_max_left _ _
      exact mul_le_mul hK_le hs_le (by positivity) (by positivity)
    -- second component
    have h2 :
        E * (Real.sqrt K * s ^ (1 / 4 : ℝ)) ≤
          max K (E * Real.sqrt K) * max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) := by
      have hE_le : E * Real.sqrt K ≤ max K (E * Real.sqrt K) := le_max_right _ _
      have hs_le : s ^ (1 / 4 : ℝ) ≤ max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) := le_max_right _ _
      have : E * (Real.sqrt K * s ^ (1 / 4 : ℝ)) = (E * Real.sqrt K) * s ^ (1 / 4 : ℝ) := by ring
      calc
        E * (Real.sqrt K * s ^ (1 / 4 : ℝ))
            = (E * Real.sqrt K) * s ^ (1 / 4 : ℝ) := this
        _ ≤ max K (E * Real.sqrt K) * max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) := by
              exact mul_le_mul hE_le hs_le (by positivity) (by positivity)
    exact max_le_iff.2 ⟨h1, h2⟩

  refine ⟨C0 * max K (E * Real.sqrt K), mul_pos hC0 (lt_of_lt_of_le hK0 (le_max_left _ _)), a, b, ?_⟩
  have hmain :
      gaussianL1Distance' n F.f (gaussianHalfspaceIndicator' n a b) ≤
        (C0 * max K (E * Real.sqrt K)) * max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) := by
    calc
      gaussianL1Distance' n F.f (gaussianHalfspaceIndicator' n a b)
          ≤ C0 * max η (E * Real.sqrt η) := by
              simpa [E] using hclose
      _ ≤ C0 * (max K (E * Real.sqrt K) * max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ))) := by
            have hmax :
                max η (E * Real.sqrt η) ≤
                  max K (E * Real.sqrt K) * max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) :=
              le_trans hmaxη hmaxη'
            exact mul_le_mul_of_nonneg_left hmax hC0.le
      _ = (C0 * max K (E * Real.sqrt K)) * max (s ^ (1 / 2 : ℝ)) (s ^ (1 / 4 : ℝ)) := by ring
  simpa [s] using hmain

lemma robust_gaussian_stability_1_func_regular_genuine_of_etaSqBound
    (S : Section6Context n)
    (hbound :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (∫ u in Set.Ioc (0 : ℝ) 1,
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) S.F.f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
          (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * max ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 2 : ℝ)) ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  have hsymm_sharp : Section6SharpProfile (n := n) S.F.f S.ρ S.δ S.r :=
    section6SharpProfile_of_etaSqBound (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) hbound
  exact robust_gaussian_stability_1_func_regular_genuine (n := n)
    (S := S)
    (hsymm_sharp := hsymm_sharp)

end Gaussian
