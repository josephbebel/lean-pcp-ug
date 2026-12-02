import Gaussian.RobustBorell.Route2.ToEpigraph.Coarse
import Gaussian.RobustBorell.Halfspace.NearOptToCdfAffine
import Gaussian.RobustBorell.Route2.Unconditionalize

/-!
# Epigraph argument with a fixed `η`: near-optimality ⇒ `cdfAffine` approximation

The one-function robust Borell inequality of Mossel–Neeman, *Robust optimality of Gaussian noise
stability* (Theorem 1.5), deduced from the robust inequality for sets:

* start from near-optimality of `f` for Borell's noise stability;
* apply the robust set inequality to the epigraph set `E(f) ⊆ ℝⁿ⁺¹`
  (`OneFunc.robust_epigraphSet_halfspace_paperSharp_of_eta`), which gives a halfspace `H` with
  `γ(E(f) △ H) ≤ η + C·((δ+η)/√(1-ρ))^(1/4)` for some constant `C > 0`;
* if this bound is smaller than a threshold (the interior margin `ε0` of `f`, or
  `∫ min(f, 1-f)`), conclude that `f` is close in Gaussian `L¹` to a `cdfAffine` function
  (`exists_cdfAffine_of_epigraph_halfspace_symmDiff_of_interior_small` and
  `exists_cdfAffine_of_epigraph_halfspace_symmDiff_lt_integral_min`).

The `..._assuming_small` theorems state this conditional form. The others remove the smallness
hypothesis: when the bound is not below the threshold `A`, the trivial bound `L¹ ≤ 1` is at most
`(1/A)` times the bound, so in all cases the `L¹` distance is at most `max 1 (1/A)` times it
(`exists_cdfAffine_of_lt_threshold_imp`).

Here `C` is existential and chosen after `f`, `ρ`, `δ` and `η`, so it is not an explicit
constant. As stated, each theorem of this file is satisfied by taking `C` large: the smallness
hypothesis then fails, or the bound exceeds the trivial bound `L¹ ≤ 1`. The statements with
constants depending only on the exponent are in `Gaussian.RobustBorell.Route2.ToCdfAffine.Strict`
and `Gaussian.RobustBorell.Route2.ToCdfAffine.General`;
`robust_epigraphSet_halfspace_paperSharp_of_eta_timeRev` is the set statement with the explicit
time-reversal constant.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/--
One-function robust Borell inequality, conditional form (mean `1/2`, fixed `η > 0`). Let `f` be
measurable with values in `[ε0, 1-ε0]` and Gaussian mean `1/2`, `0 < ρ < 1`, and suppose the
noise stability of `f` at `ρ` is within `δ > 0` of `borellJ (1/2) (1/2) ρ`. Then there is
`C > 0` such that, if `E := η + C·((δ+η)/√(1-ρ))^(1/4) < ε0`, some `cdfAffine a b` is within
`L¹` distance `E` of `f`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_small
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ) < ε0 →
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    constructor
    · exact lt_of_lt_of_le hε0 (hf_interior x).1
    · linarith [(hf_interior x).2, hε0]
  obtain ⟨C, hC, w, c, h_symm⟩ :=
    robust_epigraphSet_halfspace_paperSharp_of_eta (n := n)
      (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
      (η := η) hη
  refine ⟨C, hC, ?_⟩
  intro hsmall
  exact exists_cdfAffine_of_epigraph_halfspace_symmDiff_of_interior_small (n := n)
    (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
    (w := w) (c := c)
    (ε := η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) hsmall h_symm

/-- `robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_small` for an arbitrary
mean `μ ∈ (0, 1)`, with near-optimality measured against `borellJ μ μ ρ`. -/
theorem robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_small_of_mean
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ) < ε0 →
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    constructor
    · exact lt_of_lt_of_le hε0 (hf_interior x).1
    · linarith [(hf_interior x).2, hε0]
  obtain ⟨C, hC, w, c, h_symm⟩ :=
    robust_epigraphSet_halfspace_paperSharp_of_eta_of_mean (n := n)
      (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict) (hμIoo := hμIoo)
      (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
      (η := η) hη
  refine ⟨C, hC, ?_⟩
  intro hsmall
  exact exists_cdfAffine_of_epigraph_halfspace_symmDiff_of_interior_small (n := n)
    (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
    (w := w) (c := c)
    (ε := η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) hsmall h_symm

/--
One-function robust Borell inequality, conditional form with threshold `∫ min(f, 1-f)`: for
measurable `f` with values in `(0, 1)`, mean `1/2`, and noise stability at `ρ ∈ (0, 1)` within
`δ > 0` of `borellJ (1/2) (1/2) ρ`, there is `C > 0` such that if
`E := η + C·((δ+η)/√(1-ρ))^(1/4) < ∫ min(f, 1-f) dγn`, some `cdfAffine a b` is within `L¹`
distance `E` of `f`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_lt_integral_min
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ) <
          ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn →
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  obtain ⟨C, hC, w, c, h_symm⟩ :=
    robust_epigraphSet_halfspace_paperSharp_of_eta (n := n)
      (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
      (η := η) hη
  refine ⟨C, hC, ?_⟩
  intro hsmall
  exact exists_cdfAffine_of_epigraph_halfspace_symmDiff_lt_integral_min (n := n)
    (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
    (w := w) (c := c)
    (ε := η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) hsmall h_symm

/--
One-function robust Borell inequality with threshold `I := ∫ min(f, 1-f) dγn`, assumed
positive: under the hypotheses of
`robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_lt_integral_min`, there are
`C > 0` and `a, b` with `‖f - cdfAffine a b‖₁ ≤ max 1 (1/I) · (η + C·((δ+η)/√(1-ρ))^(1/4))`.
-/

theorem robust_gaussian_stability_1_func_route2_paperSharp_of_eta_integral_min_unconditional
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η)
    (hIpos : 0 < ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
          max (1 : ℝ) (1 / (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn)) *
            (η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_lt_integral_min (n := n)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt) (η := η) hη
  set I : ℝ := ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn with hI
  set E : ℝ := η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) with hE
  have hIpos' : 0 < I := by simpa [I, hI] using hIpos
  have hEpos : 0 ≤ E := by
    have : 0 ≤ η := le_of_lt hη
    have : 0 ≤ C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by positivity
    linarith
  obtain ⟨a, b, hL1⟩ :=
    exists_cdfAffine_of_lt_threshold_imp (n := n) (f := f) hf_meas hf_range
      (A := I) (E := E) hIpos' hEpos
      (fun hsmall => hImp (by simpa [I, hI, E, hE] using hsmall))
  refine ⟨C, hC, a, b, ?_⟩
  simpa [I, hI, E, hE, mul_assoc] using hL1

/--
One-function robust Borell inequality for `f` with values in `[ε0, 1-ε0]` and mean `1/2`, fixed
`η > 0`: there are `C > 0` and `a, b` with
`‖f - cdfAffine a b‖₁ ≤ max 1 (1/ε0) · (η + C·((δ+η)/√(1-ρ))^(1/4))`.

This follows from the conditional form by a case split: either the error bound is already
`< ε0`, or the trivial bound `gaussianL1Distance' ≤ 1` (both functions are `[0,1]`-valued) is at
most `1/ε0` times the error bound.
-/

theorem robust_gaussian_stability_1_func_route2_paperSharp_of_eta
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
          max (1 : ℝ) (1 / ε0) *
            (η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_small (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt) (η := η) hη
  set E : ℝ := η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) with hE
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    have hx := hf_interior x
    refine ⟨le_trans (le_of_lt hε0) hx.1, ?_⟩
    have : f x ≤ 1 - ε0 := hx.2
    linarith [this, hε0]
  have hE_nonneg : 0 ≤ E := by
    have : 0 ≤ η := le_of_lt hη
    have : 0 ≤ C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by positivity
    linarith
  obtain ⟨a, b, hL1⟩ :=
    exists_cdfAffine_of_lt_threshold_imp (n := n) (f := f) hf_meas hf01
      (A := ε0) (E := E) hε0 hE_nonneg hImp
  refine ⟨C, hC, a, b, ?_⟩
  simpa [E, hE, mul_assoc] using hL1
/-- `robust_gaussian_stability_1_func_route2_paperSharp_of_eta` for an arbitrary mean
`μ ∈ (0, 1)`, with near-optimality measured against `borellJ μ μ ρ`. -/

theorem robust_gaussian_stability_1_func_route2_paperSharp_of_eta_of_mean
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
          max (1 : ℝ) (1 / ε0) *
            (η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_small_of_mean (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (hμIoo := hμIoo) (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt) (η := η) hη
  set E : ℝ := η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) with hE
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    have hx := hf_interior x
    refine ⟨le_trans (le_of_lt hε0) hx.1, ?_⟩
    have : f x ≤ 1 - ε0 := hx.2
    linarith [this, hε0]
  have hE_nonneg : 0 ≤ E := by
    have : 0 ≤ η := le_of_lt hη
    have : 0 ≤ C * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by positivity
    linarith
  obtain ⟨a, b, hL1⟩ :=
    exists_cdfAffine_of_lt_threshold_imp (n := n) (f := f) hf_meas hf01
      (A := ε0) (E := E) hε0 hE_nonneg hImp
  refine ⟨C, hC, a, b, ?_⟩
  simpa [E, hE, mul_assoc] using hL1

end OneFunc

end

end Gaussian.RobustBorell
