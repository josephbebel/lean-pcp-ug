import Gaussian.RobustBorell.Base.L1Triangle
import Gaussian.RobustBorell.TimeReversal.Integrated
import Gaussian.RobustBorell.DerivativeBound.VarianceBounds

/-!
# Lower variance bounds from `L¹`-closeness to an indicator

These lemmas give the quantitative fact used in the last step of the robust Borell proof of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*: a `[0,1]`-valued function with
Gaussian mean `μ` that is `L¹`-close to the indicator of a set of Gaussian measure `μ` has
Gaussian variance bounded below explicitly. For `μ = 1/2` the measurable set `A` needs no
hypothesis on its Gaussian measure, since `‖1/2 - 1_A‖₁ = 1/2` for every `A`.

The bounds come from `‖μ - 1_A‖₁ = 2μ(1-μ)` and the triangle inequality, together with
`‖g - E g‖₁ ≤ ‖g - E g‖₂ = sqrt (Var g)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- If `γ(A) = μ ∈ [0,1]` for a measurable `A`, then `‖μ - 1_A‖₁ = 2μ(1-μ)` in Gaussian
space. -/
lemma gaussianL1Distance'_const_gaussianIndicator_eq_two_mul_mean_mul_one_sub_mean
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    {μ : ℝ}
    (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1)
    (hμA : gaussianMeasure' n A = μ) :
    gaussianL1Distance' n (fun _ : Fin n → ℝ => μ)
      (gaussianIndicator (n := n) A) = 2 * μ * (1 - μ) := by
  unfold gaussianL1Distance'
  have hsplit :
      (fun x : Fin n → ℝ => |μ - gaussianIndicator (n := n) A x|) =
        (fun x => (1 - μ) * gaussianIndicator (n := n) A x +
          μ * gaussianIndicator (n := n) Aᶜ x) := by
    funext x
    by_cases hx : x ∈ A
    · have hA0 : gaussianIndicator (n := n) A x = 1 := by
        simp [gaussianIndicator, setIndicator', hx]
      have hAc0 : gaussianIndicator (n := n) Aᶜ x = 0 := by
        simp [gaussianIndicator, setIndicator', hx]
      rw [hA0, hAc0]
      have habs : |μ - 1| = 1 - μ := by
        rw [abs_of_nonpos]
        · ring
        · linarith
      simp [habs]
    · have hA0 : gaussianIndicator (n := n) A x = 0 := by
        simp [gaussianIndicator, setIndicator', hx]
      have hAc1 : gaussianIndicator (n := n) Aᶜ x = 1 := by
        simp [gaussianIndicator, setIndicator', hx]
      rw [hA0, hAc1]
      simp [abs_of_nonneg hμ0]
  rw [hsplit]
  have hA_meas : Measurable (gaussianIndicator (n := n) A) :=
    measurable_gaussianIndicator (n := n) A hA
  have hAc_meas : Measurable (gaussianIndicator (n := n) Aᶜ) :=
    measurable_gaussianIndicator (n := n) Aᶜ hA.compl
  have hA01 : ∀ x, 0 ≤ gaussianIndicator (n := n) A x ∧ gaussianIndicator (n := n) A x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
  have hAc01 : ∀ x, 0 ≤ gaussianIndicator (n := n) Aᶜ x ∧ gaussianIndicator (n := n) Aᶜ x ≤ 1 := by
    intro x
    by_cases hx : x ∈ Aᶜ <;> simp [gaussianIndicator, setIndicator', hx]
  have hA_int : MeasureTheory.Integrable (gaussianIndicator (n := n) A) (gaussianPi n) := by
    refine ((MeasureTheory.integrable_const (1 : ℝ)).indicator hA).congr ?_
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
  have hAc_int : MeasureTheory.Integrable (gaussianIndicator (n := n) Aᶜ) (gaussianPi n) := by
    refine ((MeasureTheory.integrable_const (1 : ℝ)).indicator hA.compl).congr ?_
    filter_upwards with x
    by_cases hx : x ∈ Aᶜ <;> simp [gaussianIndicator, setIndicator', hx]
  rw [MeasureTheory.integral_add]
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hA_mean :
        gaussianMean n (gaussianIndicator (n := n) A) = gaussianMeasure' n A :=
      gaussianMean_gaussianIndicator (n := n) (A := A) hA
    have hA_int_eq :
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n = μ := by
      calc
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n
            = gaussianMean n (gaussianIndicator (n := n) A) := by
                change (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n) =
                  ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n
                rfl
        _ = gaussianMeasure' n A := hA_mean
        _ = μ := hμA
    have hAc :
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) Aᶜ x ∂gaussianPi n = 1 - μ := by
      have hAc_fun :
          gaussianIndicator (n := n) Aᶜ =
            fun x : Fin n → ℝ => 1 - gaussianIndicator (n := n) A x := by
        funext x
        by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
      calc
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) Aᶜ x ∂gaussianPi n
            = ∫ x : Fin n → ℝ, (1 - gaussianIndicator (n := n) A x) ∂gaussianPi n := by
              simp [hAc_fun]
        _ = 1 - ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n := by
              rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hA_int]
              simp
        _ = 1 - μ := by rw [hA_int_eq]
    have hA_int_eq' :
        ∫ x : Fin n → ℝ,
          gaussianIndicator (n := n) A x ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = μ := by
      change ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n = μ
      exact hA_int_eq
    have hAc' :
        ∫ x : Fin n → ℝ,
          gaussianIndicator (n := n) Aᶜ x ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 1 - μ := by
      change ∫ x : Fin n → ℝ, gaussianIndicator (n := n) Aᶜ x ∂gaussianPi n = 1 - μ
      exact hAc
    rw [hA_int_eq', hAc']
    ring
  · exact hA_int.const_mul (1 - μ)
  · exact hAc_int.const_mul μ

/-- `‖1/2 - 1_A‖₁ = 1/2` in Gaussian space, for every set `A`. -/
lemma gaussianL1Distance'_const_half_gaussianIndicator_eq_half
    (A : Set (Fin n → ℝ)) :
    gaussianL1Distance' n (fun _ : Fin n → ℝ => (1 / 2 : ℝ))
      (gaussianIndicator (n := n) A) = (1 / 2 : ℝ) := by
  have habs : ∀ x : Fin n → ℝ,
      |(1 / 2 : ℝ) - gaussianIndicator (n := n) A x| = (1 / 2 : ℝ) := by
    intro x
    by_cases hx : x ∈ A
    · norm_num [gaussianIndicator, setIndicator', hx]
    · norm_num [gaussianIndicator, setIndicator', hx]
  unfold gaussianL1Distance'
  have hfun :
      (fun x : Fin n → ℝ => |(1 / 2 : ℝ) - gaussianIndicator (n := n) A x|) =
        fun _ => (1 / 2 : ℝ) := by
    funext x
    exact habs x
  rw [hfun]
  simp

/-- If `γ(A) = μ ∈ [0,1]`, `g` is measurable, `[0,1]`-valued with Gaussian mean `μ`,
`η ≤ 2μ(1-μ)` and `‖g - 1_A‖₁ ≤ η`, then `Var g ≥ (2μ(1-μ) - η)²`. -/
lemma gaussianVariance'_lower_bound_sq_of_l1_close_indicator_of_mean
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    {μ : ℝ}
    (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1)
    (hμA : gaussianMeasure' n A = μ)
    (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = μ)
    (η : ℝ)
    (hη_lt : η ≤ 2 * μ * (1 - μ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η) :
    (2 * μ * (1 - μ) - η) ^ 2 ≤ gaussianVariance' n g := by
  let c : (Fin n → ℝ) → ℝ := fun _ => μ
  have hc_meas : Measurable c := measurable_const
  have hc01 : ∀ x, 0 ≤ c x ∧ c x ≤ 1 := by
    intro x
    exact ⟨hμ0, hμ1⟩
  have hA01 : ∀ x, 0 ≤ gaussianIndicator (n := n) A x ∧ gaussianIndicator (n := n) A x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
  have hconst :
      gaussianL1Distance' n c (gaussianIndicator (n := n) A) = 2 * μ * (1 - μ) :=
    gaussianL1Distance'_const_gaussianIndicator_eq_two_mul_mean_mul_one_sub_mean
      (n := n) A hA hμ0 hμ1 hμA
  have htriangle :
      gaussianL1Distance' n c (gaussianIndicator (n := n) A) ≤
        gaussianL1Distance' n c g + gaussianL1Distance' n g (gaussianIndicator (n := n) A) :=
    gaussianL1Distance'_triangle_of_range01 (n := n) c g (gaussianIndicator (n := n) A)
      hc_meas hg_meas (measurable_gaussianIndicator (n := n) A hA) hc01 hg01 hA01
  have hdist_lower : 2 * μ * (1 - μ) - η ≤ gaussianL1Distance' n c g := by
    have : 2 * μ * (1 - μ) ≤ gaussianL1Distance' n c g + η := by
      calc
        2 * μ * (1 - μ) = gaussianL1Distance' n c (gaussianIndicator (n := n) A) := hconst.symm
        _ ≤ gaussianL1Distance' n c g + gaussianL1Distance' n g (gaussianIndicator (n := n) A) :=
          htriangle
        _ ≤ gaussianL1Distance' n c g + η := by gcongr
    linarith
  have hL1L2 :
      gaussianL1Distance' n c g ≤ gaussianL2Distance' n c g :=
    Gaussian.gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n)
      (g := c) (h := g) hc01 hg01 hc_meas hg_meas
  have hL2_eq : gaussianL2Distance' n c g = Real.sqrt (gaussianVariance' n g) := by
    have hg_mean_root : _root_.gaussianMean n g = μ := by
      simpa using hg_mean
    unfold gaussianL2Distance' gaussianVariance' c
    change
      Real.sqrt
        (∫ x : Fin n → ℝ, (μ - g x) ^ 2 ∂gaussianPi n) =
      Real.sqrt
        (∫ x : Fin n → ℝ, (g x - _root_.gaussianMean n g) ^ 2 ∂gaussianPi n)
    rw [hg_mean_root]
    apply congrArg Real.sqrt
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    ring
  have hsqrt_lower : 2 * μ * (1 - μ) - η ≤ Real.sqrt (gaussianVariance' n g) := by
    calc
      2 * μ * (1 - μ) - η ≤ gaussianL1Distance' n c g := hdist_lower
      _ ≤ gaussianL2Distance' n c g := hL1L2
      _ = Real.sqrt (gaussianVariance' n g) := hL2_eq
  have hleft_nonneg : 0 ≤ 2 * μ * (1 - μ) - η := by
    linarith
  have hsquare :
      (2 * μ * (1 - μ) - η) ^ 2 ≤ gaussianVariance' n g := by
    have hvar_nonneg : 0 ≤ gaussianVariance' n g :=
      gaussianVariance'_nonneg (n := n) g
    nlinarith [hsqrt_lower, Real.sq_sqrt hvar_nonneg]
  exact hsquare

/-- The same statement as `gaussianVariance'_lower_bound_sq_of_l1_close_indicator_of_mean`. -/
lemma gaussianVariance'_lower_bound_of_l1_close_indicator_of_mean
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    {μ : ℝ}
    (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1)
    (hμA : gaussianMeasure' n A = μ)
    (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = μ)
    (η : ℝ)
    (hη_lt : η ≤ 2 * μ * (1 - μ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η) :
    (2 * μ * (1 - μ) - η) ^ 2 ≤ gaussianVariance' n g :=
  gaussianVariance'_lower_bound_sq_of_l1_close_indicator_of_mean
    (n := n) (A := A) hA hμ0 hμ1 hμA (g := g) hg_meas hg01 hg_mean (η := η) hη_lt hL1

/-- For measurable `[0,1]`-valued `g` with Gaussian mean `1/2`, any measurable `A` and
`η ≤ 1/2`, if `‖g - 1_A‖₁ ≤ η` then `Var g ≥ (1/2 - η)²`. -/
lemma gaussianVariance'_lower_bound_sq_of_l1_close_indicator_meanHalf
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (η : ℝ)
    (hη_half : η ≤ (1 / 2 : ℝ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η) :
    ((1 / 2 : ℝ) - η) ^ 2 ≤ gaussianVariance' n g := by
  let c : (Fin n → ℝ) → ℝ := fun _ => (1 / 2 : ℝ)
  have hc_meas : Measurable c := measurable_const
  have hc01 : ∀ x, 0 ≤ c x ∧ c x ≤ 1 := by
    intro x
    constructor <;> norm_num [c]
  have hA01 : ∀ x, 0 ≤ gaussianIndicator (n := n) A x ∧ gaussianIndicator (n := n) A x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
  have hconst :
      gaussianL1Distance' n c (gaussianIndicator (n := n) A) = (1 / 2 : ℝ) :=
    gaussianL1Distance'_const_half_gaussianIndicator_eq_half (n := n) A
  have htriangle :
      gaussianL1Distance' n c (gaussianIndicator (n := n) A) ≤
        gaussianL1Distance' n c g + gaussianL1Distance' n g (gaussianIndicator (n := n) A) :=
    gaussianL1Distance'_triangle_of_range01 (n := n) c g (gaussianIndicator (n := n) A)
      hc_meas hg_meas (measurable_gaussianIndicator (n := n) A hA) hc01 hg01 hA01
  have hdist_lower : (1 / 2 : ℝ) - η ≤ gaussianL1Distance' n c g := by
    have : (1 / 2 : ℝ) ≤ gaussianL1Distance' n c g + η := by
      calc
        (1 / 2 : ℝ) = gaussianL1Distance' n c (gaussianIndicator (n := n) A) := hconst.symm
        _ ≤ gaussianL1Distance' n c g + gaussianL1Distance' n g (gaussianIndicator (n := n) A) :=
          htriangle
        _ ≤ gaussianL1Distance' n c g + η := by gcongr
    linarith
  have hL1L2 :
      gaussianL1Distance' n c g ≤ gaussianL2Distance' n c g :=
    Gaussian.gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n)
      (g := c) (h := g) hc01 hg01 hc_meas hg_meas
  have hL2_eq : gaussianL2Distance' n c g = Real.sqrt (gaussianVariance' n g) := by
    have hg_mean_root : _root_.gaussianMean n g = (1 / 2 : ℝ) := by
      simpa using hg_mean
    have hg_mean' :
        ∫ y : Fin n → ℝ, g y ∂(MeasureTheory.Measure.pi
          (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = (1 / 2 : ℝ) := by
      change _root_.gaussianMean n g = (1 / 2 : ℝ)
      exact hg_mean
    unfold gaussianL2Distance' gaussianVariance' c
    rw [show _root_.gaussianMean n (fun x => (g x - _root_.gaussianMean n g) ^ 2)
        = ∫ x : Fin n → ℝ,
            (g x - _root_.gaussianMean n g) ^ 2
              ∂(MeasureTheory.Measure.pi
                (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) by
      rfl]
    apply congrArg Real.sqrt
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    rw [hg_mean_root]
    ring
  have hsqrt_lower : (1 / 2 : ℝ) - η ≤ Real.sqrt (gaussianVariance' n g) := by
    calc
      (1 / 2 : ℝ) - η ≤ gaussianL1Distance' n c g := hdist_lower
      _ ≤ gaussianL2Distance' n c g := hL1L2
      _ = Real.sqrt (gaussianVariance' n g) := hL2_eq
  have hleft_nonneg : 0 ≤ (1 / 2 : ℝ) - η := by
    linarith
  have hsquare :
      ((1 / 2 : ℝ) - η) ^ 2 ≤ gaussianVariance' n g := by
    have hvar_nonneg : 0 ≤ gaussianVariance' n g :=
      gaussianVariance'_nonneg (n := n) g
    nlinarith [hsqrt_lower, Real.sq_sqrt hvar_nonneg]
  exact hsquare

/-- For measurable `[0,1]`-valued `g` with Gaussian mean `1/2`, any measurable `A` and
`η ≤ 1/4`, if `‖g - 1_A‖₁ ≤ η` then `Var g ≥ (1 - 4η)/16`. -/
lemma gaussianVariance'_lower_bound_of_l1_close_indicator_meanHalf
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (η : ℝ)
    (hη : η ≤ (1 / 4 : ℝ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η) :
    (1 - 4 * η) / 16 ≤ gaussianVariance' n g := by
  have hsquare :
      ((1 / 2 : ℝ) - η) ^ 2 ≤ gaussianVariance' n g :=
    gaussianVariance'_lower_bound_sq_of_l1_close_indicator_meanHalf (n := n)
      (A := A) hA (g := g) hg_meas hg01 hg_mean (η := η)
      (by linarith [hη]) hL1
  nlinarith

end

end Gaussian.RobustBorell
