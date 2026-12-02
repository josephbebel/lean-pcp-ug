import Gaussian.RobustBorell.PaperMoment.CloseTRDefs
import Gaussian.RobustBorell.PaperMoment.QuantLowerBounds

/-!
# Lower bounds for `K(t)` and upper bounds for `δ'`

Lower bounds for the simplified Section 6 constant `K(t)` of Mossel–Neeman, *Robust optimality
of Gaussian noise stability*, from variance bounds on `f`, or from `L¹`-closeness of `f` to an
indicator of mean `1/2` (or mean `μ`), and the resulting upper bounds on `δ' = (Δ / K(t))^r`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- If `Vmin ≤ Var f ≤ 1/4` with `Vmin > 0`, `0 < tLeft < t` and
`6 (r / (1 - r)) k_{tLeft}² ≤ 1`, then the simplified Section 6 constant `K(t)` of `f` is at
least `section6_K_paperMoment_simplified_lower ρ r tLeft Vmin`. -/
lemma section6_K_paperMoment_simplified_ge_lower_of_variance_bounds
    {ρ r tLeft t V Vmin : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hV_eq : gaussianVariance' n f = V)
    (hVmin_pos : 0 < Vmin)
    (hVmin_le : Vmin ≤ V)
    (hV_le_quarter : V ≤ (1 / 4 : ℝ)) :
    section6_K_paperMoment_simplified (n := n) ρ f t r ≥
      section6_K_paperMoment_simplified_lower ρ r tLeft Vmin := by
  have hA :
      section6_A_paperMoment ρ r t ≤ (2 / 3 : ℝ) :=
    section6_A_paperMoment_le_two_thirds_at_later_time_of_left
      (ρ := ρ) hρ hr0 hr1 htLeft ht hβLeft
  have hsqrt_arg_pos : 0 < 2 / (1 - section6_A_paperMoment ρ r t) := by
    have h1A_pos : 0 < 1 - section6_A_paperMoment ρ r t := by linarith
    exact div_pos (by norm_num) h1A_pos
  have hsqrt_pos : 0 < Real.sqrt (2 / (1 - section6_A_paperMoment ρ r t)) :=
    Real.sqrt_pos.2 hsqrt_arg_pos
  have hsqrt_le :
      Real.sqrt (2 / (1 - section6_A_paperMoment ρ r t)) ≤ Real.sqrt 6 :=
    sqrt_paperMoment_factor_le_sqrt_six hA
  have hneg_exp : -(1 - r) / r ≤ 0 := by
    have hrewrite : -(1 - r) / r = (r - 1) / r := by ring
    rw [hrewrite]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le
  have hsqrt_pow_ge :
      (Real.sqrt 6) ^ (-(1 - r) / r) ≤
        (Real.sqrt (2 / (1 - section6_A_paperMoment ρ r t))) ^ (-(1 - r) / r) := by
    exact Real.rpow_le_rpow_of_nonpos hsqrt_pos hsqrt_le hneg_exp
  have hbase_pos : 0 < c * Vmin := mul_pos reverseHolderConst_pos hVmin_pos
  have hbase_le :
      c * Vmin ≤ c * gaussianVariance' n f := by
    rw [hV_eq]
    exact mul_le_mul_of_nonneg_left hVmin_le reverseHolderConst_pos.le
  have hbase_upper :
      c * gaussianVariance' n f ≤ 1 := by
    rw [hV_eq]
    exact reverseHolder_variance_base_le_one_of_variance_le_quarter hV_le_quarter
  have hexp_le :
      ((1 + k_t t) ^ 2) * (2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t))) ≤
        section6_paperMomentExponentUpper ρ tLeft :=
    section6_variance_exponent_le_of_A_le_two_thirds_at_later_time
      (ρ := ρ) hρ hr0 hr1 htLeft ht hβLeft
  have hvar_pow_ge :
      (c * Vmin) ^ section6_paperMomentExponentUpper ρ tLeft ≤
        (c * gaussianVariance' n f) ^
          (((1 + k_t t) ^ 2) * (2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t)))) := by
    have hbase_le_one : c * gaussianVariance' n f ≤ 1 := hbase_upper
    have hpow_mono :
        (c * gaussianVariance' n f) ^ section6_paperMomentExponentUpper ρ tLeft ≤
          (c * gaussianVariance' n f) ^
            (((1 + k_t t) ^ 2) * (2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t)))) := by
      exact Real.rpow_le_rpow_of_exponent_ge
        (mul_pos reverseHolderConst_pos (by rw [hV_eq]; linarith [hVmin_pos, hVmin_le]))
        hbase_le_one hexp_le
    have hexp_upper_nonneg : 0 ≤ section6_paperMomentExponentUpper ρ tLeft := by
      unfold section6_paperMomentExponentUpper
      have hk_nonneg : 0 ≤ (1 + k_t tLeft) ^ 2 := by positivity
      have hfrac_nonneg : 0 ≤ 6 / (1 + ρ) := by
        exact div_nonneg (by norm_num) (by linarith [hρ.1, hρ.2])
      exact mul_nonneg hk_nonneg hfrac_nonneg
    exact le_trans (Real.rpow_le_rpow hbase_pos.le hbase_le hexp_upper_nonneg) hpow_mono
  have hfrac_nonneg :
      0 ≤ ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2)) := by
    have hden_pos : 0 < 2 * Real.pi * Real.sqrt (1 - ρ ^ 2) := by
      have hsqrt_pos : 0 < Real.sqrt (1 - ρ ^ 2) := by
        have hρsq_lt_one : ρ ^ 2 < (1 : ℝ) := by
          nlinarith [hρ.1, hρ.2]
        exact Real.sqrt_pos.2 (by linarith)
      nlinarith [Real.pi_pos, hsqrt_pos]
    exact div_nonneg hρ.1.le hden_pos.le
  have hmul :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul hsqrt_pow_ge hvar_pow_ge
        (by
          exact Real.rpow_nonneg (by positivity) _)
        (by
          exact Real.rpow_nonneg (by positivity) _))
      hfrac_nonneg
  simpa [section6_K_paperMoment_simplified, section6_K_paperMoment_simplified_lower, mul_assoc,
    mul_left_comm, mul_comm] using hmul

lemma section6_K_paperMoment_simplified_lower_pos
    {ρ r tLeft Vmin : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hVmin_pos : 0 < Vmin) :
    0 < section6_K_paperMoment_simplified_lower ρ r tLeft Vmin := by
  have hfrac_pos : 0 < ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2)) := by
    have hden_pos : 0 < 2 * Real.pi * Real.sqrt (1 - ρ ^ 2) := by
      have hsqrt_pos : 0 < Real.sqrt (1 - ρ ^ 2) := by
        have hρsq_lt_one : ρ ^ 2 < (1 : ℝ) := by
          nlinarith [hρ.1, hρ.2]
        exact Real.sqrt_pos.2 (by linarith)
      nlinarith [Real.pi_pos, hsqrt_pos]
    exact div_pos hρ.1 hden_pos
  have hsqrt_pos : 0 < (Real.sqrt 6 : ℝ) := by
    exact Real.sqrt_pos.2 (by norm_num)
  have hpow_sqrt_pos :
      0 < (Real.sqrt 6 : ℝ) ^ (-(1 - r) / r) := Real.rpow_pos_of_pos hsqrt_pos _
  have hbase_pos : 0 < c * Vmin := mul_pos reverseHolderConst_pos hVmin_pos
  have hpow_var_pos :
      0 < (c * Vmin) ^ section6_paperMomentExponentUpper ρ tLeft :=
    Real.rpow_pos_of_pos hbase_pos _
  have hinner_pos :
      0 < (Real.sqrt 6 : ℝ) ^ (-(1 - r) / r) *
          (c * Vmin) ^ section6_paperMomentExponentUpper ρ tLeft := by
    exact mul_pos hpow_sqrt_pos hpow_var_pos
  simpa [section6_K_paperMoment_simplified_lower, mul_assoc] using mul_pos hfrac_pos hinner_pos

/-- `δ' = (Δ / K)^r` is monotone in a lower bound for `K`: if `0 < Kmin ≤ K`, `Δ ≥ 0` and
`r > 0`, then `(Δ / K)^r ≤ (Δ / Kmin)^r`. -/
lemma section6_deltaPrime_le_of_K_lower
    {Δ K Kmin r : ℝ}
    (hΔ_nonneg : 0 ≤ Δ)
    (hr0 : 0 < r)
    (hKmin_pos : 0 < Kmin)
    (hK_lower : Kmin ≤ K) :
    (Δ / K) ^ r ≤ (Δ / Kmin) ^ r := by
  have hK_pos : 0 < K := lt_of_lt_of_le hKmin_pos hK_lower
  have hdiv_le : Δ / K ≤ Δ / Kmin :=
    div_le_div_of_nonneg_left hΔ_nonneg hKmin_pos hK_lower
  exact Real.rpow_le_rpow (by exact div_nonneg hΔ_nonneg hK_pos.le) hdiv_le hr0.le

/-- If `g` is `[0,1]`-valued with mean `1/2` and `‖g - 1_A‖₁ ≤ η < 1/4`, then `K(t)` is at least
the lower bound with `Vmin = (1 - 4η) / 16`. -/
lemma section6_K_paperMoment_simplified_ge_lower_of_indicator_close_meanHalf
    {ρ r tLeft t η : ℝ} {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (hη_lt_quarter : η < (1 / 4 : ℝ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η) :
    section6_K_paperMoment_simplified (n := n) ρ g t r ≥
      section6_K_paperMoment_simplified_lower ρ r tLeft ((1 - 4 * η) / 16) := by
  have hVar_upper : gaussianVariance' n g ≤ (1 / 4 : ℝ) :=
    gaussianVariance'_le_quarter_of_mean_half_range01 g hg_meas hg01 hg_mean
  have hVar_lower : (1 - 4 * η) / 16 ≤ gaussianVariance' n g := by
    exact gaussianVariance'_lower_bound_of_l1_close_indicator_meanHalf (n := n)
      (A := A) hA (g := g) hg_meas hg01 hg_mean (η := η) hη_lt_quarter.le hL1
  have hVmin_pos : 0 < (1 - 4 * η) / 16 := by
    have : 0 < 1 - 4 * η := by linarith
    positivity
  exact section6_K_paperMoment_simplified_ge_lower_of_variance_bounds
    (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t)
    (V := gaussianVariance' n g) (Vmin := (1 - 4 * η) / 16) (f := g)
    hρ hr0 hr1 htLeft ht hβLeft rfl hVmin_pos hVar_lower hVar_upper

lemma section6_deltaPrime_le_of_indicator_close_meanHalf
    {ρ r tLeft t η Δ : ℝ} {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (hη_lt_quarter : η < (1 / 4 : ℝ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η)
    (hΔ_nonneg : 0 ≤ Δ) :
    (Δ / section6_K_paperMoment_simplified (n := n) ρ g t r) ^ r ≤
      (Δ / section6_K_paperMoment_simplified_lower ρ r tLeft ((1 - 4 * η) / 16)) ^ r := by
  have hK_lower :
      section6_K_paperMoment_simplified_lower ρ r tLeft ((1 - 4 * η) / 16) ≤
        section6_K_paperMoment_simplified (n := n) ρ g t r := by
    exact section6_K_paperMoment_simplified_ge_lower_of_indicator_close_meanHalf
      (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t) (η := η)
      (A := A) (g := g) hρ hr0 hr1 htLeft ht hβLeft hA hg_meas hg01 hg_mean
      hη_lt_quarter hL1
  have hKmin_pos :
      0 < section6_K_paperMoment_simplified_lower ρ r tLeft ((1 - 4 * η) / 16) := by
    have hVmin_pos : 0 < (1 - 4 * η) / 16 := by
      have : 0 < 1 - 4 * η := by linarith
      positivity
    exact section6_K_paperMoment_simplified_lower_pos (ρ := ρ) (r := r)
      (tLeft := tLeft) (Vmin := (1 - 4 * η) / 16) hρ hVmin_pos
  exact section6_deltaPrime_le_of_K_lower hΔ_nonneg hr0 hKmin_pos hK_lower

/-- If `g` is `[0,1]`-valued with mean `1/2` and `‖g - 1_A‖₁ ≤ η < 1/2`, then `K(t)` is at least
the lower bound with `Vmin = (1/2 - η)²`. -/
lemma section6_K_paperMoment_simplified_ge_lower_of_indicator_close_meanHalf_sq
    {ρ r tLeft t η : ℝ} {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (hη_lt_half : η < (1 / 2 : ℝ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η) :
    section6_K_paperMoment_simplified (n := n) ρ g t r ≥
      section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2) := by
  have hVar_upper : gaussianVariance' n g ≤ (1 / 4 : ℝ) :=
    gaussianVariance'_le_quarter_of_mean_half_range01 g hg_meas hg01 hg_mean
  have hVar_lower : ((1 / 2 : ℝ) - η) ^ 2 ≤ gaussianVariance' n g := by
    exact gaussianVariance'_lower_bound_sq_of_l1_close_indicator_meanHalf (n := n)
      (A := A) hA (g := g) hg_meas hg01 hg_mean (η := η) hη_lt_half.le hL1
  have hVmin_pos : 0 < ((1 / 2 : ℝ) - η) ^ 2 := by
    have : 0 < (1 / 2 : ℝ) - η := by linarith
    exact sq_pos_of_pos this
  exact section6_K_paperMoment_simplified_ge_lower_of_variance_bounds
    (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t)
    (V := gaussianVariance' n g) (Vmin := ((1 / 2 : ℝ) - η) ^ 2) (f := g)
    hρ hr0 hr1 htLeft ht hβLeft rfl hVmin_pos hVar_lower hVar_upper

lemma section6_deltaPrime_le_of_indicator_close_meanHalf_sq
    {ρ r tLeft t η Δ : ℝ} {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = (1 / 2 : ℝ))
    (hη_lt_half : η < (1 / 2 : ℝ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η)
    (hΔ_nonneg : 0 ≤ Δ) :
    (Δ / section6_K_paperMoment_simplified (n := n) ρ g t r) ^ r ≤
      (Δ / section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2)) ^ r := by
  have hK_lower :
      section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2) ≤
        section6_K_paperMoment_simplified (n := n) ρ g t r := by
    exact section6_K_paperMoment_simplified_ge_lower_of_indicator_close_meanHalf_sq
      (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t) (η := η)
      (A := A) (g := g) hρ hr0 hr1 htLeft ht hβLeft hA hg_meas hg01 hg_mean
      hη_lt_half hL1
  have hKmin_pos :
      0 < section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2) := by
    have hVmin_pos : 0 < (((1 / 2 : ℝ) - η) ^ 2) := by
      have : 0 < (1 / 2 : ℝ) - η := by linarith
      exact sq_pos_of_pos this
    exact section6_K_paperMoment_simplified_lower_pos (ρ := ρ) (r := r)
      (tLeft := tLeft) (Vmin := (((1 / 2 : ℝ) - η) ^ 2)) hρ hVmin_pos
  exact section6_deltaPrime_le_of_K_lower hΔ_nonneg hr0 hKmin_pos hK_lower

/-- If `g` is `[0,1]`-valued with mean `μ ∈ (0,1)`, `γ(A) = μ` and
`‖g - 1_A‖₁ ≤ η < 2μ(1 - μ)`, then `K(t)` is at least the lower bound with
`Vmin = (2μ(1 - μ) - η)²`. -/
lemma section6_K_paperMoment_simplified_ge_lower_of_indicator_close_mean_sq
    {ρ r tLeft t η μ : ℝ} {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hμA : gaussianMeasure' n A = μ)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = μ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη_lt : η < 2 * μ * (1 - μ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η) :
    section6_K_paperMoment_simplified (n := n) ρ g t r ≥
      section6_K_paperMoment_simplified_lower ρ r tLeft ((2 * μ * (1 - μ) - η) ^ 2) := by
  have hVar_upper : gaussianVariance' n g ≤ μ * (1 - μ) :=
    by
      simpa [hg_mean] using
        gaussianVariance'_le_mean_mul_one_sub (n := n) (f := g) hg_meas
          (fun x => (hg01 x).1) (fun x => (hg01 x).2)
  have hVar_lower : (2 * μ * (1 - μ) - η) ^ 2 ≤ gaussianVariance' n g := by
    exact gaussianVariance'_lower_bound_sq_of_l1_close_indicator_of_mean
      (n := n) (A := A) hA (hμ0 := hμ0.le) (hμ1 := hμ1.le) (hμA := hμA)
      (g := g) hg_meas hg01 hg_mean (η := η) hη_lt.le hL1
  have hVmin_pos : 0 < (2 * μ * (1 - μ) - η) ^ 2 := by
    have hgap_pos : 0 < 2 * μ * (1 - μ) - η := by
      nlinarith
    exact sq_pos_of_pos hgap_pos
  have hVar_upper_quarter : gaussianVariance' n g ≤ (1 / 4 : ℝ) := by
    have hmu_bound : μ * (1 - μ) ≤ (1 / 4 : ℝ) := by
      nlinarith [sq_nonneg (μ - (1 / 2 : ℝ))]
    exact le_trans hVar_upper hmu_bound
  exact section6_K_paperMoment_simplified_ge_lower_of_variance_bounds
    (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t)
    (V := gaussianVariance' n g) (Vmin := (2 * μ * (1 - μ) - η) ^ 2) (f := g)
    hρ hr0 hr1 htLeft ht hβLeft rfl hVmin_pos hVar_lower hVar_upper_quarter

lemma section6_deltaPrime_le_of_indicator_close_mean_sq
    {ρ r tLeft t η Δ μ : ℝ} {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1)
    (hA : MeasurableSet A)
    (hμA : gaussianMeasure' n A = μ)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = μ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη_lt : η < 2 * μ * (1 - μ))
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η)
    (hΔ_nonneg : 0 ≤ Δ) :
    (Δ / section6_K_paperMoment_simplified (n := n) ρ g t r) ^ r ≤
      (Δ / section6_K_paperMoment_simplified_lower ρ r tLeft ((2 * μ * (1 - μ) - η) ^ 2)) ^ r := by
  have hK_lower :
      section6_K_paperMoment_simplified_lower ρ r tLeft ((2 * μ * (1 - μ) - η) ^ 2) ≤
        section6_K_paperMoment_simplified (n := n) ρ g t r := by
    exact section6_K_paperMoment_simplified_ge_lower_of_indicator_close_mean_sq
      (n := n) (ρ := ρ) (r := r) (tLeft := tLeft) (t := t) (η := η) (μ := μ)
      (A := A) (g := g) hρ hr0 hr1 htLeft ht hβLeft hA hμA hg_meas hg01 hg_mean
      hμ0 hμ1 hη_lt hL1
  have hKmin_pos :
      0 < section6_K_paperMoment_simplified_lower ρ r tLeft ((2 * μ * (1 - μ) - η) ^ 2) := by
    have hVmin_pos : 0 < ((2 * μ * (1 - μ) - η) ^ 2) := by
      have hgap_pos : 0 < 2 * μ * (1 - μ) - η := by
        nlinarith
      exact sq_pos_of_pos hgap_pos
    exact section6_K_paperMoment_simplified_lower_pos (ρ := ρ) (r := r)
      (tLeft := tLeft) (Vmin := ((2 * μ * (1 - μ) - η) ^ 2)) hρ hVmin_pos
  exact section6_deltaPrime_le_of_K_lower hΔ_nonneg hr0 hKmin_pos hK_lower

end

end Gaussian.RobustBorell
