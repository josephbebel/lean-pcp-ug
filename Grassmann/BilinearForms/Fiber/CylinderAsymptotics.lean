import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scalar asymptotics of the cylinder obstruction

The mean from (2.4) and the complete right side of (6.1) in
`anchor_capture_counterexample.md`.
-/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Filter Topology

/-- The exact mean `mu_n = n delta_n` from equation (2.4). -/
def cylinderMean (n : ℕ) : ℝ :=
  (n : ℝ) / (2 : ℝ) ^ (n * (2 * n - 1))

/-- The complete scalar upper bound in equation (6.1), with `epsilon_n`
expanded using equation (3.1). -/
def cylinderAnchorError (r n : ℕ) : ℝ :=
  (r : ℝ) / (n : ℝ) +
    5 * (2 : ℝ) ^ (r * n) / (2 : ℝ) ^ ((n - r) * (n - r - 1)) +
    ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) /
      (2 : ℝ) ^ (n * (2 * n - 1))

/-- The elementary geometric comparison sequence used for every scalar term. -/
theorem tendsto_natCast_div_two_pow :
    Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1
    (show (1 : ℝ) < 2 by norm_num)
  simpa using h

/-- Beyond an explicit linear threshold, the quadratic denominator exponent
in the middle term of (6.1) exceeds its numerator exponent by at least `n`. -/
theorem anchorMiddle_exponent_bound (r n : ℕ) (h : 4 * r + 4 ≤ n) :
    r * n + n ≤ (n - r) * (n - r - 1) := by
  have hr : r ≤ n := by omega
  have hnr : 1 ≤ n - r := by omega
  have hs := Nat.sub_add_cancel hr
  have hs1 := Nat.sub_add_cancel hnr
  nlinarith

/-- The middle term in (6.1) is eventually bounded by `5 / 2^n`. -/
theorem anchorMiddle_le_geometric (r n : ℕ) (h : 4 * r + 4 ≤ n) :
    5 * (2 : ℝ) ^ (r * n) / (2 : ℝ) ^ ((n - r) * (n - r - 1)) ≤
      5 / (2 : ℝ) ^ n := by
  have hexp := anchorMiddle_exponent_bound r n h
  have hpow : (2 : ℝ) ^ (r * n + n) ≤
      (2 : ℝ) ^ ((n - r) * (n - r - 1)) :=
    pow_le_pow_right₀ (by norm_num) hexp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [pow_add] at hpow
  nlinarith

/-- For `n >= 2`, the exponent in `epsilon_n` exceeds `2n` by at least `n`. -/
theorem epsilon_exponent_bound (n : ℕ) (hn : 2 ≤ n) :
    2 * n + n ≤ n * (2 * n - 1) := by
  have hsub : 2 * n - 1 + 1 = 2 * n := by omega
  nlinarith

/-- The error from Lemma 3.1 is bounded by the same geometric comparison
sequence. -/
theorem cylinderEnergyError_le_natCast_div_two_pow (n : ℕ) (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) /
        (2 : ℝ) ^ (n * (2 * n - 1)) ≤
      (n : ℝ) / (2 : ℝ) ^ n := by
  have hexp := epsilon_exponent_bound n hn
  have hpow : (2 : ℝ) ^ (2 * n + n) ≤
      (2 : ℝ) ^ (n * (2 * n - 1)) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n 1
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [pow_add] at hpow
  calc
    ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n =
        ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n) := by ring
    _ ≤ (n : ℝ) * (2 : ℝ) ^ (n * (2 * n - 1)) :=
      mul_le_mul hcast hpow (by positivity) (by positivity)

/-- The exact density is bounded by `n / 2^n` once `n` is nonzero. -/
theorem cylinderMean_le_natCast_div_two_pow (n : ℕ) (hn : 1 ≤ n) :
    cylinderMean n ≤ (n : ℝ) / (2 : ℝ) ^ n := by
  have hexp : n ≤ n * (2 * n - 1) := by
    have hsub : 2 * n - 1 + 1 = 2 * n := by omega
    nlinarith
  unfold cylinderMean
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hexp)

/-- The cylinder-union density is positive in every dimension used by the
counterexample. -/
theorem cylinderMean_pos (n : ℕ) (hn : 2 ≤ n) : 0 < cylinderMean n := by
  unfold cylinderMean
  positivity

/-- For `n >= 2`, the construction has density at most `1/2`. -/
theorem cylinderMean_le_half (n : ℕ) (hn : 2 ≤ n) :
    cylinderMean n ≤ (1 : ℝ) / 2 := by
  calc
    cylinderMean n ≤ (n : ℝ) / (2 : ℝ) ^ n :=
      cylinderMean_le_natCast_div_two_pow n (by omega)
    _ ≤ (1 : ℝ) / 2 := by
      have hnat : n ≤ 2 ^ (n - 1) := by
        have h := one_add_le_pow_of_two_add_nonneg (R := ℕ) (a := 1)
          (by omega) (n - 1)
        norm_num at h
        omega
      have hcast : (n : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
        exact_mod_cast hnat
      have hnid : n = (n - 1) + 1 := by omega
      have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
        conv_lhs => rw [hnid]
        rw [pow_succ]
      apply (div_le_iff₀ (by positivity)).2
      rw [hp]
      nlinarith

/-- The exact nonconstant energy `mu - mu^2` therefore carries at least the
fixed proportion `kappa = 1/2` of the mean. -/
theorem half_cylinderMean_le_nonconstantEnergy (n : ℕ) (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * cylinderMean n ≤ cylinderMean n - cylinderMean n ^ 2 := by
  have hpos := (cylinderMean_pos n hn).le
  have hhalf := cylinderMean_le_half n hn
  have hprod : 0 ≤ cylinderMean n * ((1 / 2 : ℝ) - cylinderMean n) :=
    mul_nonneg hpos (sub_nonneg.mpr hhalf)
  nlinarith

/-- Equation (2.4): the means of the explicit indicators tend to zero. -/
theorem tendsto_cylinderMean_atTop :
    Tendsto cylinderMean atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with n
    unfold cylinderMean
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact cylinderMean_le_natCast_div_two_pow n hn
  · exact tendsto_natCast_div_two_pow

/-- The middle term of (6.1) tends to zero for each fixed anchor complexity. -/
theorem tendsto_anchorMiddle_atTop (r : ℕ) :
    Tendsto (fun n : ℕ =>
      5 * (2 : ℝ) ^ (r * n) / (2 : ℝ) ^ ((n - r) * (n - r - 1)))
      atTop (𝓝 0) := by
  have hgeom : Tendsto (fun n : ℕ => 5 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    convert hp.const_mul 5 using 1
    · funext n
      rw [div_pow, one_pow, div_eq_mul_inv, one_div]
    · norm_num
  apply squeeze_zero'
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop (4 * r + 4)] with n hn
    exact anchorMiddle_le_geometric r n hn
  · exact hgeom

/-- The error term `epsilon_n` from Lemma 3.1 tends to zero. -/
theorem tendsto_cylinderEnergyError_atTop :
    Tendsto (fun n : ℕ =>
      ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) /
        (2 : ℝ) ^ (n * (2 * n - 1))) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact cylinderEnergyError_le_natCast_div_two_pow n hn
  · exact tendsto_natCast_div_two_pow

/-- The complete right side of (6.1) tends to zero for each fixed `r`. -/
theorem tendsto_cylinderAnchorError_atTop (r : ℕ) :
    Tendsto (cylinderAnchorError r) atTop (𝓝 0) := by
  have hfirst : Tendsto (fun n : ℕ => (r : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)
  have hmiddle := tendsto_anchorMiddle_atTop r
  have hlast := tendsto_cylinderEnergyError_atTop
  unfold cylinderAnchorError
  simpa only [add_zero] using (hfirst.add hmiddle).add hlast

end Grassmann.BilinearForms.Cylinders
