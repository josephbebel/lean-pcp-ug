import Invariance.MOO.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar inequalities for Kindler–O'Donnell Proposition 3.13

Real-variable inequalities used in the proof of `ternary_hypercontractive`, Proposition 3.13 of
G. Kindler and R. O'Donnell, *Gaussian noise sensitivity and Fourier tails*:

* `rademacher_two_point_moment_le`: the sharp two-point (Rademacher) Bonami inequality in moment
  form, `(|a - c|^q + |a + c|^q)/2 ≤ (a² + (q-1)c²)^{q/2}` for `q ≥ 2`
  (from `Invariance.MOO.rademacher_affine_bonami`);
* `ternary_param_le`: the parameter inequality
  `(1 + γ/2) · ((1-γ)^{1/4})² · (1-γ)^{2/(2+γ/2)} ≤ 1 - γ` for `γ ∈ [0,1]`, i.e.
  `(q-1) η² ‖w₀‖_q² ≤ ‖w₀‖₂²` at `q = 2 + γ/2`, `η = (1-γ)^{1/4}` (the paper's
  `η ≤ (q-1)^{-1/2} ‖w₀‖₂/‖w₀‖_q` with `c = ½`).  It reduces to
  `2(4+γ) log(1+γ/2) + (4-γ) log(1-γ) ≤ 0`, proved from `log(1+x) ≤ x(x+2)/(2(x+1))` and
  `-log(1-γ) ≥ γ + γ²/2`.
-/

open Invariance.MOO

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube
namespace TernaryScalar

/-- `log(1+x) ≤ x(x+2)/(2(x+1))` for `x ≥ 0`. -/
theorem log_one_add_le_pade {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x * (x + 2) / (2 * (x + 1)) := by
  have hy_nonneg : 0 ≤ x / (x + 2) := by positivity
  have hy_lt_one : x / (x + 2) < 1 := by
    rw [div_lt_one]
    · linarith
    · linarith
  have h := Real.log_div_le_sum_range_add hy_nonneg hy_lt_one 1
  have hlog : Real.log ((1 + x / (x + 2)) / (1 - x / (x + 2))) = Real.log (1 + x) := by
    congr 1
    field_simp
    ring
  calc
    Real.log (1 + x) =
        2 * (1 / 2 * Real.log ((1 + x / (x + 2)) / (1 - x / (x + 2)))) := by
          rw [hlog]
          ring
    _ ≤ 2 * ((∑ i ∈ Finset.range 1, (x / (x + 2)) ^ (2 * i + 1) /
          (2 * i + 1)) +
        (x / (x + 2)) ^ (2 * 1 + 1) / (1 - (x / (x + 2)) ^ 2)) := by
          nlinarith
    _ = x * (x + 2) / (2 * (x + 1)) := by
          have hx2 : x + 2 ≠ 0 := by positivity
          have hx1 : x + 1 ≠ 0 := by positivity
          have hden_rewrite :
              1 - (x / (x + 2)) ^ 2 = ((x + 2) ^ 2 - x ^ 2) / (x + 2) ^ 2 := by
            field_simp [hx2]
          norm_num [Finset.sum_range_succ]
          rw [hden_rewrite]
          rw [show (x + 2) ^ 2 - x ^ 2 = 4 * (x + 1) by ring]
          field_simp [hx2, hx1]
          ring

/-- `-log(1-x) ≥ x + x²/2` for `0 ≤ x < 1`. -/
theorem add_sq_div_two_le_neg_log_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    x + x ^ 2 / 2 ≤ -Real.log (1 - x) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h0])
  have := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  norm_num [Finset.sum_range_succ] at this
  linarith

/-- `2(4+γ) log(1+γ/2) + (4-γ) log(1-γ) ≤ 0` for `0 ≤ γ < 1`. -/
theorem key_log_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    2 * (4 + γ) * Real.log (1 + γ / 2) + (4 - γ) * Real.log (1 - γ) ≤ 0 := by
  have hA := log_one_add_le_pade (x := γ / 2) (by positivity)
  have hB := add_sq_div_two_le_neg_log_one_sub h0 h1
  have hA' : Real.log (1 + γ / 2) ≤ γ * (γ + 4) / (4 * (γ + 2)) := by
    convert hA using 1
    field_simp
    ring
  have hpos : 0 < 2 * (γ + 2) := by linarith
  have h1' : 2 * (4 + γ) * Real.log (1 + γ / 2) ≤ γ * (4 + γ) ^ 2 / (2 * (γ + 2)) := by
    have := mul_le_mul_of_nonneg_left hA' (by linarith : (0 : ℝ) ≤ 2 * (4 + γ))
    convert this using 1
    field_simp
    ring
  have h2' : (4 - γ) * Real.log (1 - γ) ≤ -(4 - γ) * (γ + γ ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ 4 - γ)
    linarith
  have h3 : γ * (4 + γ) ^ 2 / (2 * (γ + 2)) ≤ (4 - γ) * (γ + γ ^ 2 / 2) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg h0 (sub_nonneg.2 h1.le)]
  linarith

/-- The parameter inequality for Proposition 3.13 (`c = ½`):
`(1 + γ/2) · ((1-γ)^{1/4})² · (1-γ)^{2/(2+γ/2)} ≤ 1 - γ`. -/
theorem ternary_param_le {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (1 + γ / 2) * ((1 - γ) ^ (1 / 4 : ℝ)) ^ 2 * (1 - γ) ^ (2 / (2 + γ / 2)) ≤ 1 - γ := by
  obtain ⟨h0, h1⟩ := hγ
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp
  set t := 1 - γ with ht
  have htpos : 0 < t := by linarith
  have hq : (0 : ℝ) < 2 + γ / 2 := by linarith
  have hsq : ((t) ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
    norm_num
  rw [hsq, mul_assoc, ← Real.rpow_add htpos]
  -- `t = t^{1/2 + 2/q} * t^{1/2 - 2/q}`, and `1 + γ/2 ≤ t^{1/2 - 2/q}`.
  have hsplit : t = t ^ (1 / 2 + 2 / (2 + γ / 2)) * t ^ (1 / 2 - 2 / (2 + γ / 2)) := by
    rw [← Real.rpow_add htpos]
    norm_num
  have hkey : 1 + γ / 2 ≤ t ^ (1 / 2 - 2 / (2 + γ / 2)) := by
    rw [Real.rpow_def_of_pos htpos]
    have hpos : 0 < 1 + γ / 2 := by linarith
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    have hL := key_log_le h0 hlt
    have hexp : 1 / 2 - 2 / (2 + γ / 2) = (γ - 4) / (2 * (4 + γ)) := by
      field_simp
      ring
    rw [hexp]
    rw [show Real.log t * ((γ - 4) / (2 * (4 + γ)))
        = ((γ - 4) * Real.log t) / (2 * (4 + γ)) by ring]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hpow_nonneg : 0 ≤ t ^ (1 / 2 + 2 / (2 + γ / 2)) := Real.rpow_nonneg htpos.le _
  calc (1 + γ / 2) * t ^ (1 / 2 + 2 / (2 + γ / 2))
      = t ^ (1 / 2 + 2 / (2 + γ / 2)) * (1 + γ / 2) := by ring
    _ ≤ t ^ (1 / 2 + 2 / (2 + γ / 2)) * t ^ (1 / 2 - 2 / (2 + γ / 2)) :=
        mul_le_mul_of_nonneg_left hkey hpow_nonneg
    _ = t := hsplit.symm

/-- Sharp two-point Bonami inequality in moment form: for `q ≥ 2`,
`(|a - c|^q + |a + c|^q)/2 ≤ (a² + (q-1)c²)^{q/2}`. -/
theorem rademacher_two_point_moment_le {q : ℝ} (hq : 2 ≤ q) (a c : ℝ) :
    (|a - c| ^ q + |a + c| ^ q) / 2 ≤ (a ^ 2 + (q - 1) * c ^ 2) ^ (q / 2) := by
  have hq1 : 0 < q - 1 := by linarith
  have hqpos : 0 < q := by linarith
  set e : ℝ := (q - 1) ^ (-(1 / 2 : ℝ)) with he
  set b' : ℝ := c * Real.sqrt (q - 1) with hb'
  have he0 : 0 ≤ e := Real.rpow_nonneg hq1.le _
  have heb : e * b' = c := by
    rw [hb', he, Real.sqrt_eq_rpow, mul_comm c, ← mul_assoc, ← Real.rpow_add hq1]
    norm_num
  have hbon := rademacher_affine_bonami hq he0 le_rfl a b'
  unfold lpNormReal at hbon
  rw [lpMomentReal_affine_rademacher, l2Norm_uniformBoolMass_affine_rademacher, heb] at hbon
  set M := (|a - c| ^ q + |a + c| ^ q) / 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hb2 : b' ^ (2 : ℕ) = (q - 1) * c ^ 2 := by
    rw [hb', mul_pow, Real.sq_sqrt hq1.le]; ring
  rw [hb2] at hbon
  have hS0 : 0 ≤ a ^ (2 : ℕ) + (q - 1) * c ^ 2 := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) hbon hqpos.le
  change (M ^ q⁻¹) ^ q ≤ _ at hpow
  rw [← Real.rpow_mul hM0, inv_mul_cancel₀ hqpos.ne', Real.rpow_one,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hS0] at hpow
  simpa [div_eq_mul_inv, mul_comm] using hpow

end TernaryScalar
end Cube
end Gaussian.KindlerODonnell
