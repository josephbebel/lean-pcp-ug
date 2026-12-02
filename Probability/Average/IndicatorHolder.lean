import Probability.Average.WeightedFourthMoment

/-!
# Finite indicator Hölder inequality

For a Boolean predicate `S` on a finite type and `h : α → ℝ`, this file proves Hölder's
inequality in the fourth-power form `E[1_S h]⁴ ≤ E[1_S]³ E[h⁴]` (two applications of
Cauchy–Schwarz), and derives density lower bounds: if `1_S` correlates with `h` and the fourth
moment of `h` is bounded relative to its energy, then `E[1_S]` is bounded below.
-/

noncomputable section

namespace Probability

/-- The real indicator of a Boolean predicate on a finite type. -/
def boolIndicator {alpha : Type*} (S : alpha → Bool) : alpha → ℝ :=
  fun x => if S x then 1 else 0

/-- Hölder's inequality for a function restricted to a set, in fourth-power form:
`E[1_S h]⁴ ≤ E[1_S]³ E[h⁴]`. -/
theorem avg_boolIndicator_mul_pow_four_le
    {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (S : alpha → Bool) (h : alpha → ℝ) :
    avg (fun x => boolIndicator S x * h x) ^ 4 ≤
      avg (boolIndicator S) ^ 3 * avg (fun x => h x ^ 4) := by
  apply avg_weighted_mul_pow_four_le_unweighted
  · intro x
    by_cases hx : S x <;> simp [boolIndicator, hx]
  · intro x
    by_cases hx : S x <;> simp [boolIndicator, hx]

/-- If `μ = E[1_S] > 0`, `0 ≤ κ` and `κ μ ≤ E[1_S h]`, then `κ⁴ μ ≤ E[h⁴]`. -/
theorem kappa_pow_four_mul_density_le_avg_pow_four
    {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (S : alpha → Bool) (h : alpha → ℝ) (kappa : ℝ)
    (hkappa : 0 ≤ kappa) (hdensity : 0 < avg (boolIndicator S))
    (hcorrelation : kappa * avg (boolIndicator S) ≤
      avg (fun x => boolIndicator S x * h x)) :
    kappa ^ 4 * avg (boolIndicator S) ≤ avg (fun x => h x ^ 4) := by
  let density := avg (boolIndicator S)
  let correlation := avg (fun x => boolIndicator S x * h x)
  have hbase : 0 ≤ kappa * density := mul_nonneg hkappa hdensity.le
  have hpower : (kappa * density) ^ 4 ≤ correlation ^ 4 :=
    pow_le_pow_left₀ hbase hcorrelation 4
  have hholder := avg_boolIndicator_mul_pow_four_le S h
  have hcombined : (kappa * density) ^ 4 ≤
      density ^ 3 * avg (fun x => h x ^ 4) := le_trans hpower hholder
  have hrewrite : (kappa * density) ^ 4 =
      density ^ 3 * (kappa ^ 4 * density) := by ring
  rw [hrewrite] at hcombined
  exact le_of_mul_le_mul_left hcombined (pow_pos hdensity 3)

/-- A bounded relative fourth moment forces a density lower bound: if `μ = E[1_S] > 0`,
`0 ≤ κ`, `κ μ ≤ E[1_S h]`, `E[h⁴] ≤ C W²` with `C > 0` and `0 ≤ W ≤ μ`, then `κ⁴ / C ≤ μ`. -/
theorem density_lower_bound_of_relative_fourth_moment
    {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (S : alpha → Bool) (h : alpha → ℝ) (kappa C W : ℝ)
    (hkappa : 0 ≤ kappa) (hdensity : 0 < avg (boolIndicator S))
    (hcorrelation : kappa * avg (boolIndicator S) ≤
      avg (fun x => boolIndicator S x * h x))
    (hfourth : avg (fun x => h x ^ 4) ≤ C * W ^ 2)
    (hW : W ≤ avg (boolIndicator S)) (hC : 0 < C) (hWNonneg : 0 ≤ W) :
    kappa ^ 4 / C ≤ avg (boolIndicator S) := by
  have hlower := kappa_pow_four_mul_density_le_avg_pow_four
    S h kappa hkappa hdensity hcorrelation
  have hWsq : W ^ 2 ≤ avg (boolIndicator S) ^ 2 :=
    pow_le_pow_left₀ hWNonneg hW 2
  have hbound : kappa ^ 4 * avg (boolIndicator S) ≤
      C * avg (boolIndicator S) ^ 2 := by
    calc
      kappa ^ 4 * avg (boolIndicator S) ≤ avg (fun x => h x ^ 4) := hlower
      _ ≤ C * W ^ 2 := hfourth
      _ ≤ C * avg (boolIndicator S) ^ 2 :=
        mul_le_mul_of_nonneg_left hWsq hC.le
  apply (div_le_iff₀ hC).2
  have hdensityNonneg : 0 ≤ avg (boolIndicator S) := hdensity.le
  nlinarith

/-- Density lower bound, projection form. Let `μ = E[1_S] > 0` and `0 ≤ κ`. If
`E[1_S h] = E[h²]` (as for an orthogonal projection `h` of `1_S`), `κ μ ≤ E[h²] ≤ μ`, and
`E[h⁴] ≤ C E[h²]²` with `C > 0`, then `κ⁴ / C ≤ μ`. -/
theorem density_lower_bound_of_projection_energy_and_bounded_kurtosis
    {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (S : alpha → Bool) (h : alpha → ℝ) (kappa C : ℝ)
    (hkappa : 0 ≤ kappa) (hdensity : 0 < avg (boolIndicator S))
    (hprojection : avg (fun x => boolIndicator S x * h x) =
      avg (fun x => h x ^ 2))
    (henergy : kappa * avg (boolIndicator S) ≤ avg (fun x => h x ^ 2))
    (henergyUpper : avg (fun x => h x ^ 2) ≤ avg (boolIndicator S))
    (hfourth : avg (fun x => h x ^ 4) ≤ C * avg (fun x => h x ^ 2) ^ 2)
    (hC : 0 < C) :
    kappa ^ 4 / C ≤ avg (boolIndicator S) := by
  apply density_lower_bound_of_relative_fourth_moment
    S h kappa C (avg (fun x => h x ^ 2)) hkappa hdensity
  · rw [hprojection]
    exact henergy
  · exact hfourth
  · exact henergyUpper
  · exact hC
  · apply avg_nonneg
    intro x
    exact sq_nonneg (h x)

end Probability
