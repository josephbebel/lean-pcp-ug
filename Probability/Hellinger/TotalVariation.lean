import Probability.Hellinger.SqrtScalarGap

/-!
# Hellinger overlap controls finite total variation

The finite inequality

`∑ a, |μ a - ν a| ≤ 2 * sqrt (2 * (1 - H(μ,ν)))`

for probability mass functions `μ,ν` on a finite type, where
`H(μ,ν) = ∑ a, sqrt (μ a * ν a)`, together with its positive-part form
`∑ a, (μ a - ν a)⁺ ≤ sqrt (2 * (1 - H(μ,ν)))`.
-/

open scoped BigOperators

noncomputable section

namespace Probability
namespace Hellinger

variable {A : Type*} [Fintype A]

/-- Finite `L¹` distance between two mass functions. -/
def l1Distance (μ ν : A → ℝ) : ℝ :=
  ∑ a : A, |μ a - ν a|

/-- Positive part of a real number. -/
def positivePart (x : ℝ) : ℝ :=
  max x 0

/-- `L¹` distance is nonnegative. -/
theorem l1Distance_nonneg (μ ν : A → ℝ) : 0 ≤ l1Distance μ ν := by
  unfold l1Distance
  exact Finset.sum_nonneg fun a _ => abs_nonneg _

omit [Fintype A] in
/-- `x⁺ = (|x| + x) / 2`. -/
theorem positivePart_eq_abs_add_self_div_two (x : ℝ) :
    positivePart x = (|x| + x) / 2 := by
  unfold positivePart
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx]
    ring
  · have hxle : x ≤ 0 := le_of_lt (not_le.mp hx)
    rw [max_eq_right hxle, abs_of_nonpos hxle]
    ring

omit [Fintype A] in
/-- The positive part is bounded by absolute value. -/
theorem positivePart_le_abs (x : ℝ) : positivePart x ≤ |x| := by
  rw [positivePart_eq_abs_add_self_div_two]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    ring_nf
    exact le_rfl
  · have hxle : x ≤ 0 := le_of_lt (not_le.mp hx)
    rw [abs_of_nonpos hxle]
    linarith

/-- Positive-part mass is bounded by `L¹` distance. -/
theorem sum_positivePart_sub_le_l1Distance (μ ν : A → ℝ) :
    ∑ a : A, positivePart (μ a - ν a) ≤ l1Distance μ ν := by
  unfold l1Distance
  exact Finset.sum_le_sum fun a _ => positivePart_le_abs (μ a - ν a)

/-- For equal total mass, positive-part mass is exactly half of `L¹` distance. -/
theorem sum_positivePart_sub_eq_half_l1Distance
    (μ ν : A → ℝ) (hsum : ∑ a : A, μ a = ∑ a : A, ν a) :
    ∑ a : A, positivePart (μ a - ν a) = l1Distance μ ν / 2 := by
  have hdiff : ∑ a : A, (μ a - ν a) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    ring
  calc
    ∑ a : A, positivePart (μ a - ν a)
        = ∑ a : A, ((|μ a - ν a| + (μ a - ν a)) / 2) := by
            apply Finset.sum_congr rfl
            intro a _
            exact positivePart_eq_abs_add_self_div_two (μ a - ν a)
    _ = ((∑ a : A, |μ a - ν a|) + ∑ a : A, (μ a - ν a)) / 2 := by
            simp only [div_eq_mul_inv]
            rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = l1Distance μ ν / 2 := by
            rw [hdiff]
            unfold l1Distance
            ring

omit [Fintype A] in
/-- `|μ a - ν a| = |√(μ a) - √(ν a)| (√(μ a) + √(ν a))` for nonnegative masses. -/
theorem abs_sub_eq_abs_sqrt_sub_mul_sqrt_add
    (μ ν : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a) (a : A) :
    |μ a - ν a| =
      |Real.sqrt (μ a) - Real.sqrt (ν a)| * (Real.sqrt (μ a) + Real.sqrt (ν a)) := by
  have hsum_nonneg : 0 ≤ Real.sqrt (μ a) + Real.sqrt (ν a) := by positivity
  calc
    |μ a - ν a|
        = |(Real.sqrt (μ a)) ^ 2 - (Real.sqrt (ν a)) ^ 2| := by
            rw [Real.sq_sqrt (hμ a), Real.sq_sqrt (hν a)]
    _ = |(Real.sqrt (μ a) - Real.sqrt (ν a)) *
          (Real.sqrt (μ a) + Real.sqrt (ν a))| := by ring_nf
    _ = |Real.sqrt (μ a) - Real.sqrt (ν a)| *
          |Real.sqrt (μ a) + Real.sqrt (ν a)| := by rw [abs_mul]
    _ = |Real.sqrt (μ a) - Real.sqrt (ν a)| *
          (Real.sqrt (μ a) + Real.sqrt (ν a)) := by
            rw [abs_of_nonneg hsum_nonneg]

omit [Fintype A] in
/-- Squared distance between square roots equals `μ + ν - 2 sqrt(μν)`. -/
theorem sqrt_sub_sq_eq (μ ν : A → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a) (a : A) :
    (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 =
      μ a + ν a - 2 * Real.sqrt (μ a * ν a) := by
  have hroot : Real.sqrt (μ a * ν a) = Real.sqrt (μ a) * Real.sqrt (ν a) := by
    rw [Real.sqrt_mul (hμ a) (ν a)]
  calc
    (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2
        = (Real.sqrt (μ a)) ^ 2 + (Real.sqrt (ν a)) ^ 2
            - 2 * (Real.sqrt (μ a) * Real.sqrt (ν a)) := by ring
    _ = μ a + ν a - 2 * Real.sqrt (μ a * ν a) := by
        rw [Real.sq_sqrt (hμ a), Real.sq_sqrt (hν a), hroot]

/-- For probability masses, `∑ a, (√(μ a) - √(ν a))² = 2 - 2 H(μ, ν)`. -/
theorem sum_sqrt_sub_sq_eq_two_sub_two_hellinger
    (μ ν : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a = 1) (hν_sum : ∑ a : A, ν a = 1) :
    ∑ a : A, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 =
      2 - 2 * hellingerOverlap μ ν := by
  calc
    ∑ a : A, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2
        = ∑ a : A, (μ a + ν a - 2 * Real.sqrt (μ a * ν a)) := by
            apply Finset.sum_congr rfl
            intro a _
            exact sqrt_sub_sq_eq μ ν hμ hν a
    _ = (∑ a : A, μ a) + (∑ a : A, ν a)
          - 2 * (∑ a : A, Real.sqrt (μ a * ν a)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 - 2 * hellingerOverlap μ ν := by
            rw [hμ_sum, hν_sum]
            unfold hellingerOverlap
            ring

/-- For probability masses, `∑ a, (√(μ a) + √(ν a))² = 2 + 2 H(μ, ν)`. -/
theorem sum_sqrt_add_sq_eq_two_add_two_hellinger
    (μ ν : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a = 1) (hν_sum : ∑ a : A, ν a = 1) :
    ∑ a : A, (Real.sqrt (μ a) + Real.sqrt (ν a)) ^ 2 =
      2 + 2 * hellingerOverlap μ ν := by
  have hsummand : ∀ a : A,
      (Real.sqrt (μ a) + Real.sqrt (ν a)) ^ 2 =
        μ a + ν a + 2 * Real.sqrt (μ a * ν a) := by
    intro a
    have hroot : Real.sqrt (μ a * ν a) = Real.sqrt (μ a) * Real.sqrt (ν a) := by
      rw [Real.sqrt_mul (hμ a) (ν a)]
    calc
      (Real.sqrt (μ a) + Real.sqrt (ν a)) ^ 2
          = (Real.sqrt (μ a)) ^ 2 + (Real.sqrt (ν a)) ^ 2
              + 2 * (Real.sqrt (μ a) * Real.sqrt (ν a)) := by ring
      _ = μ a + ν a + 2 * Real.sqrt (μ a * ν a) := by
          rw [Real.sq_sqrt (hμ a), Real.sq_sqrt (hν a), hroot]
  calc
    ∑ a : A, (Real.sqrt (μ a) + Real.sqrt (ν a)) ^ 2
        = ∑ a : A, (μ a + ν a + 2 * Real.sqrt (μ a * ν a)) := by
            apply Finset.sum_congr rfl
            intro a _
            exact hsummand a
    _ = (∑ a : A, μ a) + (∑ a : A, ν a)
          + 2 * (∑ a : A, Real.sqrt (μ a * ν a)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 + 2 * hellingerOverlap μ ν := by
            rw [hμ_sum, hν_sum]
            unfold hellingerOverlap
            ring

/--
Finite Hellinger-to-total-variation inequality in squared form:
`‖μ-ν‖₁² ≤ 8 * (1 - H(μ,ν))`.
-/
theorem l1Distance_sq_le_eight_mul_one_sub_hellinger
    (μ ν : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a = 1) (hν_sum : ∑ a : A, ν a = 1) :
    (l1Distance μ ν) ^ 2 ≤ 8 * (1 - hellingerOverlap μ ν) := by
  classical
  let f : A → ℝ := fun a => |Real.sqrt (μ a) - Real.sqrt (ν a)|
  let g : A → ℝ := fun a => Real.sqrt (μ a) + Real.sqrt (ν a)
  have hpoint : ∀ a, |μ a - ν a| = f a * g a := by
    intro a
    exact abs_sub_eq_abs_sqrt_sub_mul_sqrt_add μ ν hμ hν a
  have hdist :
      l1Distance μ ν = ∑ a : A, f a * g a := by
    unfold l1Distance
    apply Finset.sum_congr rfl
    intro a _
    exact hpoint a
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A) f g
  rw [← hdist] at hcs
  have hf_sq :
      ∑ a : A, f a ^ 2 = 2 - 2 * hellingerOverlap μ ν := by
    unfold f
    calc
      ∑ a : A, |Real.sqrt (μ a) - Real.sqrt (ν a)| ^ 2
          = ∑ a : A, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 := by
              apply Finset.sum_congr rfl
              intro a _
              exact sq_abs _
      _ = 2 - 2 * hellingerOverlap μ ν :=
              sum_sqrt_sub_sq_eq_two_sub_two_hellinger μ ν hμ hν hμ_sum hν_sum
  have hg_sq :
      ∑ a : A, g a ^ 2 = 2 + 2 * hellingerOverlap μ ν := by
    unfold g
    exact sum_sqrt_add_sq_eq_two_add_two_hellinger μ ν hμ hν hμ_sum hν_sum
  rw [hf_sq, hg_sq] at hcs
  have hH_le_one : hellingerOverlap μ ν ≤ 1 :=
    hellingerOverlap_le_one μ ν hμ hν (le_of_eq hμ_sum) (le_of_eq hν_sum)
  have hA_nonneg : 0 ≤ 2 - 2 * hellingerOverlap μ ν := by linarith
  have hB_le_four : 2 + 2 * hellingerOverlap μ ν ≤ 4 := by linarith
  have hprod :
      (2 - 2 * hellingerOverlap μ ν) * (2 + 2 * hellingerOverlap μ ν)
        ≤ 8 * (1 - hellingerOverlap μ ν) := by
    calc
      (2 - 2 * hellingerOverlap μ ν) * (2 + 2 * hellingerOverlap μ ν)
          ≤ (2 - 2 * hellingerOverlap μ ν) * 4 :=
            mul_le_mul_of_nonneg_left hB_le_four hA_nonneg
      _ = 8 * (1 - hellingerOverlap μ ν) := by ring
  exact le_trans hcs hprod

/--
Finite Hellinger-to-total-variation inequality:
`‖μ-ν‖₁ ≤ 2 * sqrt (2 * (1 - H(μ,ν)))`.
-/
theorem l1Distance_le_two_sqrt_two_mul_sqrt_one_sub_hellinger
    (μ ν : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a = 1) (hν_sum : ∑ a : A, ν a = 1) :
    l1Distance μ ν ≤ 2 * Real.sqrt (2 * (1 - hellingerOverlap μ ν)) := by
  have hsq := l1Distance_sq_le_eight_mul_one_sub_hellinger μ ν hμ hν hμ_sum hν_sum
  have hdist_nonneg : 0 ≤ l1Distance μ ν := l1Distance_nonneg μ ν
  have hH_le_one : hellingerOverlap μ ν ≤ 1 :=
    hellingerOverlap_le_one μ ν hμ hν (le_of_eq hμ_sum) (le_of_eq hν_sum)
  have hinside_nonneg : 0 ≤ 2 * (1 - hellingerOverlap μ ν) := by nlinarith
  rw [← Real.sqrt_sq hdist_nonneg]
  refine le_trans (Real.sqrt_le_sqrt hsq) ?_
  have hsqrt_eq :
      Real.sqrt (8 * (1 - hellingerOverlap μ ν)) =
        2 * Real.sqrt (2 * (1 - hellingerOverlap μ ν)) := by
    calc
      Real.sqrt (8 * (1 - hellingerOverlap μ ν))
          = Real.sqrt (4 * (2 * (1 - hellingerOverlap μ ν))) := by ring_nf
      _ = Real.sqrt 4 * Real.sqrt (2 * (1 - hellingerOverlap μ ν)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)
              (2 * (1 - hellingerOverlap μ ν))]
      _ = 2 * Real.sqrt (2 * (1 - hellingerOverlap μ ν)) := by norm_num
  rw [hsqrt_eq]

/--
For probability masses, the positive-part mass `∑ a, (μ a - ν a)⁺`, which is half the `L¹`
distance, is at most `√(2 (1 - H(μ, ν)))`.
-/
theorem sum_positivePart_sub_le_sqrt_two_mul_one_sub_hellinger
    (μ ν : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a = 1) (hν_sum : ∑ a : A, ν a = 1) :
    ∑ a : A, positivePart (μ a - ν a)
      ≤ Real.sqrt (2 * (1 - hellingerOverlap μ ν)) := by
  have hhalf := sum_positivePart_sub_eq_half_l1Distance μ ν (by rw [hμ_sum, hν_sum])
  have hl1 := l1Distance_le_two_sqrt_two_mul_sqrt_one_sub_hellinger
    μ ν hμ hν hμ_sum hν_sum
  rw [hhalf]
  linarith

end Hellinger
end Probability

end
