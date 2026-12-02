import Invariance.FKMW.SimilarSlices.Cube.MeanHalf
import Invariance.FKMW.SimilarSlices.Cube.FourthMoment
import Boolean.Hypercontractivity.LowDegreeFourthMoment
open Finset

/-!
# Low-degree `2 → 4` bounds on the uniform cube

For a function `g` on the uniform cube whose Fourier coefficients `Cube.fhat g S` vanish for
`|S| > d`, the Bonami-type bound `E|g|⁴ ≤ 9^d (E g²)²`
(`Cube.avg_abs_pow_four_le_nine_pow_mul_avg_abs_sq_sq_of_fhat_degree_le`) and its consequence
`(E|g|³)² ≤ 9^d (E g²)³` (by Cauchy–Schwarz), restated with `cubeMeanP n (1/2)` and as integrals
against `cubeBool n (1/2)`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace SimilarSlices
open Boolean

variable {n : ℕ}

noncomputable section

open CubeMeasure

/-- For `g` of degree at most `d`, `E_{μ_{1/2}}|g|⁴ ≤ 9^d · (E_{μ_{1/2}}|g|²)²`. -/
lemma cubeMeanP_half_abs_pow_four_le_nine_pow_mul_sq_cubeMeanP_abs_sq_of_fhat_degree_le
    (g : (Fin n → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → Cube.fhat g S = 0) :
    cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ))
      ≤ ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 2 := by
  have hcube :
      Cube.avg (ι := Fin n) (fun x => |g x| ^ (4 : ℕ))
        ≤ ((9 : ℝ) ^ d) * (Cube.avg (ι := Fin n) (fun x => (|g x|) ^ (2 : ℕ))) ^ 2 :=
    Cube.avg_abs_pow_four_le_nine_pow_mul_avg_abs_sq_sq_of_fhat_degree_le
      (ι := Fin n) g d hdeg
  have hleft :
      cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ))
        = Cube.avg (ι := Fin n) (fun x => |g x| ^ (4 : ℕ)) :=
    cubeMeanP_half_eq_Cube_avg (n := n) (fun x => |g x| ^ (4 : ℕ))
  have hright :
      cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))
        = Cube.avg (ι := Fin n) (fun x => (|g x|) ^ (2 : ℕ)) :=
    cubeMeanP_half_eq_Cube_avg (n := n) (fun x => (|g x|) ^ (2 : ℕ))
  calc
    cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ))
        = Cube.avg (ι := Fin n) (fun x => |g x| ^ (4 : ℕ)) := hleft
    _ ≤ ((9 : ℝ) ^ d) * (Cube.avg (ι := Fin n) (fun x => (|g x|) ^ (2 : ℕ))) ^ 2 := hcube
    _ = ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 2 := by
          rw [hright]

/-- For `g` of degree at most `d`, `∫ |g|⁴ ≤ 9^d · (∫ |g|²)²` against `cubeBool n (1/2)`. -/
lemma integral_cubeBool_half_abs_pow_four_le_nine_pow_mul_sq_integral_abs_sq_of_fhat_degree_le
    (g : (Fin n → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → Cube.fhat g S = 0) :
    (∫ x, |g x| ^ (4 : ℕ) ∂(cubeBool n (1 / 2 : ℝ)))
      ≤ ((9 : ℝ) ^ d) *
          ((∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2) := by
  have hmean :
      cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ))
        ≤ ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 2 :=
    cubeMeanP_half_abs_pow_four_le_nine_pow_mul_sq_cubeMeanP_abs_sq_of_fhat_degree_le
      (n := n) g d hdeg
  have hhalf_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hhalf_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hleft :
      cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ))
        = (∫ x, |g x| ^ (4 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := (1 / 2 : ℝ))
      hhalf_nonneg hhalf_le_one (fun x => |g x| ^ (4 : ℕ))
  have hright :
      cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))
        = (∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := (1 / 2 : ℝ))
      hhalf_nonneg hhalf_le_one (fun x => (|g x|) ^ (2 : ℕ))
  calc
    (∫ x, |g x| ^ (4 : ℕ) ∂(cubeBool n (1 / 2 : ℝ)))
        = cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ)) := by
            rw [hleft]
    _ ≤ ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 2 := hmean
    _ = ((9 : ℝ) ^ d) *
          ((∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2) := by
            rw [hright]

/-- For `g` of degree at most `d`, `(E_{μ_{1/2}}|g|³)² ≤ 9^d · (E_{μ_{1/2}}|g|²)³`. -/
lemma cubeMeanP_half_abs_pow_three_sq_le_nine_pow_mul_cubeMeanP_abs_sq_cubed_of_fhat_degree_le
    (g : (Fin n → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → Cube.fhat g S = 0) :
    (cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (3 : ℕ))) ^ 2
      ≤ ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 3 := by
  have h3 :
      (cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (3 : ℕ))) ^ 2
        ≤ (cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ))) *
            (cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ))) := by
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have hhalf_lt_one : (1 / 2 : ℝ) < 1 := by norm_num
    exact cubeMeanP_abs_pow_three_sq_le_mul_cubeMeanP_pow_two_abs_pow_four
      (n := n) (p := (1 / 2 : ℝ)) hhalf_pos hhalf_lt_one g
  have h4 :
      cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ))
        ≤ ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 2 :=
    cubeMeanP_half_abs_pow_four_le_nine_pow_mul_sq_cubeMeanP_abs_sq_of_fhat_degree_le
      (n := n) g d hdeg
  have h2eq :
      cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ))
        = cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ)) := by
    unfold cubeMeanP
    refine Finset.sum_congr rfl ?_
    intro x hx
    congr 1
    exact (sq_abs _).symm
  have h2nonneg :
      0 ≤ cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ)) := by
    unfold cubeMeanP
    refine Finset.sum_nonneg ?_
    intro x hx
    have hweight_nonneg :
        0 ≤ ∏ i : Fin n, (if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ))) := by
      exact cubeWeight_nonneg n (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) x
    exact mul_nonneg (sq_nonneg _) hweight_nonneg
  calc
    (cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (3 : ℕ))) ^ 2
        ≤ (cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ))) *
            (cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (4 : ℕ))) := h3
    _ ≤ (cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ))) *
          (((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 2) := by
          exact mul_le_mul_of_nonneg_left h4 h2nonneg
    _ = ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 3 := by
          rw [h2eq]
          ring

/-- For `g` of degree at most `d`, `(∫ |g|³)² ≤ 9^d · (∫ |g|²)³` against `cubeBool n (1/2)`. -/
lemma integral_cubeBool_half_abs_pow_three_sq_le_nine_pow_mul_integral_abs_sq_cubed_of_fhat_degree_le
    (g : (Fin n → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → Cube.fhat g S = 0) :
    ((∫ x, |g x| ^ (3 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2)
      ≤ ((9 : ℝ) ^ d) *
          ((∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 3) := by
  have hmean :
      (cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (3 : ℕ))) ^ 2
        ≤ ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ))) ^ 3 := by
    have hmean0 :
        (cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (3 : ℕ))) ^ 2
          ≤ ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ))) ^ 3 :=
      cubeMeanP_half_abs_pow_three_sq_le_nine_pow_mul_cubeMeanP_abs_sq_cubed_of_fhat_degree_le
        (n := n) g d hdeg
    simpa using hmean0
  have hhalf_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hhalf_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hleft :
      cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (3 : ℕ))
        = (∫ x, |g x| ^ (3 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := (1 / 2 : ℝ))
      hhalf_nonneg hhalf_le_one (fun x => |g x| ^ (3 : ℕ))
  have hright :
      cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ))
        = (∫ x, g x ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := (1 / 2 : ℝ))
      hhalf_nonneg hhalf_le_one (fun x => g x ^ (2 : ℕ))
  calc
    ((∫ x, |g x| ^ (3 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2)
        = (cubeMeanP n (1 / 2 : ℝ) (fun x => |g x| ^ (3 : ℕ))) ^ 2 := by
            rw [hleft]
    _ ≤ ((9 : ℝ) ^ d) * (cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ))) ^ 3 := hmean
    _ = ((9 : ℝ) ^ d) * ((∫ x, g x ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 3) := by
          rw [hright]
    _ = ((9 : ℝ) ^ d) * ((∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 3) := by
          congr 1
          congr 1
          congr 1
          ext x
          exact (sq_abs _).symm

/-- For `g` of degree at most `d`, `(∫ |g|³ d(cubeBool n (1/2)))² ≤ 9^d · (cubeL2Sq n (1/2) g)³`. -/
lemma integral_cubeBool_half_abs_pow_three_sq_le_nine_pow_mul_cubeL2Sq_cubed_of_fhat_degree_le
    (g : (Fin n → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → Cube.fhat g S = 0) :
    ((∫ x, |g x| ^ (3 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2)
      ≤ ((9 : ℝ) ^ d) * (cubeL2Sq n (1 / 2 : ℝ) g) ^ 3 := by
  have hsq :
      ((∫ x, |g x| ^ (3 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2)
        ≤ ((9 : ℝ) ^ d) *
            ((∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 3) :=
    integral_cubeBool_half_abs_pow_three_sq_le_nine_pow_mul_integral_abs_sq_cubed_of_fhat_degree_le
      (n := n) g d hdeg
  have hright :
      (∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) = cubeL2Sq n (1 / 2 : ℝ) g := by
    have hhalf_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    have hhalf_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num
    calc
      (∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ)))
          = cubeMeanP n (1 / 2 : ℝ) (fun x => (|g x|) ^ (2 : ℕ)) := by
              symm
              exact cubeMeanP_eq_integral_cubeBool (n := n) (p := (1 / 2 : ℝ))
                hhalf_nonneg hhalf_le_one (fun x => (|g x|) ^ (2 : ℕ))
      _ = cubeMeanP n (1 / 2 : ℝ) (fun x => g x ^ (2 : ℕ)) := by
            unfold cubeMeanP
            refine Finset.sum_congr rfl ?_
            intro x hx
            congr 1
            exact sq_abs (g x)
      _ = cubeL2Sq n (1 / 2 : ℝ) g := by
            simp [cubeMeanP_sq_eq_cubeL2Sq]
  calc
    ((∫ x, |g x| ^ (3 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2)
        ≤ ((9 : ℝ) ^ d) * ((∫ x, (|g x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 3) := hsq
    _ = ((9 : ℝ) ^ d) * (cubeL2Sq n (1 / 2 : ℝ) g) ^ 3 := by
          rw [hright]

/-- For `g` of degree at most `d`, `∫ |g|³ d(cubeBool n (1/2)) ≤ √(9^d · (cubeL2Sq n (1/2) g)³)`. -/
lemma integral_cubeBool_half_abs_pow_three_le_sqrt_nine_pow_mul_cubeL2Sq_cubed_of_fhat_degree_le
    (g : (Fin n → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → Cube.fhat g S = 0) :
    (∫ x, |g x| ^ (3 : ℕ) ∂(cubeBool n (1 / 2 : ℝ)))
      ≤ Real.sqrt (((9 : ℝ) ^ d) * (cubeL2Sq n (1 / 2 : ℝ) g) ^ 3) := by
  have hsq :=
    integral_cubeBool_half_abs_pow_three_sq_le_nine_pow_mul_cubeL2Sq_cubed_of_fhat_degree_le
      (n := n) g d hdeg
  have hnonneg :
      0 ≤ (∫ x, |g x| ^ (3 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) := by
    refine integral_nonneg ?_
    intro x
    positivity
  exact Real.le_sqrt_of_sq_le (by simpa [pow_two] using hsq)

end

end SimilarSlices

end Invariance.FKMW
