import Invariance.FKMW.SimilarSlices.Cube.FourthMoment
import Invariance.FKMW.SimilarSlices.Cube.Measure

/-!
# Fourth moments on the cube measure

The crude moment bounds of `Invariance.FKMW.SimilarSlices.Cube.FourthMoment`, restated as
integrals against the biased cube measure `cubeBool n p`: for `0 < p < 1` and every `h`,
`∫ |h|⁴ ≤ ((p(1-p))ⁿ)⁻¹ (∫ h²)²` and `(∫ |h|³)² ≤ ((p(1-p))ⁿ)⁻¹ (∫ h²)³`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace SimilarSlices
open Boolean

variable {n : ℕ}

noncomputable section

open CubeMeasure

/-- `∫ |h|⁴ d(cubeBool n p) ≤ ((p(1-p))ⁿ)⁻¹ · (∫ h² d(cubeBool n p))²` for `0 < p < 1`. -/
lemma integral_cubeBool_abs_pow_four_le_inv_pow_mul_sq_integral_cubeBool_sq
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    (∫ x, |h x| ^ (4 : ℕ) ∂(cubeBool n p))
      ≤ ((p * (1 - p)) ^ n)⁻¹ *
          ((∫ x, (h x) ^ (2 : ℕ) ∂(cubeBool n p)) ^ 2) := by
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := hp_lt_one.le
  have h4 :
      cubeMeanP n p (fun x => |h x| ^ (4 : ℕ))
        ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeMeanP n p (fun x => (h x) ^ (2 : ℕ))) ^ 2 :=
    cubeMeanP_abs_pow_four_le_inv_pow_mul_sq_cubeMeanP_pow_two
      (n := n) (p := p) hp_pos hp_lt_one h
  have hleft :
      cubeMeanP n p (fun x => |h x| ^ (4 : ℕ))
        = ∫ x, |h x| ^ (4 : ℕ) ∂(cubeBool n p) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := p) hp0 hp1 (fun x => |h x| ^ (4 : ℕ))
  have hright :
      cubeMeanP n p (fun x => (h x) ^ (2 : ℕ))
        = ∫ x, (h x) ^ (2 : ℕ) ∂(cubeBool n p) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := p) hp0 hp1 (fun x => (h x) ^ (2 : ℕ))
  simpa [hleft, hright] using h4

/-- `∫ |h|⁴ d(cubeBool n p) ≤ ((p(1-p))ⁿ)⁻¹ · (cubeL2Sq n p h)²` for `0 < p < 1`. -/
lemma integral_cubeBool_abs_pow_four_le_inv_pow_mul_cubeL2Sq_sq
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    (∫ x, |h x| ^ (4 : ℕ) ∂(cubeBool n p))
      ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeL2Sq n p h) ^ 2 := by
  have hmain :=
    integral_cubeBool_abs_pow_four_le_inv_pow_mul_sq_integral_cubeBool_sq
      (n := n) (p := p) hp_pos hp_lt_one h
  have hsq :
      (∫ x, (h x) ^ (2 : ℕ) ∂(cubeBool n p)) = cubeL2Sq n p h := by
    have hp0 : 0 ≤ p := hp_pos.le
    have hp1 : p ≤ 1 := hp_lt_one.le
    calc
      (∫ x, (h x) ^ (2 : ℕ) ∂(cubeBool n p))
          = cubeMeanP n p (fun x => (h x) ^ (2 : ℕ)) := by
              symm
              exact cubeMeanP_eq_integral_cubeBool (n := n) (p := p) hp0 hp1
                (fun x => (h x) ^ (2 : ℕ))
      _ = cubeL2Sq n p h := by
            simp [cubeMeanP_sq_eq_cubeL2Sq]
  simpa [hsq] using hmain

/-- `∫ |h|⁴ d(cubeBool n p) ≤ ((p(1-p))ⁿ)⁻¹ · (∫ |h|² d(cubeBool n p))²` for `0 < p < 1`. -/
lemma integral_cubeBool_abs_pow_four_le_inv_pow_mul_sq_integral_cubeBool_abs_sq
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    (∫ x, |h x| ^ (4 : ℕ) ∂(cubeBool n p))
      ≤ ((p * (1 - p)) ^ n)⁻¹ *
          ((∫ x, |h x| ^ (2 : ℕ) ∂(cubeBool n p)) ^ 2) := by
  have hmain :=
    integral_cubeBool_abs_pow_four_le_inv_pow_mul_sq_integral_cubeBool_sq
      (n := n) (p := p) hp_pos hp_lt_one h
  have habs2 :
      (∫ x, (h x) ^ (2 : ℕ) ∂(cubeBool n p))
        = (∫ x, |h x| ^ (2 : ℕ) ∂(cubeBool n p)) := by
    congr 1
    ext x
    simp [sq_abs]
  simpa [habs2] using hmain

/-- `(∫ |h|³ d(cubeBool n p))² ≤ ((p(1-p))ⁿ)⁻¹ · (cubeL2Sq n p h)³` for `0 < p < 1`. -/
lemma integral_cubeBool_abs_pow_three_sq_le_inv_pow_mul_cubeL2Sq_cubed
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    ((∫ x, |h x| ^ (3 : ℕ) ∂(cubeBool n p)) ^ 2)
      ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeL2Sq n p h) ^ 3 := by
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := hp_lt_one.le
  have h3 :
      (cubeMeanP n p (fun x => |h x| ^ (3 : ℕ))) ^ 2
        ≤ ((p * (1 - p)) ^ n)⁻¹ * (cubeMeanP n p (fun x => h x ^ (2 : ℕ))) ^ 3 :=
    cubeMeanP_abs_pow_three_sq_le_inv_pow_mul_cubeMeanP_pow_two_cubed
      (n := n) (p := p) hp_pos hp_lt_one h
  have hleft :
      (cubeMeanP n p (fun x => |h x| ^ (3 : ℕ))) =
        (∫ x, |h x| ^ (3 : ℕ) ∂(cubeBool n p)) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := p) hp0 hp1
      (fun x => |h x| ^ (3 : ℕ))
  have hright :
      cubeMeanP n p (fun x => h x ^ (2 : ℕ)) = cubeL2Sq n p h := by
    simp [cubeMeanP_sq_eq_cubeL2Sq]
  simpa [hleft, hright] using h3

end

end SimilarSlices

end Invariance.FKMW
