import Invariance.FKMW.Projection.JuntaFourier

/-!
# Coefficient aggregation for the harmonic projection

Restricted Parseval inequalities used in the character-family proof of
`harmonic_projection_approximation` (the cube-side analogue of Theorem 5.3 of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*): the sum of squared `p`-biased
Fourier coefficients over `coords.powerset` is at most `cubeL2Sq`, also after multiplying both
sides by a nonnegative constant and by `2^|coords|`.
-/

open Finset

namespace Invariance.FKMW

open BigOperators Real

namespace MultilinearPoly
open Boolean.MultilinearPoly Boolean

section

variable {n : ℕ} {p : ℝ}

/-- Parseval restricted to `coords.powerset`, times a constant `c ≥ 0`:
`(∑_{S ⊆ coords} f̂(S)²) · c ≤ cubeL2Sq f · c`. -/
lemma sum_powerset_cubeFourierCoeff_sq_mul_le_cubeL2Sq_mul
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (coords : Finset (Fin n)) (c : ℝ) (hc : 0 ≤ c) (f : (Fin n → Bool) → ℝ) :
    (∑ S ∈ coords.powerset, (cubeFourierCoeff n p f S) ^ 2) * c ≤ cubeL2Sq n p f * c := by
  have hle :=
    sum_powerset_cubeFourierCoeff_sq_le_cubeL2Sq (n := n) (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (coords := coords) f
  nlinarith

/-- `2^|coords| · (∑_{S ⊆ coords} f̂(S)²) · c ≤ 2^|coords| · cubeL2Sq f · c` for `c ≥ 0`; used in
the character-family proof of `harmonic_projection_approximation`. -/
lemma pow2_card_mul_sum_powerset_cubeFourierCoeff_sq_mul_le
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (coords : Finset (Fin n)) (c : ℝ) (hc : 0 ≤ c) (f : (Fin n → Bool) → ℝ) :
    ((2 : ℕ) ^ coords.card : ℝ) * (∑ S ∈ coords.powerset, (cubeFourierCoeff n p f S) ^ 2) * c ≤
      ((2 : ℕ) ^ coords.card : ℝ) * cubeL2Sq n p f * c := by
  have hle :=
    sum_powerset_cubeFourierCoeff_sq_mul_le_cubeL2Sq_mul (n := n) (p := p)
      (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (coords := coords) (c := c) hc f
  have hpow_nonneg : 0 ≤ ((2 : ℕ) ^ coords.card : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hle hpow_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

end

end MultilinearPoly

end Invariance.FKMW
