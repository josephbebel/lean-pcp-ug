import Gaussian.BakryLedoux.Derivatives.NestedThirdFDeriv

/-!
# Nested third derivatives as an iterated derivative

The nested gradient/update form of a third partial derivative, at an updated point, equals
`iteratedFDeriv ℝ 3` evaluated on unit vectors (`nested_thirdDeriv_eq_iteratedFDeriv3`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- For a `C³` function `g` and the point `y = update coords l t`, the nested gradient/update form
of the third partial derivative `∂ₖ∂ⱼ∂ᵢ g` at `y` equals
`iteratedFDeriv ℝ 3 g y ![Pi.single k 1, Pi.single j 1, Pi.single i 1]`.

This is `nested_thirdDeriv_eq_fderiv3` composed with `iteratedFDeriv_three_apply`. -/
lemma nested_thirdDeriv_eq_iteratedFDeriv3 {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 3 g)
    (coords : Fin n → ℝ) (i j k l : Fin n) (t : ℝ) :
    let y := Function.update coords l t
    fderiv ℝ (fun s =>
      fderiv ℝ (fun r => gradient' g (Function.update (Function.update y k s) j r) i)
        ((Function.update y k s) j) 1) (y k) 1 =
      iteratedFDeriv ℝ 3 g y ![Pi.single k 1, Pi.single j 1, Pi.single i 1] := by
  intro y
  -- First use nested_thirdDeriv_eq_fderiv3 to get fderiv³g y eₖ eⱼ eᵢ
  have h1 := nested_thirdDeriv_eq_fderiv3 g hg coords i j k l t
  simp only at h1
  rw [h1]
  -- Then use iteratedFDeriv_three_apply to rewrite fderiv³g as iteratedFDeriv 3
  rw [← iteratedFDeriv_three_apply]

end Gaussian
