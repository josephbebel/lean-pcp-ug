import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.BakryLedoux.Curvature

/-!
# Fourth partial derivatives in the Euclidean model

`eFourthDeriv f x i j k l`, the fourth mixed partial derivative `∂ₗ∂ₖ∂ⱼ∂ᵢ f` of a function on
`GaussianSpaceEuc n`, defined by iterated one-variable derivatives in the coordinate model.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- Fourth partial derivative ∂ₗ(∂ₖ(∂ⱼ(∂ᵢf))) in the Euclidean model.

For a smooth function f on ℝⁿ, this is the fourth mixed partial derivative. -/
noncomputable def eFourthDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n)
    (i j k l : Fin n) : ℝ :=
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  -- The third derivative (i,j,k) as a function of y, differentiated in direction l
  fderiv ℝ (fun t =>
    fderiv ℝ (fun s =>
      fderiv ℝ (fun r =>
        gradient' g (Function.update (Function.update (Function.update coords l t) k s) j r) i)
      ((Function.update (Function.update coords l t) k s) j) 1)
    ((Function.update coords l t) k) 1)
  (coords l) 1

end Gaussian
