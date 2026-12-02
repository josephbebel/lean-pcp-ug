import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
open Finset

namespace Gaussian

open BigOperators Real

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-!
# Total derivative in terms of partial derivatives

For `f : E → F → G` whose uncurried form `g(p) = f p.1 p.2` is differentiable at `(x, y)`, the
partial derivatives are restrictions of the total derivative,
  `∂ₓf = (fderiv g (x, y)).comp inl` and `∂ᵧf = (fderiv g (x, y)).comp inr`,
and the total derivative decomposes as
  `fderiv g (x, y) = (∂ₓf).comp fst + (∂ᵧf).comp snd`.
-/

/-- The `x`-partial derivative `fderiv (f · y) x` is `(fderiv g (x, y)).comp inl`, where `g` is
the uncurried form of `f`. -/
lemma fderiv_partial_x_eq_comp_inl {f : E → F → G}
    (hg : DifferentiableAt ℝ (fun p : E × F => f p.1 p.2) (x, y)) :
    fderiv ℝ (fun x' => f x' y) x =
    (fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y)).comp (ContinuousLinearMap.inl ℝ E F) := by
  have h_eq : (fun x' => f x' y) = (fun p : E × F => f p.1 p.2) ∘ (fun x' => (x', y)) := rfl
  rw [h_eq, fderiv_comp x hg (hasFDerivAt_prodMk_left x y).differentiableAt]
  congr 1
  exact (hasFDerivAt_prodMk_left x y).fderiv

/-- The `y`-partial derivative `fderiv (f x ·) y` is `(fderiv g (x, y)).comp inr`, where `g` is
the uncurried form of `f`. -/
lemma fderiv_partial_y_eq_comp_inr {f : E → F → G}
    (hg : DifferentiableAt ℝ (fun p : E × F => f p.1 p.2) (x, y)) :
    fderiv ℝ (fun y' => f x y') y =
    (fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y)).comp (ContinuousLinearMap.inr ℝ E F) := by
  have h_eq : (fun y' => f x y') = (fun p : E × F => f p.1 p.2) ∘ (fun y' => (x, y')) := rfl
  rw [h_eq, fderiv_comp y hg (hasFDerivAt_prodMk_right x y).differentiableAt]
  congr 1
  exact (hasFDerivAt_prodMk_right x y).fderiv

/-- The total derivative of the uncurried form `g` of `f` decomposes into partial derivatives:
`fderiv g (x, y) = (∂ₓf).comp fst + (∂ᵧf).comp snd`. -/
lemma fderiv_uncurry_eq_partials {f : E → F → G}
    (hg : DifferentiableAt ℝ (fun p : E × F => f p.1 p.2) (x, y)) :
    fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y) =
    (fderiv ℝ (fun x' => f x' y) x).comp (ContinuousLinearMap.fst ℝ E F) +
    (fderiv ℝ (fun y' => f x y') y).comp (ContinuousLinearMap.snd ℝ E F) := by
  rw [fderiv_partial_x_eq_comp_inl hg, fderiv_partial_y_eq_comp_inr hg]
  -- L = (L ∘ inl) ∘ fst + (L ∘ inr) ∘ snd for a continuous linear map L on E × F
  ext1
  case hl =>
    ext u
    simp only [ContinuousLinearMap.comp_apply, add_apply,
               ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
               ContinuousLinearMap.inl_apply, map_zero, add_zero]
  case hr =>
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply,
               ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
               ContinuousLinearMap.inr_apply, map_zero, zero_add]

/-- For `g : E × F → G` differentiable at `(x, y)`,
`fderiv g (x, y) (v, w) = fderiv (g (·, y)) x v + fderiv (g (x, ·)) y w`. -/
lemma fderiv_prod_apply_eq_partials {g : E × F → G} (x : E) (y : F) (v : E) (w : F)
    (hg : DifferentiableAt ℝ g (x, y)) :
    fderiv ℝ g (x, y) (v, w) =
    fderiv ℝ (fun x' => g (x', y)) x v + fderiv ℝ (fun y' => g (x, y')) y w := by
  have hx : fderiv ℝ (fun x' => g (x', y)) x =
      (fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E F) := by
    have h_eq' : (fun x' => g (x', y)) = g ∘ (fun x' => (x', y)) := rfl
    rw [h_eq', fderiv_comp x hg (hasFDerivAt_prodMk_left x y).differentiableAt]
    congr 1
    exact (hasFDerivAt_prodMk_left x y).fderiv
  have hy : fderiv ℝ (fun y' => g (x, y')) y =
      (fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E F) := by
    have h_eq' : (fun y' => g (x, y')) = g ∘ (fun y' => (x, y')) := rfl
    rw [h_eq', fderiv_comp y hg (hasFDerivAt_prodMk_right x y).differentiableAt]
    congr 1
    exact (hasFDerivAt_prodMk_right x y).fderiv
  rw [hx, hy]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
             ContinuousLinearMap.inr_apply]
  -- L(v, w) = L(v, 0) + L(0, w) by linearity
  have h : (v, w) = (v, (0 : F)) + ((0 : E), w) := by simp
  rw [h, map_add]

end Gaussian
