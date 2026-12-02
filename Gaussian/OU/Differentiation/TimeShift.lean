import Gaussian.OU.PointwiseComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory
open Classical

noncomputable section

/-!
# Chain rule along the time-shifted Ornstein–Uhlenbeck path

Calculus lemmas for differentiating `u ↦ F (t-u) (ouPath u x z)`, where
`F : ℝ → (Fin n → ℝ) → ℝ` and `ouPath u x z = e^{-u} x + √(1-e^{-2u}) z` is the Mehler path, so
that `P_u f(x)` is the Gaussian average of `f (ouPath u x Z)`.

* `hasDerivAt_timeShift_prod_ouPath`: the derivative of the curve `u ↦ (t-u, ouPath u x z)`;
* `hasDerivAt_comp_timeShift_ouPath_of_hasFDerivAt_uncurry`: the chain rule reducing the
  derivative of `u ↦ F (t-u) (ouPath u x z)` to the Fréchet derivative `G'` of
  `Function.uncurry F` at `(t-r, ouPath r x z)`;
* lemmas extracting the time part `G' (1, 0)` and the space part `fderiv (F τ) y` of `G'`
  on `ℝ × E`.

The lemmas assume `HasFDerivAt (Function.uncurry F)`; they are applied to the time-dependent
function of the Bakry–Ledoux semigroup argument.
-/

namespace TimeShiftChainRule

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (F : ℝ → E → ℝ)

/-- `u ↦ t - u` has derivative `-1`. -/
lemma hasDerivAt_timeShift (t r : ℝ) :
    HasDerivAt (fun u : ℝ => t - u) (-1 : ℝ) r := by
  change HasDerivAt ((fun _ : ℝ => t) - id) (-1 : ℝ) r
  simpa using (hasDerivAt_const r t).sub (hasDerivAt_id r)

/-- The time derivative of `s ↦ F s y` is `G' (1, 0)`, where `G'` is the Fréchet derivative of
`Function.uncurry F` at `(τ, y)`. -/
lemma hasDerivAt_timeSlice_of_hasFDerivAt_uncurry
    {τ : ℝ} {y : E} {G' : (ℝ × E) →L[ℝ] ℝ}
    (hG : HasFDerivAt (Function.uncurry F) G' (τ, y)) :
    HasDerivAt (fun s : ℝ => F s y) (G' (1, (0 : E))) τ := by
  -- Compose `Function.uncurry F` with the line `s ↦ (s,y)`.
  have hline : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) τ := by
    simpa using (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)
  -- Apply the one-dimensional chain rule for a Fréchet differentiable outer function.
  change HasDerivAt (Function.uncurry F ∘ fun s : ℝ => (s, y)) (G' (1, (0 : E))) τ
  exact hG.comp_hasDerivAt τ hline

/-- The space derivative `fderiv (F τ) y` is `G'` restricted to `{0} × E`. -/
lemma fderiv_spaceSlice_eq_comp_inr_of_hasFDerivAt_uncurry
    {τ : ℝ} {y : E} {G' : (ℝ × E) →L[ℝ] ℝ}
    (hG : HasFDerivAt (Function.uncurry F) G' (τ, y)) :
    fderiv ℝ (F τ) y = G'.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  -- Compose `Function.uncurry F` with the embedding `v ↦ (τ, v)`.
  have hemb : HasFDerivAt (fun v : E => (τ, v)) (ContinuousLinearMap.inr ℝ ℝ E) y := by
    simpa using (hasFDerivAt_prodMk_right (𝕜 := ℝ) (e₀ := τ) (f₀ := y))
  have hcomp :
      HasFDerivAt (fun v : E => F τ v) (G'.comp (ContinuousLinearMap.inr ℝ ℝ E)) y := by
    change HasFDerivAt (Function.uncurry F ∘ Prod.mk τ)
      (G'.comp (ContinuousLinearMap.inr ℝ ℝ E)) y
    exact hG.comp y hemb
  exact hcomp.fderiv

lemma fderiv_spaceSlice_apply_eq_uncurry_apply_zero_of_hasFDerivAt_uncurry
    {τ : ℝ} {y v : E} {G' : (ℝ × E) →L[ℝ] ℝ}
    (hG : HasFDerivAt (Function.uncurry F) G' (τ, y)) :
    (fderiv ℝ (F τ) y) v = G' ((0 : ℝ), v) := by
  have hEq := fderiv_spaceSlice_eq_comp_inr_of_hasFDerivAt_uncurry (F := F) hG
  -- Evaluate the CLM equality on `v` and simplify `inr v = (0,v)`.
  simp [hEq]

/-- `G' (-1, v) = fderiv (F τ) y v - G' (1, 0)`: space derivative minus time derivative. -/
lemma uncurry_apply_neg_one_eq_space_minus_time_of_hasFDerivAt_uncurry
    {τ : ℝ} {y : E} {v : E} {G' : (ℝ × E) →L[ℝ] ℝ}
    (hG : HasFDerivAt (Function.uncurry F) G' (τ, y)) :
    G' (-1, v) = (fderiv ℝ (F τ) y) v - G' (1, (0 : E)) := by
  -- Split `(-1,v) = (0,v) + (-1,0)` and use linearity.
  have hsplit : ((-1 : ℝ), v) = ((0 : ℝ), v) + ((-1 : ℝ), (0 : E)) := by
    ext <;> simp
  -- `G' (-1,0) = -G'(1,0)` by linearity.
  have hneg : G' ((-1 : ℝ), (0 : E)) = -G' ((1 : ℝ), (0 : E)) := by
    -- `(-1,0) = - (1,0)` in the product.
    have hnegPair : ((-1 : ℝ), (0 : E)) = -((1 : ℝ), (0 : E)) := by
      ext <;> simp
    calc
      G' ((-1 : ℝ), (0 : E)) = G' (-((1 : ℝ), (0 : E))) := congrArg G' hnegPair
      _ = -G' ((1 : ℝ), (0 : E)) := G'.map_neg ((1 : ℝ), (0 : E))
  calc
    G' (-1, v) = G' (((0 : ℝ), v) + ((-1 : ℝ), (0 : E))) := congrArg G' hsplit
    _ = G' ((0 : ℝ), v) + G' ((-1 : ℝ), (0 : E)) := by
      exact G'.map_add ((0 : ℝ), v) ((-1 : ℝ), (0 : E))
    _ = (fderiv ℝ (F τ) y) v - G' (1, (0 : E)) := by
      simp [hneg, sub_eq_add_neg,
        fderiv_spaceSlice_apply_eq_uncurry_apply_zero_of_hasFDerivAt_uncurry (F := F) hG]

end General

section OUPath

variable {n : ℕ}

lemma hasDerivAt_timeShift_prod_ouPath (t r : ℝ) (x z : Fin n → ℝ) (hr : 0 < r) :
    HasDerivAt (fun u : ℝ => (t - u, ouPath (n := n) u x z))
      ((-1 : ℝ), ouPathDeriv (n := n) r x z) r := by
  have h1 : HasDerivAt (fun u : ℝ => t - u) (-1 : ℝ) r := by
    change HasDerivAt ((fun _ : ℝ => t) - id) (-1 : ℝ) r
    simpa using (hasDerivAt_const r t).sub (hasDerivAt_id r)
  refine h1.prodMk ?_
  -- second component: `u ↦ ouPath u x z`
  simpa using (hasDerivAt_ouPath (n := n) (s := r) hr x z)

/-- Chain rule along the curve `u ↦ (t-u, ouPath u x z)`, expressed using the Fréchet derivative
of `Function.uncurry F`. -/
lemma hasDerivAt_comp_timeShift_ouPath_of_hasFDerivAt_uncurry
    {F : ℝ → (Fin n → ℝ) → ℝ}
    {t r : ℝ} (x z : Fin n → ℝ) (hr : 0 < r)
    {G' : (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ}
    (hG : HasFDerivAt (Function.uncurry F) G' (t - r, ouPath (n := n) r x z)) :
    HasDerivAt (fun u : ℝ => F (t - u) (ouPath (n := n) u x z))
      (G' ((-1 : ℝ), ouPathDeriv (n := n) r x z)) r := by
  have hcurve :
      HasDerivAt (fun u : ℝ => (t - u, ouPath (n := n) u x z))
        ((-1 : ℝ), ouPathDeriv (n := n) r x z) r :=
    hasDerivAt_timeShift_prod_ouPath (n := n) t r x z hr
  change HasDerivAt
    (Function.uncurry F ∘ fun u : ℝ => (t - u, ouPath (n := n) u x z))
    (G' ((-1 : ℝ), ouPathDeriv (n := n) r x z)) r
  exact hG.comp_hasDerivAt r hcurve

end OUPath

end TimeShiftChainRule

end

end Gaussian
