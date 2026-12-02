import Gaussian.BakryLedoux.Curvature

/-!
# Transferring derivative growth bounds to the coordinate model

Polynomial growth bounds on iterated `eGrad` derivatives (orders one to four) of
`f : GaussianSpaceEuc n → ℝ`, stated in terms of the sup norm `‖y.ofLp‖`, give the same bounds on
the iterated `gradient'` derivatives of `f ∘ WithLp.toLp 2 : (Fin n → ℝ) → ℝ`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- Convert first-derivative polynomial growth from `eGrad` (Euclidean model)
to `gradient'` after composing with `WithLp.toLp`. -/
lemma grad_growth_eGrad_to_gradient'_comp_toLp {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    {C m : ℝ}
    (hbound : ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m)) :
    ∀ i y, ‖gradient' (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) y i‖ ≤ C * (1 + ‖y‖^m) := by
  intro i y
  have h := hbound i (WithLp.toLp 2 y)
  simp only [eGrad] at h
  convert h using 2

/-- Convert second-derivative polynomial growth from nested `eGrad` to nested `gradient'`
after composing with `WithLp.toLp`. -/
lemma hess_growth_eGrad_to_gradient'_comp_toLp {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    {C m : ℝ}
    (hbound : ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m)) :
    ∀ i j y, ‖gradient' (fun z => gradient' (fun x : Fin n → ℝ => f (WithLp.toLp 2 x)) z i) y j‖ ≤
      C * (1 + ‖y‖^m) := by
  intro i j y
  have h := hbound i j (WithLp.toLp 2 y)
  simp only [eGrad] at h
  convert h using 2

/-- Convert third-derivative polynomial growth from nested `eGrad` to nested `gradient'`
after composing with `WithLp.toLp`. -/
lemma third_growth_eGrad_to_gradient'_comp_toLp {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    {C m : ℝ}
    (hbound : ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m)) :
    ∀ i j k y,
      ‖gradient' (fun z => gradient' (fun w =>
          gradient' (fun x : Fin n → ℝ => f (WithLp.toLp 2 x)) w i) z j) y k‖ ≤
        C * (1 + ‖y‖^m) := by
  intro i j k y
  have h := hbound i j k (WithLp.toLp 2 y)
  simp only [eGrad] at h
  convert h using 2

/-- Convert fourth-derivative polynomial growth from nested `eGrad` to nested `gradient'`
after composing with `WithLp.toLp`. -/
lemma fourth_growth_eGrad_to_gradient'_comp_toLp {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    {C m : ℝ}
    (hbound : ∀ i j k l y, ‖eGrad (fun s => eGrad (fun z => eGrad (fun w => eGrad f w i) z j) s k) y l‖ ≤
      C * (1 + ‖y.ofLp‖^m)) :
    ∀ i j k l y,
      ‖gradient' (fun s => gradient' (fun z => gradient' (fun w =>
          gradient' (fun x : Fin n → ℝ => f (WithLp.toLp 2 x)) w i) z j) s k) y l‖ ≤
        C * (1 + ‖y‖^m) := by
  intro i j k l y
  have h := hbound i j k l (WithLp.toLp 2 y)
  simp only [eGrad] at h
  convert h using 2

end Gaussian
