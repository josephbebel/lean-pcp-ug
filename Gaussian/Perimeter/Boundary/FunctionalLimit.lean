import Gaussian.Perimeter.Boundary.TransferSet

/-!
# Gaussian boundary functional limits

This file collects the concrete analytic estimates used in the Section 6 “limit step”:

* `Gaussian.Perimeter.Coarea.Basic` proves the smooth Gauss–Green identity
  `BV.integral_mul_gaussianDiv_eq_neg_integral_grad_dot` for `ContDiff` functions and
  `GaussianTestField`s. This is the “turn `∇v_k` into a boundary functional” step.

* `Gaussian.Perimeter.Boundary.TransferSet` proves Lipschitz continuity of the
  boundary functional in the **set argument** w.r.t. Gaussian symmetric difference, under a
  bounded divergence hypothesis.

We keep this file minimal and only expose lemmas that are directly used by the Section 6
GMT/Poincare pipeline.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

lemma abs_gaussianBoundaryFunctional_sub_le_of_bound_abs_gaussianDiv
    (A B : Set (Rn(n))) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (F : GaussianTestField n) :
    ∃ C : ℝ, 0 < C ∧
      |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n))) -
          gaussianBoundaryFunctional (n := n) (A := B) (F := (F : Rn(n) → Rn(n)))| ≤
        C * gaussianMeasure' n (symmDiff A B) := by
  rcases exists_bound_norm_gaussianDiv (n := n) F with ⟨C0, hC0⟩
  refine ⟨max C0 1, by positivity, ?_⟩
  have hbound : ∀ x : Rn(n), |gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x| ≤ max C0 1 := by
    intro x
    have hnorm : ‖gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x‖ ≤ max C0 1 :=
      (hC0 x).trans (le_max_left _ _)
    simpa [Real.norm_eq_abs] using hnorm
  exact
    abs_gaussianBoundaryFunctional_sub_le_gaussianMeasure'_symmDiff_mul
      (n := n) (A := A) (B := B) hA hB (F := F) (C := max C0 1) hbound

theorem tendsto_gaussianBoundaryFunctional_of_tendsto_gaussianMeasure'_symmDiff
    (A : Set (Rn(n))) (hA : MeasurableSet A)
    (Aseq : ℕ → Set (Rn(n))) (hAseq : ∀ k, MeasurableSet (Aseq k))
    (F : GaussianTestField n)
    (htend :
      Filter.Tendsto (fun k : ℕ => gaussianMeasure' n (symmDiff (Aseq k) A)) Filter.atTop
        (nhds (0 : ℝ))) :
    Filter.Tendsto
        (fun k : ℕ =>
          gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n))))
        Filter.atTop
        (nhds (gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n))))) := by
  -- Uniform (in the set argument) Lipschitz bound using only boundedness of `|gaussianDiv F|`.
  rcases exists_bound_norm_gaussianDiv (n := n) F with ⟨C0, hC0⟩
  set C : ℝ := max C0 1
  have hCpos : 0 < C := by
    have : (0 : ℝ) < (1 : ℝ) := by norm_num
    exact this.trans_le (le_max_right _ _)
  have hdiv_bound : ∀ x : Rn(n), |gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x| ≤ C := by
    intro x
    have hnorm : ‖gaussianDiv (n := n) (F : Rn(n) → Rn(n)) x‖ ≤ C :=
      (hC0 x).trans (le_max_left _ _)
    simpa [C, Real.norm_eq_abs] using hnorm
  have hbound :
      ∀ k : ℕ,
        |gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n))) -
            gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))| ≤
          C * gaussianMeasure' n (symmDiff (Aseq k) A) := by
    intro k
    simpa [sub_eq_add_neg, add_comm] using
      abs_gaussianBoundaryFunctional_sub_le_gaussianMeasure'_symmDiff_mul
        (n := n) (A := Aseq k) (B := A) (hAseq k) hA (F := F) (C := C) hdiv_bound
  have htendC :
      Filter.Tendsto (fun k : ℕ => C * gaussianMeasure' n (symmDiff (Aseq k) A)) Filter.atTop
        (nhds (0 : ℝ)) := by
    simpa [mul_assoc] using (tendsto_const_nhds.mul htend)
  have habs_tend :
      Filter.Tendsto
          (fun k : ℕ =>
            |gaussianBoundaryFunctional (n := n) (A := Aseq k) (F := (F : Rn(n) → Rn(n))) -
                gaussianBoundaryFunctional (n := n) (A := A) (F := (F : Rn(n) → Rn(n)))|)
          Filter.atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero'
      (Filter.Eventually.of_forall (fun k => abs_nonneg _))
      (Filter.Eventually.of_forall (fun k => hbound k))
      htendC
  -- Convert `|a_k - a| → 0` into `a_k → a`.
  refine (tendsto_iff_norm_sub_tendsto_zero).2 ?_
  -- `‖x‖ = |x|` in `ℝ`.
  simpa [Real.norm_eq_abs] using habs_tend

end BV

end

end Gaussian
