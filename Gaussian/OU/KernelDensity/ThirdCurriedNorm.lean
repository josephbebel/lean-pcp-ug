import Gaussian.OU.KernelDensity.SecondDeriv
import Gaussian.Calculus.IteratedFDeriv

/-!
# Norm of the curried third derivative

For `f : E → F`, the operator norm of the curried third derivative
`fderiv (fderiv (fderiv f)) z` equals `‖iteratedFDeriv ℝ 3 f z‖`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior
set_option maxHeartbeats 400000

/-! ### Rearrangement helpers

Small rearrangements of products, stated separately so that the main proof does not need
`nlinarith`. -/

/-- Rearrange `a ≤ D * (u * v * w)` to `a ≤ ((D * u) * v) * w`. -/
lemma norm_bound_rearrange_three {a D u v w : ℝ}
    (h : a ≤ D * (u * v * w)) : a ≤ ((D * u) * v) * w := by
  calc a ≤ D * (u * v * w) := h
    _ = ((D * u) * v) * w := by ring

/-- Rearrange `a ≤ (D * u) * v` to `a ≤ D * u * v`. -/
lemma norm_bound_rearrange_two {a D u v : ℝ}
    (h : a ≤ (D * u) * v) : a ≤ D * u * v := by
  calc a ≤ (D * u) * v := h
    _ = D * u * v := by ring

/-- `a ≤ D * u` from itself; the last step of the chain of rearrangements. -/
lemma norm_bound_rearrange_one {a D u : ℝ}
    (h : a ≤ D * u) : a ≤ D * u := h

set_option maxSynthPendingDepth 2 in
/-- The operator norm of the (curried) third Fréchet derivative agrees with the norm of
`iteratedFDeriv ℝ 3`. -/
lemma norm_fderiv_fderiv_fderiv_eq_norm_iteratedFDeriv_three
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ = ‖iteratedFDeriv ℝ 3 f z‖ := by
  classical
  let T : E →L[ℝ] E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z
  let D : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) F := iteratedFDeriv ℝ 3 f z
  have h_apply : ∀ m : Fin 3 → E, D m = T (m 0) (m 1) (m 2) := by
    intro m
    simpa [T, D] using (iteratedFDeriv_three_apply_generic (f := f) (z := z) (m := m))
  apply le_antisymm
  · -- `‖T‖ ≤ ‖D‖`
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) ?_
    intro u
    -- Bound `‖T u‖` as a bilinear map via nested `opNorm_le_bound`.
    have hu : ‖T u‖ ≤ ‖D‖ * ‖u‖ := by
      refine (T u).opNorm_le_bound (mul_nonneg (norm_nonneg D) (norm_nonneg u)) ?_
      intro v
      have hv : ‖T u v‖ ≤ (‖D‖ * ‖u‖) * ‖v‖ := by
        refine (T u v).opNorm_le_bound
          (mul_nonneg (mul_nonneg (norm_nonneg D) (norm_nonneg u)) (norm_nonneg v)) ?_
        intro w
        -- Convert to the multilinear form and use `le_opNorm`.
        have hDw :
            ‖D (fun i : Fin 3 =>
              match i.1 with
              | 0 => u
              | 1 => v
              | _ => w)‖ ≤
              ‖D‖ * (‖u‖ * ‖v‖ * ‖w‖) := by
          -- `‖D m‖ ≤ ‖D‖ * ∏ ‖m i‖`
          have hle := D.le_opNorm (fun i : Fin 3 =>
            match i.1 with
            | 0 => u
            | 1 => v
            | _ => w)
          have hprod :
              (∏ i : Fin 3, ‖(fun i : Fin 3 =>
                match i.1 with
                | 0 => u
                | 1 => v
                | _ => w) i‖) = ‖u‖ * ‖v‖ * ‖w‖ := by
            simp [Fin.prod_univ_three]
          simpa [hprod, mul_assoc, mul_left_comm, mul_comm] using hle
        have hval :
            D (fun i : Fin 3 =>
              match i.1 with
              | 0 => u
              | 1 => v
              | _ => w) = T u v w := by
          simp [h_apply]
        have : ‖T u v w‖ ≤ ‖D‖ * (‖u‖ * ‖v‖ * ‖w‖) := by
          simpa [hval] using hDw
        exact norm_bound_rearrange_three this
      exact norm_bound_rearrange_two hv
    exact norm_bound_rearrange_one hu
  · -- `‖D‖ ≤ ‖T‖`
    refine ContinuousMultilinearMap.opNorm_le_bound (M := ‖T‖) (norm_nonneg T) ?_
    intro m
    have hm : D m = T (m 0) (m 1) (m 2) := h_apply m
    -- Bound via repeated `le_opNorm`.
    have h0 : ‖T (m 0)‖ ≤ ‖T‖ * ‖m 0‖ := ContinuousLinearMap.le_opNorm T (m 0)
    have h1 : ‖T (m 0) (m 1)‖ ≤ ‖T (m 0)‖ * ‖m 1‖ := ContinuousLinearMap.le_opNorm (T (m 0)) (m 1)
    have h2 : ‖T (m 0) (m 1) (m 2)‖ ≤ ‖T (m 0) (m 1)‖ * ‖m 2‖ := ContinuousLinearMap.le_opNorm (T (m 0) (m 1)) (m 2)
    have hprod : (∏ i : Fin 3, ‖m i‖) = ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by
      simp [Fin.prod_univ_three]
    have hT_bound : ‖T (m 0) (m 1) (m 2)‖ ≤ ‖T‖ * (∏ i : Fin 3, ‖m i‖) := by
      have h_explicit : ‖T (m 0) (m 1) (m 2)‖ ≤ (‖T‖ * ‖m 0‖) * ‖m 1‖ * ‖m 2‖ := by
        calc ‖T (m 0) (m 1) (m 2)‖
            ≤ ‖T (m 0) (m 1)‖ * ‖m 2‖ := h2
          _ ≤ (‖T (m 0)‖ * ‖m 1‖) * ‖m 2‖ := by gcongr
          _ ≤ ((‖T‖ * ‖m 0‖) * ‖m 1‖) * ‖m 2‖ := by gcongr
          _ = (‖T‖ * ‖m 0‖) * ‖m 1‖ * ‖m 2‖ := by ring
      simpa [hprod, mul_assoc, mul_left_comm, mul_comm] using h_explicit
    rw [hm]; exact hT_bound


end Regularization

end
end Gaussian
