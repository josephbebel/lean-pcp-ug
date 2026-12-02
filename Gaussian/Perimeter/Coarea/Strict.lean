import Gaussian.Perimeter.Coarea.Basic

/-!
# Gaussian coarea upper bound for strict superlevel sets

For a `C¹` function `u : ℝⁿ → [0,1]` with integrable gradient norm, this module states three
upper bounds on the Gaussian perimeter of the strict superlevel sets `{u > t}`: a per-level bound
by a `liminf` of smoothed kernel integrals, and the integrated bound
`∫_{t∈(0,1]} Per_γ({u > t}) ≤ ∫ ‖∇u‖ dγ` in `lintegral` and `toReal` form. These are used in
Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*. The proofs are in
`Gaussian.Perimeter.Coarea.Basic`; this module re-exports them under shorter names.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- Per-level bound for strict superlevel sets: for `t ∈ (0,1]`, the Gaussian perimeter of
`{u > t}` is at most the `liminf` over `k` of `∫ K_{ε_k}(u x - t) ‖∇u(x)‖ dγ`, where `K_ε` is the
one-sided smooth-step kernel `BV.oneSidedKernel` and `ε_k = BV.epsSeq k`. -/
theorem strictCoareaIoc_perLevel
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≤
      Filter.liminf
          (fun k : ℕ =>
            ∫⁻ x : Fin n → ℝ,
              ENNReal.ofReal
                  (Gaussian.BV.oneSidedKernel (ε := Gaussian.BV.epsSeq k) (Gaussian.BV.epsSeq_pos k)
                    (u x - t)) *
                ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
              ∂(gaussianPi n))
          Filter.atTop := by
  simpa using
    strictCoareaIoc_perLevel_gaussianPerimeter_le_liminf_oneSidedKernel
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int (t := t) ht

/-- Strict coarea upper bound in `lintegral` form: `∫⁻_{t∈(0,1]} Per_γ({u > t}) ≤ ∫ ‖∇u‖ dγ`. -/
theorem strictCoareaIoc_lintegral
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≤
      ENNReal.ofReal
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) := by
  simpa using
    strictCoareaIoc_lintegral_gaussianPerimeter_superlevel_le_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int

/-- Strict coarea upper bound in real-integral form:
`∫_{t∈(0,1]} (Per_γ({u > t})).toReal ≤ ∫ ‖∇u‖ dγ`. -/
theorem strictCoareaIoc_integral
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n)) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  simpa using
    strictCoareaIoc_hstrict_blocker_of_contDiff
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int

end

end Gaussian
