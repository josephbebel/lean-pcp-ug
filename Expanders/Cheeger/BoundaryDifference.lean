import Expanders.Cheeger.Finite

/-!
# Boundary mass of a difference of regions

A finite cut inequality for reversible kernels.  Every undirected crossing of `R \ R'` crosses
`R` or `R'`, and reversibility identifies the two orientations of a crossing edge.  Thus two
regions with boundary mass at most `η` have difference boundary at most `2 * η`.
-/

namespace Expanders.Cheeger.ReversibleKernel

/-- The boundary mass of `R \ R'` is at most the sum of the boundary masses of `R` and `R'`. -/
theorem boundaryMass_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : ReversibleKernel V) (R R' : Finset V) :
    M.boundaryMass (R \ R') ≤ M.boundaryMass R + M.boundaryMass R' := by
  have hpoint (e : V × V) :
      |setIndicator (R \ R') e.1 - setIndicator (R \ R') e.2| ≤
        |setIndicator R e.1 - setIndicator R e.2| +
          |setIndicator R' e.1 - setIndicator R' e.2| := by
    by_cases hx : e.1 ∈ R <;> by_cases hx' : e.1 ∈ R' <;>
      by_cases hy : e.2 ∈ R <;> by_cases hy' : e.2 ∈ R' <;>
      simp [setIndicator, hx, hx', hy, hy']
  have hmass := M.edgeProbability.avg_le_of_pointwise hpoint
  rw [M.edgeProbability.avg_add,
    M.edgeProbability_abs_setIndicator_diff_avg (R \ R'),
    M.edgeProbability_abs_setIndicator_diff_avg R,
    M.edgeProbability_abs_setIndicator_diff_avg R'] at hmass
  linarith

end Expanders.Cheeger.ReversibleKernel
