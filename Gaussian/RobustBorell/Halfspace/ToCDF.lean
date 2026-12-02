import Gaussian.RobustBorell.Epigraph.ToCDF
import Gaussian.RobustBorell.TimeReversal.HalfspaceNormalize

/-!
# Converting an `(n+1)`-dimensional halfspace to a CDF-of-affine function

In the epigraph argument, a robust set statement applied to the epigraph set `E(f) ⊆ ℝⁿ⁺¹` gives
a halfspace `H = {y | ⟨w,y⟩ ≥ c} ⊆ ℝⁿ⁺¹` close to `E(f)`.

Since `E(f)` is downward closed in the extra coordinate `z := y 0`, a halfspace close to it has
negative `z`-coefficient (`head_coeff_neg_of_epigraph_symmDiff_small`). Under the hypothesis
`w 0 < 0`, this file solves the halfspace inequality for `z`, identifies `H` as `E(Φ(affine))`,
and so obtains an `L¹` bound for `f` against `Φ(affine)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-! ## Rewriting a halfspace as an epigraph halfspace -/

/-- The head coefficient `w 0` of `w ∈ ℝⁿ⁺¹`. -/
def headCoeff (w : Fin (n + 1) → ℝ) : ℝ := w 0

/-- The tail coefficients `(w 1, …, w n)` of `w ∈ ℝⁿ⁺¹`. -/
def tailCoeff (w : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => w (Fin.succ i)

/-- The slope `aᵢ = wᵢ₊₁ / (-w 0)` of the epigraph halfspace equal to `{y | ⟨w,y⟩ ≥ c}` when
`w 0 < 0`. -/
def epigraphA_ofHalfspace (w : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => (tailCoeff (n := n) w i) / (-headCoeff (n := n) w)

/-- The offset `b = c / (-w 0)` of the epigraph halfspace equal to `{y | ⟨w,y⟩ ≥ c}` when
`w 0 < 0`. -/
def epigraphB_ofHalfspace (w : Fin (n + 1) → ℝ) (c : ℝ) : ℝ :=
  c / (-headCoeff (n := n) w)

/-- If `w 0 < 0`, the halfspace `{y | ⟨w,y⟩ ≥ c}` is the epigraph halfspace
`{(z, x) | z ≤ ⟪a, x⟫ - b}` with `a = epigraphA_ofHalfspace w` and
`b = epigraphB_ofHalfspace w c`. -/
lemma halfspaceSet_eq_epigraphHalfspace_of_head_neg
    (w : Fin (n + 1) → ℝ) (c : ℝ) (hw0 : w 0 < 0) :
    halfspaceSet (n := n + 1) w c =
      epigraphHalfspace (n := n) (epigraphA_ofHalfspace (n := n) w) (epigraphB_ofHalfspace (n := n) w c) := by
  classical
  ext y
  have hw0_ne : w 0 ≠ 0 := ne_of_lt hw0
  have hneg_pos : 0 < -w 0 := by linarith
  have hneg_ne : -w 0 ≠ 0 := ne_of_gt hneg_pos
  -- Expand sums into head+tail: `∑_{j:n+1} w j * y j = w0*y0 + ∑_{i:n} w_{i+1}*y_{i+1}`.
  have hsum :
      (∑ j : Fin (n + 1), w j * y j) = w 0 * y 0 + ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i) := by
    simp [Fin.sum_univ_succ]
  -- Rewrite the sum of a_i * y_{i+1} in terms of the original w.
  have hsum_a : (∑ i : Fin n, epigraphA_ofHalfspace (n := n) w i * y (Fin.succ i)) =
      (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (-w 0) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [epigraphA_ofHalfspace, tailCoeff, headCoeff]
    ring
  simp only [halfspaceSet, epigraphHalfspace, Set.mem_ofPred_eq, hsum,
    epigraphB_ofHalfspace, headCoeff, hsum_a]
  -- Now prove the iff by clearing denominators.
  constructor
  · intro h
    -- `w0*y0 + ∑ w_{i+1}*y_{i+1} ≥ c` implies `∑/(-w0) - y0 ≥ c/(-w0)`.
    have hineq : ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i) ≥ c - w 0 * y 0 := by linarith
    have hdiv : (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (-w 0) ≥ (c - w 0 * y 0) / (-w 0) := by
      exact div_le_div_of_nonneg_right hineq (le_of_lt hneg_pos)
    have hfinal : (c - w 0 * y 0) / (-w 0) = c / (-w 0) + y 0 := by field_simp; ring
    linarith
  · intro h
    -- `∑/(-w0) - y0 ≥ c/(-w0)` implies `w0*y0 + ∑ w_{i+1}*y_{i+1} ≥ c`.
    have hineq : (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (-w 0) ≥ c / (-w 0) + y 0 := by
      linarith
    have hmul : ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i) ≥ c + (-w 0) * y 0 := by
      have := mul_le_mul_of_nonneg_left hineq (le_of_lt hneg_pos)
      have h1 : (-w 0) * ((∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (-w 0)) =
          ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i) := by field_simp
      have h2 : (-w 0) * (c / (-w 0) + y 0) = c + (-w 0) * y 0 := by field_simp; ring
      linarith
    linarith

/-! ## SymmDiff-to-CDF `L¹` conversion -/

/-- If `f : ℝⁿ → (0,1)` is measurable, `w 0 < 0` and `γⁿ⁺¹(E(f) △ {y | ⟨w,y⟩ ≥ c}) ≤ 1`, then
`‖f - Φ(⟪a, ·⟫ - b)‖_{L¹(γ)} ≤ 1` for `a = epigraphA_ofHalfspace w` and
`b = epigraphB_ofHalfspace w c`. -/
theorem gaussianL1Distance'_cdfAffine_of_halfspace_symmDiff
    (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 < 0)
    (h_symm :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ (1 : ℝ)) :
    gaussianL1Distance' n f
        (cdfAffine (n := n) (epigraphA_ofHalfspace (n := n) w) (epigraphB_ofHalfspace (n := n) w c)) ≤ (1 : ℝ) := by
  -- Rewrite the halfspace as an epigraph halfspace and apply the generic conversion lemma.
  have hEq :
      halfspaceSet (n := n + 1) w c =
        epigraphHalfspace (n := n) (epigraphA_ofHalfspace (n := n) w) (epigraphB_ofHalfspace (n := n) w c) := by
    simpa using (halfspaceSet_eq_epigraphHalfspace_of_head_neg (n := n) (w := w) (c := c) hw0)
  have h_symm' :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f)
          (epigraphHalfspace (n := n) (epigraphA_ofHalfspace (n := n) w) (epigraphB_ofHalfspace (n := n) w c))) ≤ 1 := by
    simpa [hEq] using h_symm
  exact gaussianL1Distance'_cdfAffine_of_epigraph_symmDiff (n := n)
    (f := f) (hf := hf) (hf_strict := hf_strict)
    (a := epigraphA_ofHalfspace (n := n) w) (b := epigraphB_ofHalfspace (n := n) w c)
    h_symm'

end

end Gaussian.RobustBorell
