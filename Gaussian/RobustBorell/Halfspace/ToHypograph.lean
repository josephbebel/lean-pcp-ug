import Gaussian.RobustBorell.Epigraph.ToCDF
import Gaussian.RobustBorell.Epigraph.FlipHead
import Gaussian.RobustBorell.TimeReversal.HalfspaceNormalize

/-!
# Rewriting an `(n+1)`-halfspace with positive head coefficient as a hypograph halfspace

The module `Gaussian.RobustBorell.Epigraph.ToCDF` handles the case `w 0 < 0`, rewriting a
general halfspace `{y | ⟨w,y⟩ ≥ c}` as a *vertical epigraph halfspace*
`{y | affine(tail y) - y 0 ≥ b}`.

This file gives the analogous algebraic rewrite for the case `0 < w 0`, which yields an “upper”
(hypograph) halfspace:

`{y | y 0 - affine(tail y) ≥ b}`

(`halfspaceSet_eq_hypographHalfspace_of_head_pos`). It also identifies the hypograph set of the
affine-CDF function `cdfAffine a (-b)` with `hypographHalfspace a b`. The file is purely
algebraic.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- A vertical *hypograph* halfspace in `ℝⁿ⁺¹`: `y 0 ≥ (∑ a_i * y_{i+1}) + b`. -/
def hypographHalfspace (a : Fin n → ℝ) (b : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | y 0 - (∑ i : Fin n, a i * y (Fin.succ i)) ≥ b}

/-- The head coefficient `w 0` of a vector `w ∈ ℝⁿ⁺¹`. -/
def headCoeffPos (w : Fin (n + 1) → ℝ) : ℝ := w 0

/-- The tail coefficients `i ↦ w (i+1)` of a vector `w ∈ ℝⁿ⁺¹`. -/
def tailCoeffPos (w : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => w (Fin.succ i)

/-- The slope `a_i = -w_{i+1} / w 0` of the hypograph halfspace equal to `{y | ⟨w,y⟩ ≥ c}`
when `0 < w 0`. -/
def hypographA_ofHalfspace (w : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => -(tailCoeffPos (n := n) w i) / (headCoeffPos (n := n) w)

/-- The offset `b = c / w 0` of the hypograph halfspace equal to `{y | ⟨w,y⟩ ≥ c}` when
`0 < w 0`. -/
def hypographB_ofHalfspace (w : Fin (n + 1) → ℝ) (c : ℝ) : ℝ :=
  c / (headCoeffPos (n := n) w)

lemma hypographSet_cdfAffine_eq_hypographHalfspace (a : Fin n → ℝ) (b : ℝ) :
    hypographSet (n := n) (cdfAffine (n := n) a (-b)) = hypographHalfspace (n := n) a b := by
  classical
  ext y
  simp [hypographSet, cdfAffine, hypographHalfspace, tail0, stdNormalCDF_quantile, sub_eq_add_neg]
  ring_nf

/-- If `0 < w 0`, the halfspace `{y | ⟨w,y⟩ ≥ c}` equals the hypograph halfspace
`{y | y 0 - ∑ a_i y_{i+1} ≥ b}` with `a_i = -w_{i+1}/w 0` and `b = c / w 0`. -/
lemma halfspaceSet_eq_hypographHalfspace_of_head_pos
    (w : Fin (n + 1) → ℝ) (c : ℝ) (hw0 : 0 < w 0) :
    halfspaceSet (n := n + 1) w c =
      hypographHalfspace (n := n)
        (hypographA_ofHalfspace (n := n) w)
        (hypographB_ofHalfspace (n := n) w c) := by
  classical
  ext y
  have hw0_ne : w 0 ≠ 0 := ne_of_gt hw0
  -- Split the sum into head+tail: `∑_{j:n+1} w j * y j = w0*y0 + ∑_{i:n} w_{i+1}*y_{i+1}`.
  have hsum :
      (∑ j : Fin (n + 1), w j * y j) = w 0 * y 0 + ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i) := by
    simp [Fin.sum_univ_succ]
  -- Rewrite the tail sum in terms of the hypograph parameters.
  have hsum_a :
      (∑ i : Fin n, hypographA_ofHalfspace (n := n) w i * y (Fin.succ i)) =
        - (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (w 0) := by
    -- Factor the scalar `-(1 / w 0)` out of the sum.
    have :
        (∑ i : Fin n, hypographA_ofHalfspace (n := n) w i * y (Fin.succ i)) =
          (-(1 / (w 0))) * (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) := by
      classical
      -- Rewrite each term and use `Finset.mul_sum`.
      simp [hypographA_ofHalfspace, tailCoeffPos, headCoeffPos, div_eq_mul_inv, Finset.mul_sum,
        mul_assoc, mul_left_comm, mul_comm]
    -- Turn the scalar multiple into a division.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

  simp only [halfspaceSet, hypographHalfspace, Set.mem_ofPred_eq, hsum, hsum_a,
    hypographB_ofHalfspace, headCoeffPos]
  constructor
  · intro h
    -- Divide by the positive scalar `w 0`.
    have hdiv :
        (w 0 * y 0 + ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (w 0) ≥ c / (w 0) := by
      exact div_le_div_of_nonneg_right h (le_of_lt hw0)
    -- Simplify the left-hand side.
    have :
        y 0 + (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (w 0) ≥ c / (w 0) := by
      -- `((w0*y0 + Σ)/w0) = y0 + Σ/w0`.
      have : (w 0 * y 0 + ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (w 0) =
          y 0 + (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (w 0) := by
        field_simp [hw0_ne]
      linarith [hdiv, this]
    -- Rewrite `y0 - (-(Σ)/w0)` as `y0 + Σ/w0`.
    have heq : y 0 - (-∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / w 0 =
        y 0 + (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / w 0 := by
      rw [neg_div, sub_neg_eq_add]
    linarith [heq]
  · intro h
    -- Multiply by the positive scalar `w 0`.
    have h' :
        c / (w 0) ≤ y 0 + (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (w 0) := by
      -- `h` is `y 0 - (-∑ i, ...) / w 0 ≥ c / w 0`.
      have heq : y 0 - (-∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / w 0 =
          y 0 + (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / w 0 := by
        rw [neg_div, sub_neg_eq_add]
      linarith [heq]
    have hmul :
        w 0 * (c / (w 0)) ≤
          w 0 * (y 0 + (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (w 0)) := by
      exact mul_le_mul_of_nonneg_left h' (le_of_lt hw0)
    have hleft : w 0 * (c / (w 0)) = c := by field_simp [hw0_ne]
    have hright :
        w 0 * (y 0 + (∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i)) / (w 0)) =
          w 0 * y 0 + ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i) := by
      field_simp [hw0_ne]
    linarith [hmul, hleft, hright]

end

end Gaussian.RobustBorell
