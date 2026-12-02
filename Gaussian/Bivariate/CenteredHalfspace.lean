import Mathlib.Analysis.Normed.Ring.Basic
open Finset

namespace Gaussian

open BigOperators Real

variable {n r : ℕ}

/-!
# Centered halfspaces

For an odd function `L` (in particular a linear form) and `H = {x | L x ≥ 0}`, the intersection
`H ∩ {x | -x ∈ H}` is the hyperplane `{x | L x = 0}`; the file states this in general and for
`L x = ∑ᵢ aᵢxᵢ` on `Fin n → ℝ`. -/

/-- For `L` with `L (-x) = -L x` and `H = {x | L x ≥ 0}`:
  `H ∩ {x | -x ∈ H} = {x | L x = 0}`.

For a halfspace `H` through the origin this reduces `P[X ∈ H, -X ∈ H]` to the measure of the
hyperplane `{L = 0}`, which is zero for a nonzero linear form under a Gaussian measure; so the
noise stability of `H` at correlation `-1` vanishes. -/
lemma centered_halfspace_inter_eq_hyperplane {α : Type*} [AddGroup α]
    (L : α → ℝ) (hL_neg : ∀ x, L (-x) = -L x) :
    {x | L x ≥ 0} ∩ {x | L (-x) ≥ 0} = {x | L x = 0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hL_neg]
  constructor
  · intro ⟨h1, h2⟩
    linarith
  · intro h
    constructor <;> linarith

/-- The linear form `L(x) = ∑ᵢ aᵢxᵢ` on `Fin n → ℝ` is odd: `L(-x) = -L(x)`. -/
lemma linearForm_neg {n : ℕ} (a : Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ i, a i * ((-x) i) = -∑ i, a i * x i := by
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- `centered_halfspace_inter_eq_hyperplane` for `L(x) = ∑ᵢ aᵢxᵢ` on `Fin n → ℝ`. -/
lemma centered_halfspace_inter_eq_hyperplane_fin (n : ℕ) (a : Fin n → ℝ) :
    {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0} ∩
    {x : Fin n → ℝ | ∑ i, a i * (-x i) ≥ 0} =
    {x : Fin n → ℝ | ∑ i, a i * x i = 0} := by
  have hL_neg : ∀ x : Fin n → ℝ, ∑ i, a i * (-x i) = -∑ i, a i * x i := by
    intro x
    simp only [mul_neg, Finset.sum_neg_distrib]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hL_neg]
  constructor
  · intro ⟨h1, h2⟩; linarith
  · intro h; constructor <;> linarith

end Gaussian
