import Gaussian.RobustBorell.Epigraph.FlipHead
import Gaussian.RobustBorell.Halfspace.ToHypograph

/-!
# Preimages of half-spaces under `flipHead`

This file computes the preimages of half-spaces, epigraph half-spaces and hypograph half-spaces
under the map `flipHead`, which negates the head coordinate of `ℝⁿ⁺¹`. The epigraph argument
uses these identities to reduce the cases with a nonnegative head coefficient to the case
`w 0 < 0` (`gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The normal `w` with its head coefficient negated: `(-w 0, w 1, …, w n)`. -/
def flipHeadNormal (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then -w 0 else w i

lemma flipHeadNormal_apply_zero (w : Fin (n + 1) → ℝ) :
    flipHeadNormal (n := n) w 0 = -w 0 := by
  simp only [flipHeadNormal, ↓reduceIte]

lemma flipHeadNormal_apply_succ (w : Fin (n + 1) → ℝ) (i : Fin n) :
    flipHeadNormal (n := n) w (Fin.succ i) = w (Fin.succ i) := by
  have : (Fin.succ i : Fin (n + 1)) ≠ 0 := Fin.succ_ne_zero i
  simp only [flipHeadNormal, this, ↓reduceIte]

lemma preimage_flipHead_halfspaceSet (w : Fin (n + 1) → ℝ) (c : ℝ) :
    (flipHead (n := n)) ⁻¹' (halfspaceSet (n := n + 1) w c) =
      halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c := by
  classical
  ext y
  -- both sums equal `(-w0) * y0 + Σ tail`
  have hsum1 :
      (∑ j : Fin (n + 1), w j * (flipHead (n := n) y) j) =
        (-w 0) * y 0 + ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i) := by
    simp only [Fin.sum_univ_succ, flipHead_apply_zero, mul_neg, flipHead_apply_succ, mul_comm]
  have hsum2 :
      (∑ j : Fin (n + 1), (flipHeadNormal (n := n) w) j * y j) =
        (-w 0) * y 0 + ∑ i : Fin n, w (Fin.succ i) * y (Fin.succ i) := by
    simp only [flipHeadNormal, ite_mul, neg_mul, Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero]
  simp only [halfspaceSet, ge_iff_le, Set.preimage_ofPred_eq, Set.mem_ofPred_eq, hsum1, neg_mul, le_neg_add_iff_add_le,
    hsum2]
lemma preimage_flipHead_epigraphHalfspace (a : Fin n → ℝ) (b : ℝ) :
    (flipHead (n := n)) ⁻¹' (epigraphHalfspace (n := n) a b) =
      hypographHalfspace (n := n) (-a) b := by
  classical
  ext y
  simp only [epigraphHalfspace, sub_eq_add_neg, add_comm, ge_iff_le, le_neg_add_iff_add_le, Set.preimage_ofPred_eq,
    flipHead_apply_zero, flipHead_apply_succ, add_neg_le_iff_le_add, Set.mem_ofPred_eq, hypographHalfspace, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib, neg_neg]

lemma preimage_flipHead_hypographHalfspace (a : Fin n → ℝ) (b : ℝ) :
    (flipHead (n := n)) ⁻¹' (hypographHalfspace (n := n) a b) =
      epigraphHalfspace (n := n) (-a) b := by
  classical
  ext y
  simp only [hypographHalfspace, sub_eq_add_neg, ge_iff_le, le_add_neg_iff_add_le, Set.preimage_ofPred_eq,
    flipHead_apply_succ, flipHead_apply_zero, Set.mem_ofPred_eq, epigraphHalfspace, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, add_comm]

end

end Gaussian.RobustBorell
