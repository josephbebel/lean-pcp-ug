import Invariance.FKMW.Sigma.Expressions

/-!
# Nonnegativity of slice influences

Pairwise and coordinate slice influences are nonnegative, and so is any uniform upper bound
`τslice` on them.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

lemma pairwiseSliceInfluence_nonneg {n r : ℕ} (hrn : r ≤ n)
    (f : Slice n r → ℝ) (i j : Fin n) :
    0 ≤ pairwiseSliceInfluence (n := n) (r := r) f i j := by
  classical
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  unfold pairwiseSliceInfluence
  refine avg_nonneg ?_
  intro S
  by_cases h : i ∈ S.val ∧ j ∉ S.val
  ·
    have hsq : 0 ≤ (f S - f (Slice.swap S i h.1 j h.2)) ^ 2 := sq_nonneg _
    simpa [h] using hsq
  ·
    by_cases h' : j ∈ S.val ∧ i ∉ S.val
    ·
      have hsq : 0 ≤ (f S - f (Slice.swap S j h'.1 i h'.2)) ^ 2 := sq_nonneg _
      simpa [h, h'] using hsq
    ·
      simp [h, h']

lemma sliceInfluence_nonneg {n r : ℕ} (hn_pos : 0 < n) (hrn : r ≤ n) (f : Slice n r → ℝ)
    (i : Fin n) :
    0 ≤ sliceInfluence (n := n) (r := r) f i := by
  classical
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  unfold sliceInfluence
  have hn_posR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos
  have hfac_nonneg : 0 ≤ (1 / (n : ℝ) : ℝ) := (one_div_pos.mpr hn_posR).le
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, pairwiseSliceInfluence (n := n) (r := r) f i j := by
    refine Finset.sum_nonneg ?_
    intro j _hj
    exact pairwiseSliceInfluence_nonneg (n := n) (r := r) hrn f i j
  exact mul_nonneg hfac_nonneg hsum_nonneg

lemma tauSlice_nonneg_of_uniform_le
    {n r : ℕ} (hn_pos : 0 < n) (hrn : r ≤ n)
    (f : Slice n r → ℝ) (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
    0 ≤ τslice := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn_pos
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  have hinf_nonneg :
      0 ≤ sliceInfluence (n := n) (r := r) f i :=
    sliceInfluence_nonneg (n := n) (r := r) hn_pos hrn f i
  exact le_trans hinf_nonneg (h_low_influence i)

end

end

end

end Invariance.FKMW
