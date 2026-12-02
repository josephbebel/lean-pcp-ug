import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Positivity

/-!
# A forced entry of a positive assignment

If all permutation assignments have nonnegative cost, a positive assignment
has an entry whose presence forces positive cost. The proof subtracts its
permutation matrix from a sum of zero-cost permutation matrices and uses
Birkhoff's theorem on the nonnegative residual.
-/

namespace ForMathlib

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- Total cost of the assignment selected by a permutation. -/
def assignmentCost (A : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ℝ :=
  ∑ i, A i (π i)

/-- The linear functional whose values on permutation matrices are the assignment costs. -/
def assignmentPairing (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun M := ∑ i, ∑ j, A i j * M i j
  map_add' M N := by
    simp only [Matrix.add_apply, mul_add, sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    ring

variable [DecidableEq ι]

lemma assignmentPairing_permMatrix (A : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    assignmentPairing A (π.permMatrix ℝ) = assignmentCost A π := by
  simp [assignmentPairing, assignmentCost, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

lemma assignmentPairing_nonneg_of_common_sum (A M : Matrix ι ι ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hM : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j = s)
    (hcol : ∀ j, ∑ i, M i j = s)
    (hA : ∀ π, 0 ≤ assignmentCost A π) : 0 ≤ assignmentPairing A M := by
  obtain ⟨N, hN, rfl⟩ := (exists_mem_doublyStochastic_eq_smul_iff hs).2 ⟨hM, hrow, hcol⟩
  have hN' : N ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm ι} := by
    rwa [← doublyStochastic_eq_convexHull_permMatrix]
  have hmap : assignmentPairing A N ∈
      convexHull ℝ (assignmentPairing A '' {σ.permMatrix ℝ | σ : Equiv.Perm ι}) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨N, hN', rfl⟩
  have hsubset :
      assignmentPairing A '' {σ.permMatrix ℝ | σ : Equiv.Perm ι} ⊆ Set.Ici 0 := by
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    rw [Set.mem_Ici, assignmentPairing_permMatrix]
    exact hA σ
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg hs (convexHull_min hsubset (convex_Ici _) hmap)

/-- A positive assignment uses an entry used by no zero-cost assignment. -/
theorem exists_forcedEntry_of_assignmentCost_pos (A : Matrix ι ι ℝ)
    (hA : ∀ π, 0 ≤ assignmentCost A π) (π : Equiv.Perm ι)
    (hπ : 0 < assignmentCost A π) :
    ∃ i, ∀ ρ : Equiv.Perm ι, ρ i = π i → 0 < assignmentCost A ρ := by
  classical
  by_contra! h
  choose σ hσ hzero using h
  let M : Matrix ι ι ℝ := (∑ k, (σ k).permMatrix ℝ) - π.permMatrix ℝ
  have hnonneg : ∀ i j, 0 ≤ M i j := by
    intro i j
    simp only [M, Matrix.sub_apply, Matrix.sum_apply, sub_nonneg]
    calc
      π.permMatrix ℝ i j = (σ i).permMatrix ℝ i j := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hσ i]
      _ ≤ ∑ k, (σ k).permMatrix ℝ i j :=
        single_le_sum (fun k _ => (mem_doublyStochastic_iff_sum.mp
          (permMatrix_mem_doublyStochastic (R := ℝ) (σ := σ k))).1 i j) (mem_univ i)
  have hrow (i : ι) : ∑ j, M i j = (Fintype.card ι : ℝ) - 1 := by
    simp only [M, Matrix.sub_apply, Matrix.sum_apply, sum_sub_distrib]
    rw [sum_comm]
    simp only [sum_row_of_mem_doublyStochastic permMatrix_mem_doublyStochastic,
      sum_const, card_univ, nsmul_one]
  have hcol (j : ι) : ∑ i, M i j = (Fintype.card ι : ℝ) - 1 := by
    simp only [M, Matrix.sub_apply, Matrix.sum_apply, sum_sub_distrib]
    rw [sum_comm]
    simp only [sum_col_of_mem_doublyStochastic permMatrix_mem_doublyStochastic,
      sum_const, card_univ, nsmul_one]
  have hs : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
    by_cases hi : Nonempty ι
    · exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := ι))
    · have : IsEmpty ι := not_nonempty_iff.mp hi
      simp [assignmentCost] at hπ
  have hp := assignmentPairing_nonneg_of_common_sum A M hs hnonneg hrow hcol hA
  have hzero' (i : ι) : assignmentCost A (σ i) = 0 := le_antisymm (hzero i) (hA _)
  simp [M, map_sum, assignmentPairing_permMatrix, hzero'] at hp
  exact (not_le_of_gt hπ) hp

end ForMathlib
