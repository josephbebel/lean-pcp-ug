import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Cylinders
import Grassmann.BilinearForms.Fiber.Cylinder.CylinderFourier
import Grassmann.BilinearForms.Tensor.RankOneWalkInverse

/-!
# Fourier analysis of the disjoint cylinder union

The cylinder index stays summed with its character phase throughout the
Fourier calculation.
-/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

/-- The real indicator of the existing disjoint-cylinder union. -/
def crossCylinderUnionIndicator {n : ℕ} (t : BinaryVector n)
    (T : TensorSpace n n n) : ℝ := by
  classical
  exact if crossCylinderUnion t T then 1 else 0

/-- Equation (2.3): disjointness makes the sum an actual indicator. -/
theorem crossCylinderUnionIndicator_eq_sum {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) (T : TensorSpace n n n) :
    crossCylinderUnionIndicator t T =
      ∑ i : Fin n, if crossCylinder i t T then (1 : ℝ) else 0 := by
  classical
  by_cases hT : crossCylinderUnion t T
  · obtain ⟨i, hi⟩ := hT
    have hT : crossCylinderUnion t T := ⟨i, hi⟩
    rw [crossCylinderUnionIndicator, ite_eq_left hT, Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hj : ¬crossCylinder j t T := by
        intro hj
        exact hji (crossCylinder_index_unique ht hj hi)
      simp [hj]
    · simp
  · have hi (i : Fin n) : ¬crossCylinder i t T := by
      intro hi
      exact hT ⟨i, hi⟩
    simp [crossCylinderUnionIndicator, hT, hi]

/-- The normalized real mean uses the same exact count as Section 2. -/
theorem avg_crossCylinderUnionIndicator {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) :
    Probability.avg (crossCylinderUnionIndicator t) =
      (n : ℝ) / (2 : ℝ) ^ (n * (2 * n - 1)) := by
  classical
  unfold crossCylinderUnionIndicator
  rw [Probability.avg_dite_indicator]
  have h := binaryCrossCylinderUnion_density (n := n) ht
  unfold finiteDensity at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hreal := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at hreal
  exact hreal

/-- The signed coefficient of the physical disjoint union, retaining all phases. -/
theorem tensorFourierCoeff_crossCylinderUnion {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) (A : TensorSpace n n n) :
    tensorFourierCoeff (crossCylinderUnionIndicator t) A =
      (1 / (2 : ℝ) ^ (n * (2 * n - 1))) *
        ∑ i : Fin n, tensorCharacter A (cylinderOrigin i t) *
          (if A ∈ crossStrip i then 1 else 0) := by
  have hf : crossCylinderUnionIndicator t =
      fun T => ∑ i : Fin n, crossCylinderIndicator i t T := by
    funext T
    exact crossCylinderUnionIndicator_eq_sum t ht T
  rw [hf, tensorFourierCoeff_sum]
  simp_rw [tensorFourierCoeff_crossCylinderIndicator, mul_assoc]
  rw [Finset.mul_sum]

/-- The union has no Fourier mass above partition rank two. -/
theorem tensorFourierCoeff_crossCylinderUnion_eq_zero {n : ℕ}
    (t : BinaryVector n) (ht : t ≠ 0) (A : TensorSpace n n n)
    (hA : ¬IsPartitionRankAtMostTwo A) :
    tensorFourierCoeff (crossCylinderUnionIndicator t) A = 0 := by
  have hout (i : Fin n) : A ∉ crossStrip i := by
    intro hi
    exact hA (isPartitionRankAtMostTwo_of_mem_crossStrip i A hi)
  simp [tensorFourierCoeff_crossCylinderUnion t ht A, hout]

/-- Parseval places the entire indicator energy in the partition-rank-two locus. -/
theorem crossCylinderUnion_lowRankEnergy {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) :
    (∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A then
      tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 else 0) =
      (n : ℝ) / (2 : ℝ) ^ (n * (2 * n - 1)) := by
  calc
    _ = ∑ A : TensorSpace n n n,
        tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : IsPartitionRankAtMostTwo A
      · simp [hA]
      · simp [hA, tensorFourierCoeff_crossCylinderUnion_eq_zero t ht A hA]
    _ = Probability.avg (fun T => crossCylinderUnionIndicator t T ^ 2) :=
      (tensorFourier_parseval _).symm
    _ = Probability.avg (crossCylinderUnionIndicator t) := by
      apply Probability.avg_eq_of_const
      intro T
      simp [crossCylinderUnionIndicator]
    _ = _ := avg_crossCylinderUnionIndicator t ht

/-- Removing the mean leaves exactly `μ - μ²` nonconstant low-rank energy. -/
theorem crossCylinderUnion_nonconstantLowRankEnergy {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) :
    (∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A ∧ A ≠ 0 then
      tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 else 0) =
      (n : ℝ) / (2 : ℝ) ^ (n * (2 * n - 1)) -
        ((n : ℝ) / (2 : ℝ) ^ (n * (2 * n - 1))) ^ 2 := by
  have hzeroRank : IsPartitionRankAtMostTwo (0 : TensorSpace n n n) := by
    have hn : 0 < n := by
      by_contra hn
      have hn : n = 0 := by omega
      subst n
      exact ht (Subsingleton.elim _ _)
    exact isPartitionRankAtMostTwo_of_mem_crossStrip ⟨0, hn⟩ 0
      (Submodule.zero_mem _)
  have hsplit :
      (∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A then
        tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 else 0) =
      (∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A ∧ A ≠ 0 then
        tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 else 0) +
        tensorFourierCoeff (crossCylinderUnionIndicator t) 0 ^ 2 := by
    have h0 : (∑ A : TensorSpace n n n, if A = 0 then
        tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2 else 0) =
        tensorFourierCoeff (crossCylinderUnionIndicator t) 0 ^ 2 := by simp
    rw [← h0, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hA : A = 0
    · subst A
      simp [hzeroRank]
    · simp [hA]
  rw [crossCylinderUnion_lowRankEnergy t ht, tensorFourierCoeff_zero,
    avg_crossCylinderUnionIndicator t ht] at hsplit
  linarith

/-- The actual nonconstant rank-two Fourier projection is the centered indicator. -/
theorem crossCylinderUnion_nonconstantProjection {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) (T : TensorSpace n n n) :
    (∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A ∧ A ≠ 0 then
      tensorFourierCoeff (crossCylinderUnionIndicator t) A * tensorCharacter A T
      else 0) = crossCylinderUnionIndicator t T - Probability.avg (crossCylinderUnionIndicator t) := by
  have h0 : tensorCharacter (0 : TensorSpace n n n) T = 1 := by
    change matrixCharacter 0 (tensorFlattenUV n n n T) = 1
    simp
  have hsplit :
      (∑ A : TensorSpace n n n,
        tensorFourierCoeff (crossCylinderUnionIndicator t) A * tensorCharacter A T) =
      (∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A ∧ A ≠ 0 then
        tensorFourierCoeff (crossCylinderUnionIndicator t) A * tensorCharacter A T
        else 0) + tensorFourierCoeff (crossCylinderUnionIndicator t) 0 := by
    have hz : (∑ A : TensorSpace n n n, if A = 0 then
        tensorFourierCoeff (crossCylinderUnionIndicator t) A else 0) =
        tensorFourierCoeff (crossCylinderUnionIndicator t) 0 := by simp
    rw [← hz, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hz : A = 0
    · subst A
      simp [h0]
    · by_cases hr : IsPartitionRankAtMostTwo A
      · simp [hz, hr]
      · simp [hz, hr, tensorFourierCoeff_crossCylinderUnion_eq_zero t ht A hr]
  rw [← tensorFourier_inversion, tensorFourierCoeff_zero] at hsplit
  linarith

end Grassmann.BilinearForms.Cylinders
