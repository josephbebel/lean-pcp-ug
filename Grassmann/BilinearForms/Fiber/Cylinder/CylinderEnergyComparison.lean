import Grassmann.BilinearForms.Fiber.Cylinder.CylinderUnionFourier
import Grassmann.BilinearForms.Fiber.Cylinder.CylinderStripIntersections

/-! Signed diagonal and off-diagonal Fourier energy bounds for cylinder unions. -/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

/-- The unnormalized signed error in Lemma 3.1. The diagonal retains its
exact coefficient, while only distinct-cylinder overlaps are bounded. -/
theorem crossCylinderUnion_energy_diagonal_error {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) (B : Finset (TensorSpace n n n)) :
    |(∑ A ∈ B, tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) -
      (1 / (2 : ℝ) ^ (n * (2 * n - 1))) ^ 2 *
        ∑ i : Fin n, ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ)| ≤
      (n * (n - 1) : ℕ) * (1 / (2 : ℝ) ^ (n * (2 * n - 1))) ^ 2 *
        (2 : ℝ) ^ (2 * n) := by
  classical
  let delta : ℝ := 1 / (2 : ℝ) ^ (n * (2 * n - 1))
  let d (i : Fin n) (A : TensorSpace n n n) :=
    tensorCharacter A (cylinderOrigin i t) * (if A ∈ crossStrip i then (1 : ℝ) else 0)
  let P : Finset (Fin n × Fin n) := Finset.univ.offDiag
  have hdiag (i : Fin n) (A : TensorSpace n n n) :
      d i A ^ 2 = if A ∈ crossStrip i then 1 else 0 := by
    by_cases hA : A ∈ crossStrip i <;> simp [d, hA, tensorCharacter]
  have hsplit (A : TensorSpace n n n) :
      (∑ i : Fin n, d i A) ^ 2 =
        (∑ i : Fin n, if A ∈ crossStrip i then 1 else 0) +
          ∑ z ∈ P, d z.1 A * d z.2 A := by
    rw [pow_two, Finset.sum_mul_sum,
      ← Finset.sum_product _ _ (fun z : Fin n × Fin n => d z.1 A * d z.2 A),
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_diag]
    simp only [← pow_two, hdiag]
    rfl
  have hsumdiag : (∑ A ∈ B, ∑ i : Fin n, if A ∈ crossStrip i then (1 : ℝ) else 0) =
      ∑ i : Fin n, ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have herror :
      (∑ A ∈ B, tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) -
        delta ^ 2 * ∑ i : Fin n, ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ) =
      delta ^ 2 * ∑ z ∈ P, ∑ A ∈ B, d z.1 A * d z.2 A := by
    simp_rw [tensorFourierCoeff_crossCylinderUnion t ht, mul_pow]
    change (∑ A ∈ B, delta ^ 2 * (∑ i, d i A) ^ 2) - _ = _
    rw [← Finset.mul_sum]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hsumdiag,
      Finset.sum_comm (f := fun (A : TensorSpace n n n) (z : Fin n × Fin n) =>
        d z.1 A * d z.2 A)]
    ring
  have hcross (z : Fin n × Fin n) (hz : z ∈ P) :
      |∑ A ∈ B, d z.1 A * d z.2 A| ≤ (2 : ℝ) ^ (2 * n) := by
    have hne : z.1 ≠ z.2 := (Finset.mem_offDiag.mp hz).2.2
    have habs (A : TensorSpace n n n) :
        |d z.1 A * d z.2 A| =
          if A ∈ crossStrip z.1 ∧ A ∈ crossStrip z.2 then (1 : ℝ) else 0 := by
      by_cases hi : A ∈ crossStrip z.1 <;> by_cases hj : A ∈ crossStrip z.2
      · have hiSq := hdiag z.1 A
        have hjSq := hdiag z.2 A
        rw [ite_eq_left hi] at hiSq
        rw [ite_eq_left hj] at hjSq
        have hprodSq : (d z.1 A * d z.2 A) ^ 2 = 1 := by
          rw [mul_pow, hiSq, hjSq, one_mul]
        rw [ite_eq_left ⟨hi, hj⟩]
        have hprodAbs : |d z.1 A * d z.2 A| ^ 2 = 1 := by
          rw [sq_abs, hprodSq]
        nlinarith [abs_nonneg (d z.1 A * d z.2 A)]
      all_goals simp [d, hi, hj]
    have hcard : (B.filter (fun A => A ∈ crossStrip z.1 ∧ A ∈ crossStrip z.2)).card ≤
        2 ^ (2 * n) := by
      calc
        _ ≤ (Finset.univ.filter
            (fun A : TensorSpace n n n => A ∈ crossStrip z.1 ∧ A ∈ crossStrip z.2)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
        _ = 2 ^ (2 * n) := by
          rw [← Fintype.card_of_subtype _ (show ∀ A : TensorSpace n n n,
            A ∈ Finset.univ.filter
              (fun A => A ∈ crossStrip z.1 ∧ A ∈ crossStrip z.2) ↔
              A ∈ crossStrip z.1 ⊓ crossStrip z.2 by intro A; simp)]
          exact card_crossStrip_inf hne
    calc
      _ ≤ ∑ A ∈ B, |d z.1 A * d z.2 A| := Finset.abs_sum_le_sum_abs _ _
      _ = ((B.filter (fun A => A ∈ crossStrip z.1 ∧ A ∈ crossStrip z.2)).card : ℝ) := by
        simp_rw [habs]
        simp
      _ ≤ (2 : ℝ) ^ (2 * n) := by exact_mod_cast hcard
  have hPcard : P.card = n * (n - 1) := by
    simp [P, Finset.offDiag_card, Nat.mul_sub_left_distrib]
  change |(∑ A ∈ B, tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) -
      delta ^ 2 * ∑ i : Fin n, ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ)| ≤ _
  rw [herror, abs_mul, abs_of_nonneg (sq_nonneg delta)]
  calc
    _ ≤ delta ^ 2 * ∑ z ∈ P, |∑ A ∈ B, d z.1 A * d z.2 A| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg delta)
    _ ≤ delta ^ 2 * ∑ z ∈ P, (2 : ℝ) ^ (2 * n) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcross) (sq_nonneg delta)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hPcard]
      ring

/-- Lemma 3.1: the normalized energy on any frequency set differs from
the mean relative strip incidence by at most `(n-1) 2^(-2n^2+3n)`.
The error is written with natural powers and a reciprocal. -/
theorem crossCylinderUnion_energy_comparison {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) (B : Finset (TensorSpace n n n)) :
    |(∑ A ∈ B, tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) /
        ((n : ℝ) * (1 / (2 : ℝ) ^ (n * (2 * n - 1)))) -
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ) /
          (Fintype.card {A : TensorSpace n n n // A ∈ crossStrip i} : ℝ)| ≤
      ((n - 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (n * (2 * n - 1))) *
        (2 : ℝ) ^ (2 * n) := by
  classical
  have hn : n ≠ 0 := by
    intro hn
    subst n
    exact ht (Subsingleton.elim _ _)
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let delta : ℝ := 1 / (2 : ℝ) ^ (n * (2 * n - 1))
  have hdelta : 0 < delta := by positivity
  have hdenom : 0 < (n : ℝ) * delta := mul_pos hnR hdelta
  have hincidence : (∑ i : Fin n,
      ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ) /
        (Fintype.card {A : TensorSpace n n n // A ∈ crossStrip i} : ℝ)) =
      delta * ∑ i : Fin n, ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ) := by
    simp_rw [card_crossStrip, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [delta]
    ring
  rw [hincidence]
  change |(∑ A ∈ B, tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) /
      ((n : ℝ) * delta) - (1 / (n : ℝ)) *
        (delta * ∑ i : Fin n, ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ))| ≤ _
  have hnormalize :
      (∑ A ∈ B, tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) /
        ((n : ℝ) * delta) - (1 / (n : ℝ)) *
          (delta * ∑ i : Fin n, ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ)) =
      ((∑ A ∈ B, tensorFourierCoeff (crossCylinderUnionIndicator t) A ^ 2) -
        delta ^ 2 * ∑ i : Fin n, ((B.filter (fun A => A ∈ crossStrip i)).card : ℝ)) /
          ((n : ℝ) * delta) := by
    field_simp [ne_of_gt hnR, ne_of_gt hdelta]
  rw [hnormalize, abs_div, abs_of_pos hdenom]
  apply (div_le_iff₀ hdenom).2
  convert crossCylinderUnion_energy_diagonal_error t ht B using 1
  simp only [delta, Nat.cast_mul]
  ring

end Grassmann.BilinearForms.Cylinders
