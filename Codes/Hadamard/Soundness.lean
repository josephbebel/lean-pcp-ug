import Codes.Hadamard.Basic
import Codes.ListDecoding.LocalDecoding
import Probability.Events.FiniteField

/-!
# Soundness of the quadratic-Hadamard multiplication test

This file proves the algebraic and probabilistic core of Lemma 6.12 (soundness against linear
words) of Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with polyloglog n queries via
modular composition*: if a linear Hadamard word `B` is not a quadratic-Hadamard word, then for
random `β, γ` the multiplication test `B(u_1)B(u_2)=B(u_3)` passes with probability at most
`2 / |F|`.

The other parts of that lemma, which involve DHK's initial verifier (Lemma 6.8) and the
subspace-versus-point consistency test, are not formalized here.
-/

namespace Codes
namespace Hadamard
open Probability

open scoped BigOperators

noncomputable section

variable {ι K : Type*}

/-- Matrix bilinear form `∑ i j, β_i γ_j c_ij`. -/
def matrixBilinearForm [Fintype ι] [Semiring K]
    (c : ι × ι → K) (β γ : ι → K) : K :=
  ∑ ij : ι × ι, β ij.1 * γ ij.2 * c ij

/-- The coefficient of `γ_j` in the matrix bilinear form after fixing `β`. -/
def columnCoeff [Fintype ι] [Semiring K]
    (c : ι × ι → K) (β : ι → K) (j : ι) : K :=
  hadamard (fun i => c (i, j)) β

/-- Rewrite a matrix bilinear form as a Hadamard value in the second input. -/
theorem matrixBilinearForm_eq_hadamard_columnCoeff [Fintype ι] [CommSemiring K]
    (c : ι × ι → K) (β γ : ι → K) :
    matrixBilinearForm c β γ = hadamard (columnCoeff c β) γ := by
  unfold matrixBilinearForm columnCoeff hadamard
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/--
Random-`β, γ` step of DHK Lemma 6.12, for a general matrix: if some
entry `c (i0, j0)` is nonzero, then `∑ i j, β_i γ_j c_ij = 0` with probability at most `2 / |F|`.

Proof: for fixed `β`, the expression is the linear form in `γ` with coefficients
`columnCoeff c β`. If its coefficient of `γ_{j0}` is nonzero, it vanishes with probability
`1 / |F|` over `γ`; that coefficient is a linear form in `β` with nonzero coefficient
`c (i0, j0)`, so it vanishes with probability `1 / |F|` over `β`.
-/
theorem matrixBilinearForm_zero_eventProb_le_two_div_card_of_entry_ne
    [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    (c : ι × ι → K) {i0 j0 : ι} (hc : c (i0, j0) ≠ 0) :
    eventProb (fun p : (ι → K) × (ι → K) => matrixBilinearForm c p.1 p.2 = 0)
      ≤ 2 / (Fintype.card K : ℝ) := by
  classical
  have : Nonempty (ι → K) := ⟨fun _ => 0⟩
  rw [eventProb_prod_eq_avg_right]
  calc
    Probability.avg
        (fun β : ι → K =>
          eventProb (fun γ : ι → K => matrixBilinearForm c β γ = 0))
        ≤ Probability.avg
            (fun β : ι → K =>
              Agreement.propIndicator (columnCoeff c β j0 = 0) +
                1 / (Fintype.card K : ℝ)) := by
          apply Probability.avg_le_avg'
          intro β
          by_cases hcol : columnCoeff c β j0 = 0
          · have hprob := eventProb_le_one
                (fun γ : ι → K => matrixBilinearForm c β γ = 0)
            have hnonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
              exact div_nonneg zero_le_one (Nat.cast_nonneg _)
            have hone : (1 : ℝ) ≤ 1 + 1 / (Fintype.card K : ℝ) := by
              linarith
            simpa [Agreement.propIndicator, hcol] using le_trans hprob hone
          · have hfiber :
                eventProb (fun γ : ι → K => matrixBilinearForm c β γ = 0) =
                  1 / (Fintype.card K : ℝ) := by
              have hevent :
                  (fun γ : ι → K => matrixBilinearForm c β γ = 0) =
                    (fun γ : ι → K => hadamard (columnCoeff c β) γ = 0) := by
                funext γ
                rw [matrixBilinearForm_eq_hadamard_columnCoeff]
              rw [hevent]
              exact linearFiber_eventProb (c := columnCoeff c β) (i := j0) hcol 0
            simp [Agreement.propIndicator, hcol, hfiber]
    _ = eventProb (fun β : ι → K => columnCoeff c β j0 = 0) +
          1 / (Fintype.card K : ℝ) := by
          rw [avg_add_const]
          rfl
    _ = 1 / (Fintype.card K : ℝ) + 1 / (Fintype.card K : ℝ) := by
          unfold columnCoeff
          rw [linearFiber_eventProb (c := fun i : ι => c (i, j0)) (i := i0) hc 0]
    _ = 2 / (Fintype.card K : ℝ) := by
          ring

/--
The quadratic-coordinate defect matrix of a linear Hadamard word.  Its
`(i,j)` entry is zero exactly when the quadratic coordinate agrees with the
product of the two linear coordinates.
-/
def quadraticCoordDefect [Sub K] [Mul K] (w : QuadraticIndex ι → K) : ι × ι → K :=
  fun ij => w (Sum.inl ij.1) * w (Sum.inl ij.2) - w (Sum.inr ij)

/--
The multiplication-test expression `B(u_1)B(u_2)-B(u_3)` of a linear word is the matrix bilinear
form of its quadratic-coordinate defect matrix (the displayed identity in DHK Lemma 6.12).
-/
theorem linearHadamard_mulTest_defect_eq_matrixBilinearForm
    [Fintype ι] [CommRing K]
    (w : QuadraticIndex ι → K) (β γ : ι → K) :
    hadamard w (linearQuery β) * hadamard w (linearQuery γ) -
        hadamard w (productQuery β γ) =
      matrixBilinearForm (quadraticCoordDefect w) β γ := by
  rw [linearHadamard_mulTest_defect]
  rfl

/--
If the linear word `w` has a quadratic coordinate `(i0, j0)` that differs from the product of the
linear coordinates `i0` and `j0`, then random `β, γ` pass the multiplication test with probability
at most `2 / |F|`.
-/
theorem linearHadamard_mulTest_zero_eventProb_le_two_div_card_of_pair_mismatch
    [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    (w : QuadraticIndex ι → K) {i0 j0 : ι}
    (hmis : w (Sum.inr (i0, j0)) ≠ w (Sum.inl i0) * w (Sum.inl j0)) :
    eventProb
        (fun p : (ι → K) × (ι → K) =>
          hadamard w (linearQuery p.1) * hadamard w (linearQuery p.2) -
              hadamard w (productQuery p.1 p.2) = 0)
      ≤ 2 / (Fintype.card K : ℝ) := by
  have hc : quadraticCoordDefect w (i0, j0) ≠ 0 := by
    intro hzero
    apply hmis
    exact (sub_eq_zero.mp hzero).symm
  have hmatrix := matrixBilinearForm_zero_eventProb_le_two_div_card_of_entry_ne
    (c := quadraticCoordDefect w) hc
  have hevent :
      (fun p : (ι → K) × (ι → K) =>
          hadamard w (linearQuery p.1) * hadamard w (linearQuery p.2) -
              hadamard w (productQuery p.1 p.2) = 0) =
        (fun p : (ι → K) × (ι → K) =>
          matrixBilinearForm (quadraticCoordDefect w) p.1 p.2 = 0) := by
    funext p
    rw [linearHadamard_mulTest_defect_eq_matrixBilinearForm]
  rw [hevent]
  exact hmatrix

/--
The multiplication-test part of DHK Lemma 6.12: if a
linear Hadamard word is not the quadratic-Hadamard encoding of its
first-coordinate block, then random `β, γ` pass the multiplication test with
probability at most `2 / |F|`.
-/
theorem linearHadamard_mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard
    [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    (w : QuadraticIndex ι → K)
    (hneq : w ≠ quadraticHadamardVector (fun i => w (Sum.inl i))) :
    eventProb
        (fun p : (ι → K) × (ι → K) =>
          hadamard w (linearQuery p.1) * hadamard w (linearQuery p.2) -
              hadamard w (productQuery p.1 p.2) = 0)
      ≤ 2 / (Fintype.card K : ℝ) := by
  rcases exists_pair_mismatch_of_ne_quadraticHadamardVector hneq with ⟨i, j, hmis⟩
  exact linearHadamard_mulTest_zero_eventProb_le_two_div_card_of_pair_mismatch w hmis

end

end Hadamard
end Codes
