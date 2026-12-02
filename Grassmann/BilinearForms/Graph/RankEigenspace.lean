import Mathlib.LinearAlgebra.Eigenspace.Basic
import Grassmann.BilinearForms.Graph.Spectrum

/-!
# Rank-character spaces as graph eigenspaces

The eigenvalue of the rank-one relation (the bilinear-forms graph) is strictly decreasing in the
rank of the frequency.  Consequently the span `V_r` of the rank-`r` matrix characters is exactly
the corresponding eigenspace of the binary bilinear-forms graph, and it is a common eigenspace of
every rank relation of the association scheme.  In particular `V₀ ⊕ V₁` consists of the functions
with no Fourier coefficient of rank at least two.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The bilinear-forms graph eigenvalue is strictly decreasing with Fourier rank. -/
theorem bilinearFormsGraphEigenvalue_strictAnti (p q : ℕ) :
    StrictAnti (bilinearFormsGraphEigenvalue p q) := by
  intro r s hrs
  have hpow : (2 : ℝ) ^ r < (2 : ℝ) ^ s :=
    pow_lt_pow_right₀ (by norm_num) hrs
  have hinv : ((2 : ℝ) ^ s)⁻¹ < ((2 : ℝ) ^ r)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 hpow
  have hcard :
      0 < (Fintype.card (Fin p → F2) : ℝ) * Fintype.card (Fin q → F2) := by
    positivity
  unfold bilinearFormsGraphEigenvalue
  nlinarith [mul_lt_mul_of_pos_left hinv hcard]

/-- The standard eigenspace `V_r` of the binary bilinear-forms graph: the eigenspace of the
rank-one adjacency operator for the eigenvalue `bilinearFormsGraphEigenvalue p q r`. -/
def bilinearFormsStandardEigenspace (p q r : ℕ) :
    Submodule ℝ (MatrixSpace p q → ℝ) :=
  Module.End.eigenspace (bilinearFormsAdjacencyOperator p q 1)
    (bilinearFormsGraphEigenvalue p q r)

/-- Every rank-`r` character space lies in the eigenspace of every rank-class adjacency operator for
the eigenvalue at any frequency of rank `r`, so it is a common eigenspace of the whole
bilinear-forms association scheme. -/
theorem bilinearFormsRankCharacterSpace_le_schemeEigenspace
    {p q r : ℕ} (j : ℕ) (A : MatrixSpace p q) (hA : A.rank = r) :
    bilinearFormsRankCharacterSpace p q r ≤
      Module.End.eigenspace (bilinearFormsAdjacencyOperator p q j)
        (bilinearFormsRankEigenvalue j A) := by
  intro f hf
  rw [Module.End.mem_eigenspace_iff]
  exact bilinearFormsRankCharacterSpace_commonEigen j A hA hf

/-- The standard eigenspace `V_r` of the bilinear-forms graph is exactly the span of the matrix
characters whose frequency has rank `r`. -/
theorem bilinearFormsRankCharacterSpace_eq_standardEigenspace
    (p q r : ℕ) :
    bilinearFormsRankCharacterSpace p q r =
      bilinearFormsStandardEigenspace p q r := by
  apply le_antisymm
  · intro f hf
    unfold bilinearFormsStandardEigenspace
    rw [Module.End.mem_eigenspace_iff]
    exact bilinearFormsGraph_rankCharacterSpace_eigen p q r hf
  · intro f hf
    apply (mem_bilinearFormsRankCharacterSpace_iff f).2
    intro A hArank
    unfold bilinearFormsStandardEigenspace at hf
    rw [Module.End.mem_eigenspace_iff] at hf
    have hcoeff := congrArg (fun g : MatrixSpace p q → ℝ ↦ matrixFourierCoeff g A) hf
    change matrixFourierCoeff (bilinearFormsAdjacencyOperator p q 1 f) A =
      matrixFourierCoeff
        (fun T ↦ bilinearFormsGraphEigenvalue p q r * f T) A at hcoeff
    rw [matrixFourierCoeff_bilinearFormsAdjacencyOperator,
      bilinearFormsRankEigenvalue_one_eq_graphEigenvalue,
      matrixFourierCoeff_const_mul] at hcoeff
    have heigenNe :
        bilinearFormsGraphEigenvalue p q A.rank ≠
          bilinearFormsGraphEigenvalue p q r := by
      intro heq
      exact hArank ((bilinearFormsGraphEigenvalue_strictAnti p q).injective heq)
    have hproduct :
        (bilinearFormsGraphEigenvalue p q A.rank -
          bilinearFormsGraphEigenvalue p q r) * matrixFourierCoeff f A = 0 := by
      linarith
    exact (mul_eq_zero.mp hproduct).resolve_left (sub_ne_zero.mpr heigenNe)

/-- The first two standard graph eigenspaces form exactly the Fourier
rank-at-most-one space. -/
theorem bilinearFormsStandardEigenspace_zero_sup_one
    (p q : ℕ) :
    bilinearFormsStandardEigenspace p q 0 ⊔
        bilinearFormsStandardEigenspace p q 1 =
      bilinearFormsRankAtMostCharacterSpace p q 1 := by
  rw [← bilinearFormsRankCharacterSpace_eq_standardEigenspace p q 0]
  rw [← bilinearFormsRankCharacterSpace_eq_standardEigenspace p q 1]
  exact (bilinearFormsRankAtMostOneCharacterSpace_eq_sup p q).symm

/-- The standard `V₀` and `V₁` eigenspaces are an internal direct sum. -/
theorem bilinearFormsStandardEigenspace_zero_disjoint_one
    (p q : ℕ) :
    Disjoint (bilinearFormsStandardEigenspace p q 0)
      (bilinearFormsStandardEigenspace p q 1) := by
  rw [← bilinearFormsRankCharacterSpace_eq_standardEigenspace p q 0]
  rw [← bilinearFormsRankCharacterSpace_eq_standardEigenspace p q 1]
  exact bilinearFormsRankZero_disjoint_rankOne p q

/-- Membership in the standard space `V₀ ⊕ V₁` is exactly vanishing of all Fourier coefficients of
rank at least two. -/
theorem mem_bilinearFormsStandardEigenspace_zero_sup_one_iff
    {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    f ∈ bilinearFormsStandardEigenspace p q 0 ⊔
        bilinearFormsStandardEigenspace p q 1 ↔
      ∀ A : MatrixSpace p q, 2 ≤ A.rank → matrixFourierCoeff f A = 0 := by
  rw [bilinearFormsStandardEigenspace_zero_sup_one]
  exact mem_bilinearFormsRankAtMostOneCharacterSpace_iff f

end
end Grassmann.BilinearForms
