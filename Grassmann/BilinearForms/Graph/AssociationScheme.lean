import Mathlib.LinearAlgebra.Matrix.Rank
import Grassmann.BilinearForms.Graph.RankOrbit
import Grassmann.BilinearForms.Characters

/-!
# The binary bilinear-forms association scheme

The rank-`j` relation joins two matrices when their difference has rank `j`.  Its
adjacency operator is therefore convolution by the indicator of the rank-`j` class.
This file proves the Fourier diagonalization of every such operator and identifies the
sum of the rank-zero and rank-one character spaces with functions whose Fourier support
has matrix rank at most one.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- The rank-`j` relation in the binary bilinear-forms association scheme. -/
def BilinearFormsRankRelation {p q : ℕ} (j : ℕ)
    (T S : MatrixSpace p q) : Prop :=
  (T - S).rank = j

/-- The unnormalized adjacency operator of the rank-`j` relation. -/
def bilinearFormsAdjacencyOperator (p q j : ℕ) :
    (MatrixSpace p q → ℝ) →ₗ[ℝ] (MatrixSpace p q → ℝ) where
  toFun f T := ∑ R : MatrixSpace p q with R.rank = j, f (T + R)
  map_add' f g := by
    funext T
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    funext T
    change (∑ R : MatrixSpace p q with R.rank = j, c * f (T + R)) =
      c * ∑ R : MatrixSpace p q with R.rank = j, f (T + R)
    rw [Finset.mul_sum]

/-- The eigenvalue of rank-class adjacency at the character indexed by `A`. -/
def bilinearFormsRankEigenvalue {p q : ℕ} (j : ℕ) (A : MatrixSpace p q) : ℝ :=
  ∑ R : MatrixSpace p q with R.rank = j, matrixCharacter A R

/-- A rank-class adjacency eigenvalue depends on its matrix frequency only through
the rank of that frequency. -/
theorem bilinearFormsRankEigenvalue_eq_of_rank_eq
    {p q j : ℕ} {A B : MatrixSpace p q} (hAB : A.rank = B.rank) :
    bilinearFormsRankEigenvalue j A = bilinearFormsRankEigenvalue j B := by
  obtain ⟨eDom, eCod, horbit⟩ :=
    exists_matrixLeftRightEquiv_apply_eq_of_rank_eq hAB
  unfold bilinearFormsRankEigenvalue
  have hmem : ∀ R : MatrixSpace p q,
      R ∈ (Finset.univ.filter fun S : MatrixSpace p q ↦ S.rank = j) ↔ R.rank = j := by
    simp
  rw [Finset.sum_subtype (Finset.univ.filter fun R : MatrixSpace p q ↦ R.rank = j)
    hmem (matrixCharacter A)]
  rw [Finset.sum_subtype (Finset.univ.filter fun R : MatrixSpace p q ↦ R.rank = j)
    hmem (matrixCharacter B)]
  let e := matrixRankClassDualEquiv j eDom eCod
  calc
    (∑ R : {R : MatrixSpace p q // R.rank = j}, matrixCharacter A R.1) =
        ∑ R : {R : MatrixSpace p q // R.rank = j}, matrixCharacter A (e R).1 := by
      exact (Equiv.sum_comp e
        (fun R : {R : MatrixSpace p q // R.rank = j} ↦ matrixCharacter A R.1)).symm
    _ = ∑ R : {R : MatrixSpace p q // R.rank = j}, matrixCharacter B R.1 := by
      apply Finset.sum_congr rfl
      intro R _
      change matrixCharacter A (matrixLeftRightDualEquiv eDom eCod R.1) =
        matrixCharacter B R.1
      rw [matrixCharacter_matrixLeftRightDualEquiv, horbit]

/-- Every matrix character is an eigenfunction of every rank-class adjacency operator. -/
theorem bilinearFormsAdjacencyOperator_matrixCharacter
    {p q : ℕ} (j : ℕ) (A : MatrixSpace p q) :
    bilinearFormsAdjacencyOperator p q j (matrixCharacter A) =
      bilinearFormsRankEigenvalue j A • matrixCharacter A := by
  funext T
  change (∑ R : MatrixSpace p q with R.rank = j, matrixCharacter A (T + R)) = _
  calc
    (∑ R : MatrixSpace p q with R.rank = j, matrixCharacter A (T + R)) =
        ∑ R : MatrixSpace p q with R.rank = j,
          matrixCharacter A T * matrixCharacter A R := by
      apply Finset.sum_congr rfl
      intro R _
      rw [matrixCharacter_add_right]
    _ = matrixCharacter A T *
        ∑ R : MatrixSpace p q with R.rank = j, matrixCharacter A R := by
      rw [Finset.mul_sum]
    _ = bilinearFormsRankEigenvalue j A * matrixCharacter A T := by
      rw [mul_comm]
      rfl

/-- Every rank-class adjacency operator is diagonal in the full matrix Fourier basis. -/
theorem bilinearFormsAdjacencyOperator_fourierExpansion
    {p q : ℕ} (j : ℕ) (f : MatrixSpace p q → ℝ) :
    bilinearFormsAdjacencyOperator p q j f =
      ∑ A : MatrixSpace p q,
        (bilinearFormsRankEigenvalue j A * matrixFourierCoeff f A) • matrixCharacter A := by
  have hinversion :
      f = ∑ A : MatrixSpace p q, matrixFourierCoeff f A • matrixCharacter A := by
    funext T
    simpa using matrixFourier_inversion f T
  calc
    bilinearFormsAdjacencyOperator p q j f =
        bilinearFormsAdjacencyOperator p q j
          (∑ A : MatrixSpace p q, matrixFourierCoeff f A • matrixCharacter A) := by
      exact congrArg (bilinearFormsAdjacencyOperator p q j) hinversion
    _ = ∑ A : MatrixSpace p q,
        bilinearFormsAdjacencyOperator p q j
          (matrixFourierCoeff f A • matrixCharacter A) := by
      rw [map_sum]
    _ = ∑ A : MatrixSpace p q,
        (bilinearFormsRankEigenvalue j A * matrixFourierCoeff f A) •
          matrixCharacter A := by
      apply Finset.sum_congr rfl
      intro A _
      rw [map_smul, bilinearFormsAdjacencyOperator_matrixCharacter, smul_smul, mul_comm]

/-- Fourier coefficients of rank-class adjacency are multiplied by the corresponding
character eigenvalue. -/
theorem matrixFourierCoeff_bilinearFormsAdjacencyOperator
    {p q : ℕ} (j : ℕ) (f : MatrixSpace p q → ℝ) (A : MatrixSpace p q) :
    matrixFourierCoeff (bilinearFormsAdjacencyOperator p q j f) A =
      bilinearFormsRankEigenvalue j A * matrixFourierCoeff f A := by
  rw [bilinearFormsAdjacencyOperator_fourierExpansion]
  rw [show (∑ B : MatrixSpace p q,
      (bilinearFormsRankEigenvalue j B * matrixFourierCoeff f B) • matrixCharacter B) =
      fun T ↦ ∑ B : MatrixSpace p q,
        (bilinearFormsRankEigenvalue j B * matrixFourierCoeff f B) *
          matrixCharacter B T by
    funext T
    simp]
  rw [matrixFourierCoeff_sum]
  simp [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]

/-- The span of all characters indexed by matrices of rank exactly `r`. -/
def bilinearFormsRankCharacterSpace (p q r : ℕ) :
    Submodule ℝ (MatrixSpace p q → ℝ) :=
  Submodule.span ℝ
    (Set.range fun A : {A : MatrixSpace p q // A.rank = r} ↦ matrixCharacter A.1)

/-- Membership in the rank-`r` character span is equivalent to Fourier support only at
matrix rank `r`. -/
theorem mem_bilinearFormsRankCharacterSpace_iff
    {p q r : ℕ} (f : MatrixSpace p q → ℝ) :
    f ∈ bilinearFormsRankCharacterSpace p q r ↔
      ∀ A : MatrixSpace p q, A.rank ≠ r → matrixFourierCoeff f A = 0 := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro g hg
      rcases hg with ⟨B, rfl⟩
      intro A hA
      rw [matrixFourierCoeff_character, ite_eq_right]
      intro hBA
      subst A
      exact hA B.2
    · intro A _
      unfold matrixFourierCoeff
      simp
      exact Probability.avg_const (α := MatrixSpace p q) 0
    · intro f₁ f₂ _ _ hf₁ hf₂ A hA
      change matrixFourierCoeff (fun T ↦ f₁ T + f₂ T) A = 0
      rw [matrixFourierCoeff_add, hf₁ A hA, hf₂ A hA, add_zero]
    · intro c g _ hg A hA
      change matrixFourierCoeff (fun T ↦ c * g T) A = 0
      rw [matrixFourierCoeff_const_mul, hg A hA, mul_zero]
  · intro hsupport
    have hinversion :
        f = ∑ A : MatrixSpace p q, matrixFourierCoeff f A • matrixCharacter A := by
      funext T
      simpa using matrixFourier_inversion f T
    rw [hinversion]
    apply Submodule.sum_mem
    intro A _
    by_cases hA : A.rank = r
    · exact (bilinearFormsRankCharacterSpace p q r).smul_mem _
        (Submodule.subset_span ⟨⟨A, hA⟩, rfl⟩)
    · rw [hsupport A hA]
      simp

/-- Every rank-character space is invariant under every adjacency operator of the
bilinear-forms association scheme. -/
theorem bilinearFormsRankCharacterSpace_invariant
    (p q r j : ℕ) {f : MatrixSpace p q → ℝ}
    (hf : f ∈ bilinearFormsRankCharacterSpace p q r) :
    bilinearFormsAdjacencyOperator p q j f ∈
      bilinearFormsRankCharacterSpace p q r := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    rcases hg with ⟨A, rfl⟩
    rw [bilinearFormsAdjacencyOperator_matrixCharacter]
    exact (bilinearFormsRankCharacterSpace p q r).smul_mem _
      (Submodule.subset_span ⟨A, rfl⟩)
  · rw [map_zero]
    exact (bilinearFormsRankCharacterSpace p q r).zero_mem
  · intro f₁ f₂ _ _ hf₁ hf₂
    rw [map_add]
    exact (bilinearFormsRankCharacterSpace p q r).add_mem hf₁ hf₂
  · intro c g _ hg
    rw [map_smul]
    exact (bilinearFormsRankCharacterSpace p q r).smul_mem c hg

/-- Every rank-character space is a simultaneous scalar eigenspace for the entire
bilinear-forms association scheme.  The scalar may be evaluated at any one frequency
of the specified rank. -/
theorem bilinearFormsRankCharacterSpace_commonEigen
    {p q r : ℕ} (j : ℕ) (A : MatrixSpace p q) (hA : A.rank = r)
    {f : MatrixSpace p q → ℝ} (hf : f ∈ bilinearFormsRankCharacterSpace p q r) :
    bilinearFormsAdjacencyOperator p q j f =
      bilinearFormsRankEigenvalue j A • f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    rcases hg with ⟨B, rfl⟩
    rw [bilinearFormsAdjacencyOperator_matrixCharacter]
    rw [bilinearFormsRankEigenvalue_eq_of_rank_eq (B.2.trans hA.symm)]
  · rw [map_zero, smul_zero]
  · intro f₁ f₂ _ _ hf₁ hf₂
    rw [map_add, hf₁, hf₂, smul_add]
  · intro c g _ hg
    rw [map_smul, hg]
    funext T
    change c * (bilinearFormsRankEigenvalue j A * g T) =
      bilinearFormsRankEigenvalue j A * (c * g T)
    ring

/-- The span of all matrix characters whose frequency has rank at most `d`. -/
def bilinearFormsRankAtMostCharacterSpace (p q d : ℕ) :
    Submodule ℝ (MatrixSpace p q → ℝ) :=
  Submodule.span ℝ
    (Set.range fun A : {A : MatrixSpace p q // A.rank ≤ d} ↦ matrixCharacter A.1)

/-- A real matrix function has Fourier rank at most `d` when every coefficient above
rank `d` vanishes. -/
def HasMatrixFourierRankAtMost {p q : ℕ} (d : ℕ)
    (f : MatrixSpace p q → ℝ) : Prop :=
  ∀ A : MatrixSpace p q, d < A.rank → matrixFourierCoeff f A = 0

/-- Fourier support of rank at most `d` is equivalent to membership in the span of
the characters indexed by matrices of rank at most `d`. -/
theorem mem_bilinearFormsRankAtMostCharacterSpace_iff
    {p q d : ℕ} (f : MatrixSpace p q → ℝ) :
    f ∈ bilinearFormsRankAtMostCharacterSpace p q d ↔
      HasMatrixFourierRankAtMost d f := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro g hg
      rcases hg with ⟨B, rfl⟩
      intro A hA
      rw [matrixFourierCoeff_character, ite_eq_right]
      intro hBA
      subst A
      exact (Nat.not_lt_of_ge B.2 hA).elim
    · intro A _
      unfold matrixFourierCoeff
      simp
      exact Probability.avg_const (α := MatrixSpace p q) 0
    · intro f₁ f₂ _ _ hf₁ hf₂ A hA
      change matrixFourierCoeff (fun T ↦ f₁ T + f₂ T) A = 0
      rw [matrixFourierCoeff_add, hf₁ A hA, hf₂ A hA, add_zero]
    · intro c g _ hg A hA
      change matrixFourierCoeff (fun T ↦ c * g T) A = 0
      rw [matrixFourierCoeff_const_mul, hg A hA, mul_zero]
  · intro hsupport
    have hinversion :
        f = fun T ↦ ∑ A : MatrixSpace p q,
          matrixFourierCoeff f A * matrixCharacter A T := by
      funext T
      exact matrixFourier_inversion f T
    rw [hinversion]
    rw [show (fun T ↦ ∑ A : MatrixSpace p q,
        matrixFourierCoeff f A * matrixCharacter A T) =
        ∑ A : MatrixSpace p q, matrixFourierCoeff f A • matrixCharacter A by
      funext T
      simp]
    apply Submodule.sum_mem
    intro A _
    by_cases hA : A.rank ≤ d
    · exact (bilinearFormsRankAtMostCharacterSpace p q d).smul_mem _
        (Submodule.subset_span ⟨⟨A, hA⟩, rfl⟩)
    · have hdA : d < A.rank := Nat.lt_of_not_ge hA
      rw [hsupport A hdA]
      simp

/-- The span of rank-zero and rank-one characters (the space `V₀ ⊕ V₁` of "Boolean Degree-One
Functions on Binary Bilinear Forms Graphs") is exactly the space of functions with no Fourier
coefficient at matrix rank at least two. -/
theorem mem_bilinearFormsRankAtMostOneCharacterSpace_iff
    {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    f ∈ bilinearFormsRankAtMostCharacterSpace p q 1 ↔
      ∀ A : MatrixSpace p q, 2 ≤ A.rank → matrixFourierCoeff f A = 0 := by
  rw [mem_bilinearFormsRankAtMostCharacterSpace_iff]
  rfl

/-- The rank-at-most-one character space is the sum of the exact rank-zero and
rank-one character spaces. -/
theorem bilinearFormsRankAtMostOneCharacterSpace_eq_sup
    (p q : ℕ) :
    bilinearFormsRankAtMostCharacterSpace p q 1 =
      bilinearFormsRankCharacterSpace p q 0 ⊔
        bilinearFormsRankCharacterSpace p q 1 := by
  apply le_antisymm
  · rw [bilinearFormsRankAtMostCharacterSpace, Submodule.span_le]
    rintro _ ⟨A, rfl⟩
    have hrank : A.1.rank = 0 ∨ A.1.rank = 1 := by omega
    rcases hrank with hrank | hrank
    · apply (show bilinearFormsRankCharacterSpace p q 0 ≤
          bilinearFormsRankCharacterSpace p q 0 ⊔
            bilinearFormsRankCharacterSpace p q 1 from le_sup_left)
      exact Submodule.subset_span ⟨⟨A.1, hrank⟩, rfl⟩
    · apply (show bilinearFormsRankCharacterSpace p q 1 ≤
          bilinearFormsRankCharacterSpace p q 0 ⊔
            bilinearFormsRankCharacterSpace p q 1 from le_sup_right)
      exact Submodule.subset_span ⟨⟨A.1, hrank⟩, rfl⟩
  · apply sup_le
    · rw [bilinearFormsRankCharacterSpace, Submodule.span_le]
      rintro _ ⟨A, rfl⟩
      exact Submodule.subset_span ⟨⟨A.1, by omega⟩, rfl⟩
    · rw [bilinearFormsRankCharacterSpace, Submodule.span_le]
      rintro _ ⟨A, rfl⟩
      exact Submodule.subset_span ⟨⟨A.1, by omega⟩, rfl⟩

/-- The exact rank-zero and rank-one Fourier character spaces intersect trivially. -/
theorem bilinearFormsRankZero_disjoint_rankOne (p q : ℕ) :
    Disjoint (bilinearFormsRankCharacterSpace p q 0)
      (bilinearFormsRankCharacterSpace p q 1) := by
  rw [Submodule.disjoint_def]
  intro f hf₀ hf₁
  have hcoeff : ∀ A : MatrixSpace p q, matrixFourierCoeff f A = 0 := by
    intro A
    by_cases hA : A.rank = 0
    · exact (mem_bilinearFormsRankCharacterSpace_iff f).1 hf₁ A (by omega)
    · exact (mem_bilinearFormsRankCharacterSpace_iff f).1 hf₀ A hA
  funext T
  calc
    f T = ∑ A : MatrixSpace p q,
        matrixFourierCoeff f A * matrixCharacter A T := matrixFourier_inversion f T
    _ = 0 := by simp [hcoeff]
    _ = (0 : MatrixSpace p q → ℝ) T := rfl

/-- A function lies in `V₀ ⊔ V₁`, the sum of the rank-zero and rank-one character spaces, iff it
has no Fourier coefficient at matrix rank at least two. -/
theorem mem_bilinearFormsRankZero_sup_rankOne_iff
    {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    f ∈ bilinearFormsRankCharacterSpace p q 0 ⊔
        bilinearFormsRankCharacterSpace p q 1 ↔
      ∀ A : MatrixSpace p q, 2 ≤ A.rank → matrixFourierCoeff f A = 0 := by
  rw [← bilinearFormsRankAtMostOneCharacterSpace_eq_sup]
  exact mem_bilinearFormsRankAtMostOneCharacterSpace_iff f

end
end Grassmann.BilinearForms
