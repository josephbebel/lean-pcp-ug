import ForMathlib.LinearAlgebra.Matrix.RankOneAdjacency
import Grassmann.BilinearForms.Graph.AssociationScheme
import Grassmann.BilinearForms.RankOne.Walk
import Grassmann.BilinearForms.RankOne.Reindex

/-!
# Spectrum of the binary bilinear-forms graph

The graph relation is the rank-one member of the bilinear-forms association scheme.
Over `F₂`, every rank-one matrix has a unique factorization `u vᵀ` by two nonzero vectors.
Combining this with the eigenvalue of the outer-product walk (`rankOneMatrixWalk_matrixCharacter`)
gives the exact unnormalized graph eigenvalue `bilinearFormsGraphEigenvalue`, which depends only on
the rank of the frequency.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- Every matrix character is one at the zero matrix. -/
@[simp] theorem matrixCharacter_apply_zero {p q : ℕ} (A : MatrixSpace p q) :
    matrixCharacter A 0 = 1 := by
  simp [matrixCharacter]

/-- A zero left factor gives the zero outer product. -/
@[simp] theorem outerProduct_zero_left {p q : ℕ} (v : Fin q → F2) :
    outerProduct (0 : Fin p → F2) v = 0 := by
  ext i j
  simp [outerProduct]

/-- A zero right factor gives the zero outer product. -/
@[simp] theorem outerProduct_zero_right {p q : ℕ} (u : Fin p → F2) :
    outerProduct u (0 : Fin q → F2) = 0 := by
  ext i j
  simp [outerProduct]

/-- Inclusion-exclusion for a sum over pairs whose two coordinates are nonzero. -/
theorem sum_nonzero_product_eq_sum_sum_sub_cards_add_one
    {X Y : Type*} [Fintype X] [DecidableEq X] [Zero X]
    [Fintype Y] [DecidableEq Y] [Zero Y]
    (F : X → Y → ℝ) (hleft : ∀ y, F 0 y = 1) (hright : ∀ x, F x 0 = 1) :
    (∑ x : {x : X // x ≠ 0}, ∑ y : {y : Y // y ≠ 0}, F x.1 y.1) =
      (∑ x : X, ∑ y : Y, F x y) - Fintype.card X - Fintype.card Y + 1 := by
  simpa only [mul_one] using ForMathlib.sum_nonzero_pairs F 1 hleft hright

/-- Matrices of rank exactly one. -/
abbrev RankOneMatrix (p q : ℕ) := {A : MatrixSpace p q // A.rank = 1}

/-- A nonzero rank-at-most-one matrix has rank exactly one, and conversely. -/
def nonzeroRankOneEquivRankOne (p q : ℕ) :
    NonzeroRankOneMatrix p q ≃ RankOneMatrix p q where
  toFun A := ⟨A.1, by
    have hrankNe : A.1.rank ≠ 0 := by
      intro hrank
      exact A.2.1 (matrix_eq_zero_of_rank_eq_zero A.1 hrank)
    omega⟩
  invFun A := ⟨A.1, by
    constructor
    · intro hzero
      have hrank := A.2
      rw [hzero] at hrank
      norm_num at hrank
    · omega⟩
  left_inv A := by
    apply Subtype.ext
    rfl
  right_inv A := by
    apply Subtype.ext
    rfl

/-- Unique nonzero outer-product factorization, as an equivalence from pairs of nonzero vectors to
matrices of rank exactly one. -/
def nonzeroOuterEquivRankExactlyOne (p q : ℕ) :
    NonzeroVector p × NonzeroVector q ≃ RankOneMatrix p q :=
  (nonzeroOuterEquivRankOne p q).trans (nonzeroRankOneEquivRankOne p q)

/-- The rank-one adjacency eigenvalue is the character sum over pairs of nonzero outer
product factors. -/
theorem bilinearFormsRankEigenvalue_one_eq_sum_nonzeroOuter
    {p q : ℕ} (A : MatrixSpace p q) :
    bilinearFormsRankEigenvalue 1 A =
      ∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
        matrixCharacter A (outerProduct u.1 v.1) := by
  unfold bilinearFormsRankEigenvalue
  have hmem : ∀ R : MatrixSpace p q,
      R ∈ (Finset.univ.filter fun S : MatrixSpace p q ↦ S.rank = 1) ↔ R.rank = 1 := by
    simp
  rw [Finset.sum_subtype (Finset.univ.filter fun R : MatrixSpace p q ↦ R.rank = 1)
    hmem (matrixCharacter A)]
  calc
    (∑ R : RankOneMatrix p q, matrixCharacter A R.1) =
        ∑ pair : NonzeroVector p × NonzeroVector q,
          matrixCharacter A ((nonzeroOuterEquivRankExactlyOne p q pair).1) := by
      exact (Equiv.sum_comp (nonzeroOuterEquivRankExactlyOne p q)
        (fun R : RankOneMatrix p q ↦ matrixCharacter A R.1)).symm
    _ = ∑ pair : NonzeroVector p × NonzeroVector q,
        matrixCharacter A (outerProduct pair.1.1 pair.2.1) := by
      rfl
    _ = ∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
        matrixCharacter A (outerProduct u.1 v.1) := by
      rw [Fintype.sum_prod_type]

/-- The character sum over all outer products `u vᵀ` equals `2^p * 2^q * 2^(-rank A)`, the
normalized walk eigenvalue multiplied by the two ambient cardinalities. -/
theorem sum_sum_matrixCharacter_outerProduct
    {p q : ℕ} (A : MatrixSpace p q) :
    (∑ u : Fin p → F2, ∑ v : Fin q → F2,
        matrixCharacter A (outerProduct u v)) =
      Fintype.card (Fin p → F2) * Fintype.card (Fin q → F2) *
        ((2 : ℝ) ^ A.rank)⁻¹ := by
  have hwalk := rankOneMatrixWalk_matrixCharacter A (0 : MatrixSpace p q)
  unfold rankOneMatrixWalk Probability.avg at hwalk
  simp only [zero_add, matrixCharacter_apply_zero, mul_one] at hwalk
  rw [← Finset.sum_div] at hwalk
  rw [Finset.sum_comm]
  have hcardP : (Fintype.card (Fin p → F2) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin p → F2) ≠ 0)
  have hcardQ : (Fintype.card (Fin q → F2) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin q → F2) ≠ 0)
  have hpow : (2 : ℝ) ^ A.rank ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hcardP, hcardQ, hpow] at hwalk ⊢
  exact hwalk

/-- The exact unnormalized eigenvalue of the binary bilinear-forms graph at a frequency of rank
`r`: `2^p * 2^q / 2^r - 2^p - 2^q + 1`. -/
def bilinearFormsGraphEigenvalue (p q r : ℕ) : ℝ :=
  Fintype.card (Fin p → F2) * Fintype.card (Fin q → F2) * ((2 : ℝ) ^ r)⁻¹ -
    Fintype.card (Fin p → F2) - Fintype.card (Fin q → F2) + 1

/-- The rank-one adjacency eigenvalue depends only on the rank of the frequency. -/
theorem bilinearFormsRankEigenvalue_one_eq_graphEigenvalue
    {p q : ℕ} (A : MatrixSpace p q) :
    bilinearFormsRankEigenvalue 1 A = bilinearFormsGraphEigenvalue p q A.rank := by
  unfold bilinearFormsRankEigenvalue
  rw [Finset.sum_subtype _ (fun R : MatrixSpace p q => Finset.mem_filter_univ R) (matrixCharacter A)]
  rw [show (∑ R : RankOneMatrix p q, matrixCharacter A R.val) =
    ∑ R : RankOneMatrix p q, Matrix.frobeniusChar f2SignAddChar A R.val from rfl]
  have h := Matrix.sum_frobeniusChar_rankOne f2SignAddChar f2SignAddChar_ne_zero A
  rw [Fintype.card_fin, Fintype.card_fin] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply Finset.sum_congr
    · apply Finset.ext
      intro R
      simp only [Finset.mem_univ]
    · intro R _
      rfl
  · norm_num [Matrix.rankOneAdjacencyEigenvalue, bilinearFormsGraphEigenvalue, Fintype.card_fun,
      ZMod.card]

/-- The span of the rank-`r` characters is an eigenspace of the rank-one
bilinear-forms graph adjacency operator. -/
theorem bilinearFormsGraph_rankCharacterSpace_eigen
    (p q r : ℕ) {f : MatrixSpace p q → ℝ}
    (hf : f ∈ bilinearFormsRankCharacterSpace p q r) :
    bilinearFormsAdjacencyOperator p q 1 f =
      bilinearFormsGraphEigenvalue p q r • f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    rcases hg with ⟨A, rfl⟩
    rw [bilinearFormsAdjacencyOperator_matrixCharacter,
      bilinearFormsRankEigenvalue_one_eq_graphEigenvalue, A.2]
  · simp
  · intro f₁ f₂ _ _ hf₁ hf₂
    rw [map_add, hf₁, hf₂, smul_add]
  · intro c g _ hg
    rw [map_smul, hg, smul_smul, smul_smul]
    congr 1
    ring

end
end Grassmann.BilinearForms
