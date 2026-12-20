import ForMathlib.LinearAlgebra.Matrix.FrobeniusCharacter
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Spectrum of the outer-product walk over a finite field

The walk adds the outer product of two independently uniform vectors,
including the zero vectors. A character at a frequency of rank r has
eigenvalue q⁻ʳ, where q is the field size. Averaging the first vector
detects the kernel of the frequency matrix.
-/

open Classical
open scoped BigOperators

namespace Matrix

variable {K m n R : Type*} [Field K] [Fintype K] [Fintype m] [Fintype n]
  [Field R] [CharZero R]

/-- The walk that adds the outer product of two independently uniform vectors. -/
noncomputable def rankOneOuterWalk : (Matrix m n K → R) →ₗ[R] Matrix m n K → R where
  toFun f T := 𝔼 v : n → K, 𝔼 u : m → K, f (T + vecMulVec u v)
  map_add' f g := by
    funext T
    simp only [Pi.add_apply, Finset.expect_add_distrib]
  map_smul' c f := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_expect]

/-- For a fixed right factor, averaging the left factor detects whether
the right factor lies in the kernel of the matrix frequency. -/
theorem expect_frobeniusChar_vecMulVec_left (ψ : AddChar K R) (hψ : ψ ≠ 0)
    (A : Matrix m n K) (v : n → K) :
    𝔼 u : m → K, frobeniusChar ψ A (vecMulVec u v) = if A *ᵥ v = 0 then 1 else 0 := by
  let L : (m → K) →ₗ[K] K := dotProductBilin K K (A *ᵥ v)
  have hL : L = 0 ↔ A *ᵥ v = 0 := by
    constructor
    · intro h
      funext i
      have hentry := congrArg (fun f : (m → K) →ₗ[K] K => f (Pi.single i 1)) h
      change (A *ᵥ v) ⬝ᵥ Pi.single i 1 = 0 at hentry
      rwa [dotProduct_single_one] at hentry
    · intro h
      apply LinearMap.ext
      intro u
      change (A *ᵥ v) ⬝ᵥ u = 0
      simp [h]
  calc
    _ = 𝔼 u, ψ (L u) := by
      apply Finset.expect_congr rfl
      intro u _
      rw [frobeniusChar_apply, frobeniusLinear_vecMulVec, dotProduct_comm]
      rfl
    _ = _ := by simpa only [hL] using LinearMap.expect_addChar_comp_eq_ite ψ hψ L

/-- The walk has eigenvalue q⁻ʳ on the character of a matrix of rank r. -/
theorem rankOneOuterWalk_frobeniusChar (ψ : AddChar K R) (hψ : ψ ≠ 0)
    (A T : Matrix m n K) :
    rankOneOuterWalk (frobeniusChar ψ A) T =
      ((Fintype.card K : R) ^ A.rank)⁻¹ * frobeniusChar ψ A T := by
  change (𝔼 v : n → K, 𝔼 u : m → K, frobeniusChar ψ A (T + vecMulVec u v)) = _
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_expect, expect_frobeniusChar_vecMulVec_left ψ hψ]
  change frobeniusChar ψ A T * (𝔼 v : n → K, if A.mulVecLin v = 0 then (1 : R) else 0) = _
  rw [LinearMap.expect_kernel_indicator (R := R) A.mulVecLin]
  rw [Matrix.finrank_range_mulVecLin]
  exact mul_comm _ _

/-- Matrix Fourier coefficients diagonalize the walk on arbitrary functions. -/
theorem rankOneOuterWalk_fourierExpansion (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (f : Matrix m n K → ℂ) (T : Matrix m n K) :
    rankOneOuterWalk f T =
      ∑ A, ((Fintype.card K : ℂ) ^ A.rank)⁻¹ * frobeniusFourierCoeff ψ f A *
        frobeniusChar ψ A T := by
  have hf : f = ∑ A : Matrix m n K, frobeniusFourierCoeff ψ f A • ⇑(frobeniusChar ψ A) := by
    funext B
    rw [Finset.sum_apply]
    exact (sum_frobeniusFourierCoeff_mul_char ψ hψ f B).symm
  calc
    rankOneOuterWalk f T =
        rankOneOuterWalk (∑ A : Matrix m n K, frobeniusFourierCoeff ψ f A • ⇑(frobeniusChar ψ A)) T :=
      congrArg (fun g => rankOneOuterWalk g T) hf
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        rankOneOuterWalk_frobeniusChar ψ hψ]
      apply Finset.sum_congr rfl
      intro A _
      ring

/-- In the basis of matrix characters the walk is diagonal. -/
theorem rankOneOuterWalk_toMatrix (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    LinearMap.toMatrix (frobeniusCharBasis ψ hψ) (frobeniusCharBasis ψ hψ) rankOneOuterWalk =
      diagonal (fun A : Matrix m n K => ((Fintype.card K : ℂ) ^ A.rank)⁻¹) := by
  ext A B
  have hB : rankOneOuterWalk (frobeniusCharBasis ψ hψ B) =
      ((Fintype.card K : ℂ) ^ B.rank)⁻¹ • frobeniusCharBasis ψ hψ B := by
    funext T
    simp only [frobeniusCharBasis_apply, Pi.smul_apply, smul_eq_mul, rankOneOuterWalk_frobeniusChar ψ hψ]
  rw [LinearMap.toMatrix_apply, hB, map_smul, Module.Basis.repr_self]
  by_cases h : A = B
  · subst A
    simp
  · simp [diagonal_apply_ne _ h, Ne.symm h]

/-- The characteristic polynomial has one factor per matrix frequency. -/
theorem rankOneOuterWalk_charpoly (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    (rankOneOuterWalk (K := K) (m := m) (n := n) (R := ℂ)).charpoly =
      ∏ A : Matrix m n K, (Polynomial.X - Polynomial.C (((Fintype.card K : ℂ) ^ A.rank)⁻¹)) := by
  rw [← LinearMap.charpoly_toMatrix _ (frobeniusCharBasis ψ hψ), rankOneOuterWalk_toMatrix ψ hψ,
    charpoly_diagonal]

/-- Group the characteristic polynomial by rank. The exponent of each
factor is the number of rectangular matrices of that rank. -/
theorem rankOneOuterWalk_charpoly_rank (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    (rankOneOuterWalk (K := K) (m := m) (n := n) (R := ℂ)).charpoly =
      ∏ r ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
        (Polynomial.X - Polynomial.C (((Fintype.card K : ℂ) ^ r)⁻¹)) ^
          Nat.card {A : Matrix m n K // A.rank = r} := by
  rw [rankOneOuterWalk_charpoly ψ hψ]
  symm
  let t := Finset.range (min (Fintype.card m) (Fintype.card n) + 1)
  have hmap (A : Matrix m n K) : A.rank ∈ t :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min A.rank_le_card_height A.rank_le_card_width))
  have h := Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (g := fun A : Matrix m n K => A.rank)
    (fun A _ => hmap A) (fun r => Polynomial.X - Polynomial.C (((Fintype.card K : ℂ) ^ r)⁻¹))
  refine Eq.trans ?_ h
  apply Finset.prod_congr rfl
  intro r _
  rw [Finset.prod_const]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end Matrix
