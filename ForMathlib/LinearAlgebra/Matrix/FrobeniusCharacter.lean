import ForMathlib.Algebra.BigOperators.LinearCharacter
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Additive characters of matrix spaces

Pair matrices entrywise and apply a fixed nontrivial scalar character.
The pairing identifies matrix frequencies with all complex additive
characters and gives the matrix Fourier inversion formula.
-/

open Classical
open scoped BigOperators

namespace AddChar

/-- A finite field has a nontrivial complex additive character. -/
theorem exists_complex_ne_zero (K : Type*) [Field K] [Fintype K] :
    ∃ ψ : AddChar K ℂ, ψ ≠ 0 := by
  have ht : 1 < Fintype.card (AddChar K ℂ) := by rw [AddChar.card_eq]; exact Fintype.one_lt_card
  let _ := Fintype.one_lt_card_iff_nontrivial.mp ht
  exact exists_ne 0

end AddChar

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- The Frobenius pairing with a fixed matrix, as a linear functional. -/
def frobeniusLinear (A : Matrix m n K) : Matrix m n K →ₗ[K] K where
  toFun B := ∑ i, ∑ j, A i j * B i j
  map_add' B C := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c B := by
    simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem frobeniusLinear_apply (A B : Matrix m n K) :
    A.frobeniusLinear B = ∑ i, ∑ j, A i j * B i j := rfl

theorem frobeniusLinear_comm (A B : Matrix m n K) :
    A.frobeniusLinear B = B.frobeniusLinear A := by
  simp only [frobeniusLinear_apply, mul_comm]

theorem frobeniusLinear_sub (A B : Matrix m n K) :
    (A - B).frobeniusLinear = A.frobeniusLinear - B.frobeniusLinear := by
  ext C
  simp only [LinearMap.sub_apply, frobeniusLinear_apply, Matrix.sub_apply,
    sub_mul, Finset.sum_sub_distrib]

@[simp] theorem frobeniusLinear_eq_zero (A : Matrix m n K) :
    A.frobeniusLinear = 0 ↔ A = 0 := by
  classical
  constructor
  · intro h
    ext i j
    have hentry := congrArg (fun L : Matrix m n K →ₗ[K] K =>
      L (Matrix.single i j 1)) h
    simpa [frobeniusLinear_apply, Matrix.single, mul_ite, ite_and] using hentry
  · rintro rfl
    ext B
    simp [frobeniusLinear_apply]

/-- Pairing with an outer product amounts to one matrix–vector multiplication. -/
theorem frobeniusLinear_vecMulVec (A : Matrix m n K) (u : m → K) (v : n → K) :
    A.frobeniusLinear (vecMulVec u v) = u ⬝ᵥ (A *ᵥ v) := by
  simp only [frobeniusLinear_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_left_comm]

/-- Apply a scalar additive character to the Frobenius pairing. -/
def frobeniusChar {R : Type*} [Monoid R] (ψ : AddChar K R) (A : Matrix m n K) :
    AddChar (Matrix m n K) R :=
  ψ.compAddMonoidHom A.frobeniusLinear.toAddMonoidHom

theorem frobeniusChar_apply {R : Type*} [Monoid R] (ψ : AddChar K R) (A B : Matrix m n K) :
    frobeniusChar ψ A B = ψ (A.frobeniusLinear B) := rfl

section Finite

variable [Fintype K]

/-- Every nonzero matrix frequency averages to zero under a nontrivial
scalar additive character. -/
theorem expect_frobeniusChar_eq_ite {R : Type*} [Field R] [CharZero R]
    (ψ : AddChar K R) (hψ : ψ ≠ 0) (A : Matrix m n K) :
    𝔼 B, frobeniusChar ψ A B = if A = 0 then 1 else 0 := by
  simpa only [frobeniusChar_apply, frobeniusLinear_eq_zero] using
    LinearMap.expect_addChar_comp_eq_ite ψ hψ A.frobeniusLinear

theorem frobeniusChar_injective {R : Type*} [Field R] [CharZero R]
    (ψ : AddChar K R) (hψ : ψ ≠ 0) : Function.Injective (frobeniusChar (m := m) (n := n) ψ) := by
  intro A B h
  have hsub : frobeniusChar ψ (A - B) = 0 := by
    ext T
    rw [frobeniusChar_apply, frobeniusLinear_sub, LinearMap.sub_apply]
    have hT := congrArg (fun χ : AddChar (Matrix m n K) R => χ T) h
    change ψ (A.frobeniusLinear T) = ψ (B.frobeniusLinear T) at hT
    rw [sub_eq_add_neg, ψ.map_add_eq_mul, hT, ← ψ.map_add_eq_mul]
    simp
  have hmean := expect_frobeniusChar_eq_ite ψ hψ (A - B)
  rw [hsub] at hmean
  by_contra hne
  simp [sub_ne_zero.mpr hne] at hmean

/-- Every complex additive character of the matrix space is obtained from
exactly one matrix frequency. -/
noncomputable def frobeniusCharEquiv (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    Matrix m n K ≃ AddChar (Matrix m n K) ℂ :=
  Equiv.ofBijective (frobeniusChar ψ) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨frobeniusChar_injective ψ hψ, (AddChar.card_eq).symm⟩)

/-- The complex character basis indexed by matrix frequencies. -/
noncomputable def frobeniusCharBasis (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    Module.Basis (Matrix m n K) ℂ (Matrix m n K → ℂ) :=
  (AddChar.complexBasis (Matrix m n K)).reindex (frobeniusCharEquiv ψ hψ).symm

@[simp] theorem frobeniusCharBasis_apply (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (A : Matrix m n K) : frobeniusCharBasis ψ hψ A = ⇑(frobeniusChar ψ A) := by
  simp only [frobeniusCharBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    AddChar.complexBasis_apply]
  rfl

/-- The coefficient using the conjugate of the matrix character, expressed
by negating the matrix argument. -/
noncomputable def frobeniusFourierCoeff (ψ : AddChar K ℂ) (f : Matrix m n K → ℂ)
    (A : Matrix m n K) : ℂ :=
  𝔼 B, f B * frobeniusChar ψ A (-B)

/-- Fourier inversion in matrix-frequency coordinates. -/
theorem sum_frobeniusFourierCoeff_mul_char (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (f : Matrix m n K → ℂ) (T : Matrix m n K) :
    (∑ A, frobeniusFourierCoeff ψ f A * frobeniusChar ψ A T) = f T := by
  classical
  have hproduct (A : Matrix m n K) :
      frobeniusFourierCoeff ψ f A * frobeniusChar ψ A T =
        𝔼 B, f B * frobeniusChar ψ A (-B + T) := by
    rw [frobeniusFourierCoeff, Finset.expect_mul]
    apply Finset.expect_congr rfl
    intro B _
    rw [mul_assoc, AddChar.map_add_eq_mul]
  simp_rw [hproduct]
  rw [← Finset.expect_sum_comm]
  have hsum (B : Matrix m n K) :
      (∑ A, f B * frobeniusChar ψ A (-B + T)) =
        if B = T then (Fintype.card (Matrix m n K) : ℂ) * f B else 0 := by
    have hreindex := (frobeniusCharEquiv (m := m) (n := n) ψ hψ).sum_comp
      (fun χ => χ (-B + T))
    change (∑ A, frobeniusChar ψ A (-B + T)) = _ at hreindex
    rw [← Finset.mul_sum, hreindex, AddChar.sum_apply_eq_ite]
    by_cases h : B = T
    · subst B
      simp [mul_comm]
    · have hn : -B + T ≠ 0 := by rwa [neg_add_eq_sub, sub_ne_zero, ne_comm]
      simp [h, hn]
  simp_rw [hsum]
  simpa only [ite_mul, zero_mul] using Finset.expect_boole_mul' f T

end Finite

end Matrix
