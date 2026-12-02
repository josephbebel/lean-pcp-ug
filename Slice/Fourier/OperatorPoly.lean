import Slice.Fourier
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Profile.Identity
import Slice.Dictator.Extraction
import Slice.Influence.Sum
import Slice.Johnson.SpectralBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Slice.Johnson.Spectrum
open Slice Slice.Fourier Polynomial BigOperators Finset Probability.Finset

/-!
# Polynomial functional calculus on eigenvectors

Two facts about polynomials evaluated at a linear operator, with no Johnson-specific content:
`p(A) v = p(μ) v` for an eigenvector `v` of `A` with eigenvalue `μ`, and `p(A) = 0` for a
symmetric `A` on a finite-dimensional real inner product space when `p` vanishes on every
eigenvalue of `A`. They are used for `annihilatingPoly_aeval_eq_zero`.
-/

namespace Slice.Aux

/-- If `v ≠ 0` is an eigenvector of `A` with eigenvalue `μ`, then `p(A) v = p(μ) • v`. -/
lemma evalPolyOnOp_apply_eigenvector_clean
    {V : Type*} [AddCommGroup V] [Module ℝ V] [IsScalarTower ℝ ℝ V]
    (A : V →ₗ[ℝ] V) (p : Polynomial ℝ)
    (v : V) (μ : ℝ) (hv : A v = μ • v) (hv_ne : v ≠ 0) :
    Polynomial.aeval A p v = (p.eval μ) • v := by
  classical
  have h_eigenvec : v ∈ Module.End.eigenspace A μ := by
    rw [Module.End.mem_eigenspace_iff]
    exact hv
  have h_has_eigenvec : Module.End.HasEigenvector A μ v := ⟨h_eigenvec, hv_ne⟩
  simpa using (Module.End.aeval_apply_of_hasEigenvector h_has_eigenvec)

/-- If a polynomial `p` vanishes at every eigenvalue of a symmetric operator `A` on a
finite-dimensional real inner product space, then `p(A) = 0`.

The proof expands a vector in the orthonormal eigenbasis given by the spectral theorem
(`LinearMap.IsSymmetric.eigenvectorBasis`). -/
lemma aeval_zero_of_eval_zero_on_eigenvalues_clean
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) (hA_symm : A.IsSymmetric)
    (p : Polynomial ℝ)
    (h_eval : ∀ μ, Module.End.HasEigenvalue A μ → Polynomial.eval μ p = 0) :
    Polynomial.aeval A p = (0 : Module.End ℝ V) := by
  have hdim : Module.finrank ℝ V = Fintype.card (Fin (Module.finrank ℝ V)) := by simp
  let basis := hA_symm.eigenvectorBasis hdim
  rw [LinearMap.ext_iff]
  intro v
  have h_v_repr : v = ∑ i, (basis.repr v i) • basis i := (basis.sum_repr v).symm
  rw [h_v_repr, map_sum]
  simp only [LinearMap.map_smul, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h_eigen := hA_symm.hasEigenvector_eigenvectorBasis hdim i
  rw [Module.End.aeval_apply_of_hasEigenvector h_eigen]
  have h_eigenval := hA_symm.hasEigenvalue_eigenvalues hdim i
  have h_p_zero : Polynomial.eval (hA_symm.eigenvalues hdim i) p = 0 := h_eval _ h_eigenval
  rw [smul_eq_zero]
  right
  rw [smul_eq_zero]
  left
  exact h_p_zero

end Slice.Aux
