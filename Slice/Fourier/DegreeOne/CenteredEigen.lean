import Slice.Fourier.DegreeOne.MarkovOpIndicator

/-!
# Centered indicators are degree-one eigenfunctions

The centered coordinate indicators `φ_i(S) = 1_{i ∈ S} - k/m` are eigenfunctions of the Markov
operator of the Johnson walk with eigenvalue `λ₁`, a reformulation of `psi_eigen`.
-/

open scoped Slice.Markov

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- For `1 < k < m`, the centered coordinate indicator `φ_i(S) = 1_{i ∈ S} - k/m` is an
eigenfunction of the Markov operator with eigenvalue `λ₁`: `P φ_i = λ₁ φ_i`. -/
lemma centeredIndicator_is_eigenfunction (h1 : 1 < k) (hkm' : k < m) (i : Fin m) :
    P (fun S : Slice m k => (if i ∈ S.1 then (1 : ℝ) else 0) - k / m) =
    fun S => lambdaDeg m k 1 * ((if i ∈ S.1 then (1 : ℝ) else 0) - k / m) := by
  ext S
  have h_eq_centered : (fun T : Slice m k => (if i ∈ T.1 then (1 : ℝ) else 0) - k / m) =
      centeredCoordIndicator i := by
    ext T
    unfold centeredCoordIndicator coordIndicator
    rfl
  rw [h_eq_centered]
  have h_eigen := psi_eigen h1 hkm' i S
  rw [h_eigen]
  have h_lambdaDeg_eq : lambdaDeg m k 1 = lambda1 m k := eigenval_one_eq_lambda1 (by omega) hkm'
  rw [h_lambdaDeg_eq]
  unfold centeredCoordIndicator coordIndicator
  ring

end EigenspaceDimension

end Slice.Fourier
