import Slice.Fourier.PolynomialFiltration

/-!
# Monomials of degree at most one

For `d ≤ 1`, the Markov operator of the Johnson walk multiplies a degree-`d` monomial by the
eigenvalue `λ_d` (`markovOpLinear_monomial_degree_le_one`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- For `|I| ≤ 1`, `markovOpLinear` maps the monomial `x_I` into `polyFilt m k |I|`: by
`monomial_markovOp` it is the eigenfunction `P x_I = (1 - m|I|/(k(m-k))) x_I`. -/
lemma markovOpLinear_monomial_degree_le_one (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (I : Finset (Fin m)) (hI : I.card ≤ 1) :
    markovOpLinear (monomial I : Slice m k → ℝ) ∈ polyFilt m k I.card := by
  have h_eigen := monomial_markovOp m k I.card hk hkm I rfl hI
  have h_eq : (markovOpLinear (monomial I : Slice m k → ℝ)) =
      (1 - (m * I.card : ℝ) / ((k : ℝ) * (m - k))) • (monomial I) := by
    ext S
    simp only [Pi.smul_apply, smul_eq_mul]
    exact h_eigen S
  rw [h_eq]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨I, le_refl _, rfl⟩

end Slice.Fourier
