import Slice.Fourier.DegreeOne.EdegInfPolyFilt
import Slice.Johnson.SpectralBounds
import Slice.Fourier.Eigenvalues

/-!
# The Markov operator on a coordinate indicator

For the coordinate indicator `χ_i(S) = 1_{i ∈ S}` on `Slice m k`, the Johnson walk gives
`P χ_i = λ₁ χ_i + 1/(m-k)` (`markovOp_indicator_coord`).
-/

open scoped Slice.Markov
noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- For `1 < k < m`, the Markov operator of the Johnson walk on the coordinate indicator
`χ_i(S) = 1_{i ∈ S}` is `P χ_i = λ₁ χ_i + 1/(m-k)`; that is, `(P χ_i)(S) = 1 - 1/k` if
`i ∈ S` and `1/(m-k)` if `i ∉ S`. -/
lemma markovOp_indicator_coord (hk' : 0 < k) (hkm' : k < m) (h1 : 1 < k) (i : Fin m) :
    P (fun S : Slice m k => if i ∈ S.1 then (1 : ℝ) else 0) =
    fun S => lambdaDeg m k 1 * (if i ∈ S.1 then 1 else 0) + 1 / (m - k) := by
  -- Write `χ_i = ψ_i + k/m`. Then `P χ_i = λ₁ ψ_i + k/m = λ₁ χ_i + (1 - λ₁) k/m`, and
  -- `(1 - λ₁) k/m = 1/(m-k)`.

  ext S
  have h_decomp : (fun T : Slice m k => if i ∈ T.1 then (1 : ℝ) else 0) =
      (fun T => centeredCoordIndicator i T + (k : ℝ) / m) := by
    ext T
    unfold centeredCoordIndicator coordIndicator
    ring

  rw [h_decomp]
  -- Linearity of `P`
  have h_linear : P (fun T => centeredCoordIndicator i T + (k : ℝ) / m) S =
      P (centeredCoordIndicator i) S + P (fun _ => (k : ℝ) / m) S := by
    have h_add := (@markovOpLinear m k).map_add
      (centeredCoordIndicator (n := m) (m := k) i) (fun _ => (k : ℝ) / m)
    exact congrFun h_add S
  rw [h_linear]

  -- P preserves constants
  have h_const : P (fun _ : Slice m k => (k : ℝ) / m) S = (k : ℝ) / m := by
    have h := markovOp_preserves_constants hk' hkm' ((k : ℝ) / m)
    exact congr_fun h S

  -- P(φ_i) = λ₁ φ_i
  have h_eigen : P (centeredCoordIndicator i) S = lambda1 m k * centeredCoordIndicator i S := by
    exact psi_eigen h1 hkm' i S

  rw [h_const, h_eigen]

  unfold centeredCoordIndicator coordIndicator
  have h_lambdaDeg_eq : lambdaDeg m k 1 = lambda1 m k := eigenval_one_eq_lambda1 hk' hkm'

  -- `1 - λ₁ = m/(k(m-k))`, so `(1 - λ₁) k/m = 1/(m-k)`
  have h_coeff : (1 - lambda1 m k) * ((k : ℝ) / m) = 1 / (m - k) := by
    unfold lambda1
    have hk_cast : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk'
    have hm_cast : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_trans hk' hkm')
    have hmk_cast : (m : ℝ) - (k : ℝ) ≠ 0 := by
      have h_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) :=
        sub_pos.mpr (by exact_mod_cast hkm')
      exact ne_of_gt h_pos
    field_simp
    ring

  rw [h_lambdaDeg_eq]
  calc lambda1 m k * ((if i ∈ S.val then 1 else 0) - (k : ℝ) / m) + (k : ℝ) / m
      = lambda1 m k * (if i ∈ S.val then 1 else 0) - lambda1 m k * ((k : ℝ) / m) + (k : ℝ) / m := by ring
    _ = lambda1 m k * (if i ∈ S.val then 1 else 0) + (1 - lambda1 m k) * ((k : ℝ) / m) := by ring
    _ = lambda1 m k * (if i ∈ S.val then 1 else 0) + 1 / (m - k) := by rw [h_coeff]


end EigenspaceDimension

end Slice.Fourier
