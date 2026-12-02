import Slice.Fourier.Projection.LagrangeSum

/-!
# Products of distinct Lagrange polynomials

For `s ≠ t`, the product `L_s · L_t` of Lagrange polynomials vanishes at every Johnson eigenvalue
(`lagrangeProj_product_vanishes`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

omit [DecidableEq (Fin n)] in
/-- For `0 < r < n` and distinct `s, t ≤ maxDeg n r`, the product `L_s · L_t` of Lagrange
polynomials vanishes at every eigenvalue `λ_e`, `e ≤ maxDeg n r`. -/
lemma lagrangeProj_product_vanishes (hr : 0 < r) (hrn : r < n) (s t : ℕ)
    (hst : s ≠ t) (hs : s ≤ maxDeg n r) (ht : t ≤ maxDeg n r) (e : ℕ) (he : e ≤ maxDeg n r) :
    Polynomial.eval (eigenval n r e) (lagrangeProj n r s * lagrangeProj n r t) = 0 := by
  rw [Polynomial.eval_mul]
  unfold eigenval at *
  have h_s := lagrangeProj_eval n r s e hr hrn hs he
  have h_t := lagrangeProj_eval n r t e hr hrn ht he
  -- `L_s(λ_e) = [s = e]` and `L_t(λ_e) = [t = e]`, and `s, t` cannot both equal `e`.
  by_cases h_se : s = e
  · -- `s = e`, so `t ≠ e`.
    have h_te : t ≠ e := by intro h; rw [← h] at h_se; exact hst h_se
    rw [h_s, h_t]
    simp [h_se, ite_eq_right h_te]
  · -- `s ≠ e`, so `L_s(λ_e) = 0`.
    rw [h_s]
    simp [ite_eq_right h_se]

end Slice.Fourier
