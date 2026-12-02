import Slice.Fourier.DegreeOne.PolyFiltZeroInf

/-!
# Dimension of the first filtration level

`polyFilt m k 1`, the span of the monomials of degree at most one, has dimension `m`
(`finrank_polyFilt_one`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- `finrank (polyFilt m k 1) = m` for `0 < k < m`.

`polyFilt 1 = polyFilt 0 ⊔ degreeSubspace 1`, and the two intersect trivially, so
`finrank (polyFilt 1) = finrank (polyFilt 0) + finrank (degreeSubspace 1) = 1 + (m - 1) = m`. -/
lemma finrank_polyFilt_one (m k : ℕ) (hk : 0 < k) (hkm : k < m) (hd : 1 ≤ min k (m - k)) :
    Module.finrank ℝ (polyFilt m k 1) = m := by
  have h_succ : polyFilt m k 1 = polyFilt m k 0 ⊔ degreeSubspace m k 1 := by
    have h := polyFilt_succ m k 0
    simp only [zero_add] at h
    exact h
  rw [h_succ]
  have h_disjoint : polyFilt m k 0 ⊓ degreeSubspace m k 1 = ⊥ :=
    polyFilt_zero_inf_degreeSubspace_one_eq_bot m k hk hkm
  have h_eq := Submodule.finrank_sup_add_finrank_inf_eq (polyFilt m k 0) (degreeSubspace m k 1)
  rw [h_disjoint, finrank_bot] at h_eq
  have h0 : Module.finrank ℝ (polyFilt m k 0) = 1 := finrank_polyFilt_zero m k hk hkm
  have h1 : Module.finrank ℝ (degreeSubspace m k 1) = m - 1 := finrank_degreeSubspace_one m k hk hkm hd
  simp only [add_zero] at h_eq
  omega

end Slice.Fourier
