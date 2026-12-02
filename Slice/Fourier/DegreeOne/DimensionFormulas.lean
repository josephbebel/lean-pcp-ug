import Slice.Fourier.DegreeOne.CenteredIndicators
import Slice.Fourier.EdegZero

/-!
# Dimensions of the degree-zero and degree-one subspaces

For `0 < k < m`: `finrank (degreeSubspace m k 1) = m - 1` (`finrank_degreeSubspace_one`), since
the `m` centered indicators `ψ_i` spanning it satisfy the single relation `∑ i, ψ_i = 0`; and
`finrank (Edeg m k 0) = 1` (`finrank_Edeg_zero`), the eigenspace `Edeg m k 0` being the constant
functions.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-- `finrank (degreeSubspace m k 1) = m - 1` for `0 < k < m`: the `m` generators `ψ_i` satisfy
the single relation `∑ i, ψ_i = 0`. -/
lemma finrank_degreeSubspace_one (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : 1 ≤ min k (m - k)) :
    Module.finrank ℝ (degreeSubspace m k 1) = m - 1 := by
  rw [degreeSubspace_one_eq]
  have hm : 1 < m := by
    have hmk : 1 ≤ m - k := Nat.le_min.mp hd |>.2
    omega
  exact finrank_span_centeredCoordIndicator m k hk hkm hm

/-- `finrank (Edeg m k 0) = 1` for `0 < k < m`: `Edeg m k 0` is the space of constant
functions. -/
lemma finrank_Edeg_zero (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
    Module.finrank ℝ (Edeg m k 0) = 1 := by
  rw [Edeg_zero_eq_degreeSubspace m k hk hkm]
  exact finrank_degreeSubspace_zero m k hk hkm


end Slice.Fourier
