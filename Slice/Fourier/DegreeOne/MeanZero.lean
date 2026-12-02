import Slice.Fourier.DegreeSubspace
import Slice.Fourier.DegreeOne.CenteredIndicators

/-!
# Degree-one functions have mean zero

Every function in `degreeSubspace m k 1` has mean zero (`degreeSubspace_one_mean_zero`), since
each centered indicator `ψ_i` does. Used in `polyFilt_zero_inf_degreeSubspace_one_eq_bot` and
`Slice.polyFilt_one_eigenvector_eigenvalue`.
-/

noncomputable section

namespace Slice.Fourier
open Probability

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- Every function in `degreeSubspace m k 1` has mean zero, for `0 < k < m`. -/
lemma degreeSubspace_one_mean_zero (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (f : Slice m k → ℝ) (hf : f ∈ degreeSubspace m k 1) : mean f = 0 := by
  unfold degreeSubspace at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨I, hI_card, hg_eq⟩ := hg
    subst hg_eq
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hI_card
    subst hi
    rw [monomial_singleton]
    exact mean_centeredCoordIndicator hk (le_of_lt hkm) i
  | zero => unfold mean avg; simp
  | add x y _ _ hx hy =>
    unfold mean avg at hx hy ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
    linarith
  | smul a x _ hx =>
    unfold mean avg at hx ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
    rw [hx, mul_zero]

end Slice.Fourier
