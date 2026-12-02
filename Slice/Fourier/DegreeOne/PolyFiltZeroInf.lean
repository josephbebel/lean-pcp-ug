import Slice.Fourier.DegreeOne.MeanZero
import Slice.Fourier.PolynomialFiltration

/-!
# Constants meet degree one trivially

`polyFilt m k 0 ⊓ degreeSubspace m k 1 = ⊥` (`polyFilt_zero_inf_degreeSubspace_one_eq_bot`): a
constant function with mean zero vanishes.
-/

noncomputable section

namespace Slice.Fourier
open Probability

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- `polyFilt m k 0 ⊓ degreeSubspace m k 1 = ⊥` for `0 < k < m`: a constant function `c` has mean
`c`, while every element of `degreeSubspace m k 1` has mean zero, so the only common element
is `0`. -/
lemma polyFilt_zero_inf_degreeSubspace_one_eq_bot (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
    polyFilt m k 0 ⊓ degreeSubspace m k 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_inf] at hf
  obtain ⟨hf_const, hf_deg1⟩ := hf
  -- f is a constant function
  rw [polyFilt_zero] at hf_const
  rw [Submodule.mem_span_singleton] at hf_const
  obtain ⟨c, hf_eq⟩ := hf_const
  -- f = c • 1 means mean f = c
  have hf_mean : mean f = c := by
    subst hf_eq
    unfold mean avg
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : Nonempty (Slice m k) := ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩
    have hcard_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  -- degreeSubspace 1 elements have mean 0
  have hf_mean_zero : mean f = 0 := degreeSubspace_one_mean_zero m k hk hkm f hf_deg1
  -- Combining: c = 0, so f = 0
  rw [hf_mean] at hf_mean_zero
  subst hf_eq hf_mean_zero
  simp only [zero_smul]

end Slice.Fourier
