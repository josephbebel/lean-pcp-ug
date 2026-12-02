import Probability.FDist.TotalVariation.Basic

/-!
# Zero total variation

The total-variation distance of a finite distribution to itself is zero, and it vanishes only
between equal distributions (`tv_eq_zero_iff`).
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

@[simp]
theorem tv_self (μ : FDist α) :
    tv μ μ = 0 := by
  unfold tv
  simp

/-- Total variation separates finite distributions: `tv μ ν = 0 ↔ μ = ν`. -/
theorem tv_eq_zero_iff (μ ν : FDist α) :
    tv μ ν = 0 ↔ μ = ν := by
  constructor
  · intro htv
    ext a
    have hsum : (∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|) = 0 := by
      unfold tv at htv
      nlinarith
    have hterm :
        |(μ.p a : ℝ) - (ν.p a : ℝ)| = 0 := by
      have hnonneg :
          ∀ x ∈ (Finset.univ : Finset α),
            0 ≤ |(μ.p x : ℝ) - (ν.p x : ℝ)| := by
        intro x _hx
        exact abs_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum a (Finset.mem_univ a)
    have hreal : (μ.p a : ℝ) = (ν.p a : ℝ) := by
      have hsub : (μ.p a : ℝ) - (ν.p a : ℝ) = 0 := abs_eq_zero.mp hterm
      linarith
    exact hreal
  · intro h
    subst h
    simp

theorem tv_ne_zero_of_ne {μ ν : FDist α} (h : μ ≠ ν) :
    tv μ ν ≠ 0 := by
  intro htv
  exact h ((tv_eq_zero_iff μ ν).mp htv)

end FDist

end

end Probability
