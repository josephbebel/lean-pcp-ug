import Probability.Average.Lemmas

/-!
# Appendix A.5: the one-sided conditional-product estimate

The estimate of Appendix A.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), in the generality Lemma 7.2 uses. Given a product
`∑_S M₁(C,S) M₃(C,S)` averaged over a common key `C`, a uniform upper bound on the `M₁` factor
and nonnegativity of the `M₃` factor bound the average by `bound` times the total `M₃` mass.
The bound on `M₁` is uniform (in the application it comes from Lemma 3.20), so it can be applied
pointwise.
-/

noncomputable section

open scoped BigOperators

namespace Grassmann.Pseudorandom.MainTheorem.Eq30

/-- **Appendix A.5.**  If `M₁ c s ≤ bound` for all `c, s` and `M₃ ≥ 0`, then
`E_c[∑_s M₁(c,s) M₃(c,s)] ≤ bound · E_c[∑_s M₃(c,s)]`. -/
theorem avg_sum_mul_le_const_mul_avg_sum
    {C S : Type*} [Fintype C] [Fintype S]
    (M₁ M₃ : C → S → ℝ) (bound : ℝ)
    (hM₁ : ∀ c s, M₁ c s ≤ bound)
    (hM₃ : ∀ c s, 0 ≤ M₃ c s) :
    Probability.avg (fun c => ∑ s, M₁ c s * M₃ c s) ≤
      bound * Probability.avg (fun c => ∑ s, M₃ c s) := by
  classical
  calc
    Probability.avg (fun c => ∑ s, M₁ c s * M₃ c s) ≤
        Probability.avg (fun c => ∑ s, bound * M₃ c s) := by
      apply Probability.avg_le_avg
      intro c
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_right (hM₁ c s) (hM₃ c s)
    _ = bound * Probability.avg (fun c => ∑ s, M₃ c s) := by
      simp_rw [← Finset.mul_sum]
      rw [Probability.avg_mul_left]

/-- The same estimate when each value `M₁ c s` equals `factor p s` for some index `p` (depending on
`c` and `s`) and every `factor p s` is at most `bound`. In the application, `p` ranges over
prefixes, and Lemma 3.20 bounds every prefix by the same constant. -/
theorem avg_sum_mul_le_const_mul_avg_sum_of_exists
    {C S P : Type*} [Fintype C] [Fintype S]
    (M₁ M₃ : C → S → ℝ) (factor : P → S → ℝ) (bound : ℝ)
    (hrepr : ∀ c s, ∃ p : P, M₁ c s = factor p s)
    (hfactor : ∀ p s, factor p s ≤ bound)
    (hM₃ : ∀ c s, 0 ≤ M₃ c s) :
    Probability.avg (fun c => ∑ s, M₁ c s * M₃ c s) ≤
      bound * Probability.avg (fun c => ∑ s, M₃ c s) := by
  refine avg_sum_mul_le_const_mul_avg_sum M₁ M₃ bound ?_ hM₃
  intro c s
  obtain ⟨p, hp⟩ := hrepr c s
  rw [hp]
  exact hfactor p s

end Grassmann.Pseudorandom.MainTheorem.Eq30
