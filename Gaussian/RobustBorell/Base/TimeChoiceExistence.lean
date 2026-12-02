import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Choosing a time with small derivative

The elementary mean-value-theorem step used in Section 6 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*: from a small increment of `R` over an interval, extract an interior
time with small derivative.
-/

namespace Gaussian.RobustBorell

open Real

noncomputable section

/--
If `R` is continuous on `[T, T+1]`, differentiable on `(T, T+1)`, and has increment at most `δ`,
then there exists `t₀ ∈ (T, T+1)` with `deriv R t₀ ≤ δ`.

This is the bare mean-value-theorem step used in Section 6 to pick a time with small derivative
from a deficit bound.
-/
lemma exists_time_deriv_le_of_inc_le
    {R : ℝ → ℝ} {T δ : ℝ}
    (hcont : ContinuousOn R (Set.Icc T (T + 1)))
    (hdiff : DifferentiableOn ℝ R (Set.Ioo T (T + 1)))
    (hinc : R (T + 1) - R T ≤ δ) :
    ∃ t₀ ∈ Set.Ioo T (T + 1), deriv R t₀ ≤ δ := by
  have hTT : T < T + 1 := by linarith
  obtain ⟨t₀, ht₀, hderiv⟩ :=
    exists_deriv_eq_slope R hTT hcont hdiff
  refine ⟨t₀, ht₀, ?_⟩
  -- `(R (T+1) - R T) / ((T+1) - T) = R(T+1) - R(T)`.
  have hden : (T + 1) - T = (1 : ℝ) := by ring
  have hslope : (R (T + 1) - R T) / ((T + 1) - T) = R (T + 1) - R T := by
    simp [hden]
  -- Conclude from `deriv = slope` and the increment bound.
  have : deriv R t₀ = R (T + 1) - R T := by simpa [hslope] using hderiv
  simpa [this] using hinc

/--
Mean-value time choice on an arbitrary interval.

If `a < b`, `R` is continuous on `[a,b]`, differentiable on `(a,b)`, and has increment at most
`δ * (b-a)`, then there exists `t₀ ∈ (a,b)` with `deriv R t₀ ≤ δ`.

The paper applies this on an interval `[t, t(1+α)]` of length `α t`.
-/
lemma exists_time_deriv_le_of_inc_le_interval
    {R : ℝ → ℝ} {a b δ : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn R (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ R (Set.Ioo a b))
    (hinc : R b - R a ≤ δ * (b - a)) :
    ∃ t₀ ∈ Set.Ioo a b, deriv R t₀ ≤ δ := by
  obtain ⟨t₀, ht₀, hderiv⟩ := exists_deriv_eq_slope R hab hcont hdiff
  refine ⟨t₀, ht₀, ?_⟩
  have hba_pos : 0 < b - a := sub_pos.2 hab
  have hslope_le : (R b - R a) / (b - a) ≤ δ := by
    -- divide the increment bound by the positive length
    have hinc' : R b - R a ≤ δ * (b - a) := by
      linarith [hinc]
    exact (div_le_iff₀ hba_pos).2 hinc'
  -- rewrite `deriv` as the slope, then apply the bound
  exact (by
    have : deriv R t₀ = (R b - R a) / (b - a) := by simpa using hderiv
    simpa [this] using hslope_le)

end

end Gaussian.RobustBorell
