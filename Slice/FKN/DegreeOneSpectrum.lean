import Slice.FKN.RectangleBasis

/-!
# Spectrum of the multislice transposition average on degree one

The average of all coordinate transpositions fixes constants and acts by
`(n - 3) / (n - 1)` on the mean-zero degree-one subspace. The two actions
follow directly from the formula for a single coordinate indicator.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- On a linear combination of indicators with zero coefficient sums for
each color, the constant corrections in the transposition action cancel. -/
theorem transpositionAverage_coordIndicatorSum (hn : 2 ≤ n)
    (a : Fin n → Fin c → ℝ) (hcol : ∀ i, ∑ j, a j i = 0) :
    transpositionAverage (fun u : Multislice n c κ => ∑ j, ∑ i, a j i * coordIndicator j i u) =
      fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * ∑ j, ∑ i, a j i * coordIndicator j i u := by
  rw [transpositionAverage_sum κ hn Finset.univ
    (fun j u => ∑ i, a j i * coordIndicator j i u)]
  have hrow (j : Fin n) :
      transpositionAverage (fun u : Multislice n c κ => ∑ i, a j i * coordIndicator j i u) =
        fun u => ∑ i, a j i * (((n : ℝ) - 3) / ((n : ℝ) - 1) * coordIndicator j i u +
          (2 * (κ i : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [transpositionAverage_sum κ hn Finset.univ
      (fun i u => a j i * coordIndicator j i u)]
    simp_rw [transpositionAverage_smul κ hn, transpositionAverage_coordIndicator κ hn]
  simp_rw [hrow]
  funext u
  let eigenvalue : ℝ := ((n : ℝ) - 3) / ((n : ℝ) - 1)
  let b : Fin c → ℝ := fun i => (2 * (κ i : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))
  change (∑ j, ∑ i, a j i * (eigenvalue * coordIndicator j i u + b i)) =
    eigenvalue * ∑ j, ∑ i, a j i * coordIndicator j i u
  have hzero : ∑ j, ∑ i, a j i * b i = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  simp only [mul_add, Finset.sum_add_distrib, hzero, add_zero]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The transposition average scales the centered part of any degree-one
function and preserves its mean. -/
theorem transpositionAverage_degreeOne (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    (hpos : ∀ i, 0 < κ i) {f : Multislice n c κ → ℝ} (hf : IsDegreeOne f) :
    transpositionAverage f = fun u =>
      Probability.avg f + ((n : ℝ) - 3) / ((n : ℝ) - 1) * (f u - Probability.avg f) := by
  obtain ⟨a, _, hcol, hrepr⟩ := degreeOne_normalForm_avg hsum hpos hf
  have hsplit : transpositionAverage f =
      transpositionAverage
        (fun u => (fun _ : Multislice n c κ => Probability.avg f) u +
          ∑ j, ∑ i, a j i * coordIndicator j i u) := congrArg transpositionAverage hrepr
  rw [hsplit, transpositionAverage_add κ hn, transpositionAverage_const κ hn,
    transpositionAverage_coordIndicatorSum hn a hcol]
  funext u
  have h := congrFun hrepr u
  have hcenter : f u - Probability.avg f = ∑ j, ∑ i, a j i * coordIndicator j i u :=
    sub_eq_of_eq_add' h
  rw [hcenter]

/-- Inside polynomial degree one, the nonconstant eigenvalue has the
rectangle span as its eigenspace. -/
theorem mem_rectangleRealSpan_iff_transpositionAverage (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) (f : Multislice n c κ → ℝ) :
    f ∈ rectangleRealSpan κ hn hc ↔ IsDegreeOne f ∧
      transpositionAverage f = fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * f u := by
  rw [mem_rectangleRealSpan_iff κ hn hc hsum hpos]
  constructor
  · rintro ⟨hf, havg⟩
    exact ⟨hf, by simpa only [havg, zero_add, sub_zero] using
      transpositionAverage_degreeOne hn hsum hpos hf⟩
  · rintro ⟨hf, heig⟩
    refine ⟨hf, ?_⟩
    have h := congrArg Probability.avg heig
    rw [avg_transpositionAverage_eq κ hn, Probability.avg_mul_left] at h
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hne : 1 - ((n : ℝ) - 3) / ((n : ℝ) - 1) ≠ 0 := by
      intro hzero
      have hdiv : ((n : ℝ) - 3) / ((n : ℝ) - 1) = 1 := by linarith
      have := (div_eq_iff (by linarith : (n : ℝ) - 1 ≠ 0)).1 hdiv
      linarith
    exact (mul_eq_zero.mp (show
      (1 - ((n : ℝ) - 3) / ((n : ℝ) - 1)) * Probability.avg f = 0 by linarith)).resolve_left hne

end Slice.FKN
